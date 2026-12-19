#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Tight
audit=$(lake env lean AuditTight.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Tight.{capacity,period,alternating,equality,intersections} \
    explicit_tight; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Tight; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Tight -- ClassicalSchur.Residues.Tight.intersections \
      | lake env nanoda_bin "$root/tests/nanoda-tight.json"
fi
