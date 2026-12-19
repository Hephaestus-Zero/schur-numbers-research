#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Paths
audit=$(lake env lean AuditPaths.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Paths.{centre,ends,lower,parity,twenty_six,upper,four_starts,intersection} \
    explicit_paths; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Neighbours Residues.Paths; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Paths -- ClassicalSchur.Residues.Paths.intersection \
      | lake env nanoda_bin "$root/tests/nanoda-paths.json"
fi
