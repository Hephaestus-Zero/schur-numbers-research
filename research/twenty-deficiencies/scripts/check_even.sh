#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Even
audit=$(lake env lean AuditEven.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Even.{evenCore,small,product,bound,missing,seventeen,from_differences,from_word} \
    explicit_even; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Mass Residues.Even; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Even -- ClassicalSchur.Residues.Even.from_differences ClassicalSchur.Residues.Even.from_word \
      | lake env nanoda_bin "$root/tests/nanoda-even.json"
fi
