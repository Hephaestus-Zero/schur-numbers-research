#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Border
audit=$(lake env lean AuditBorder.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Border.{holes,large_gap,cover_case,small_second,second_at_least_twenty} \
    ClassicalSchur.Residues.ThreeShifts.{constraints,forced,exclude} explicit_border; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.ThreeShifts Residues.Border; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Border -- ClassicalSchur.Residues.Border.second_at_least_twenty \
      | lake env nanoda_bin "$root/tests/nanoda-border.json"
fi
