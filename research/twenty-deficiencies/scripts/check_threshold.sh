#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Threshold
audit=$(lake env lean AuditThreshold.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Threshold.{intersection,holes,large_gap,product,small_second,finish,deficit,twenty_one,twenty_two} \
    ClassicalSchur.Residues.trim_to explicit_twenty_one explicit_twenty_two; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Differences Residues.Signs Residues.Mass Residues.Outside Residues.Rules Residues.Tight Residues.Threshold; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Threshold -- ClassicalSchur.Residues.Threshold.twenty_one ClassicalSchur.Residues.Threshold.twenty_two \
      | lake env nanoda_bin "$root/tests/nanoda-threshold.json"
fi
