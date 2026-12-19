#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Energy
audit=$(lake env lean AuditEnergy.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Energy.{by_difference,fixed,sum,square,second,cost,partition,tradeoff,all_shifts,from_word} \
    explicit_energy; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Energy; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Energy -- ClassicalSchur.Residues.Energy.from_word ClassicalSchur.Residues.Energy.tradeoff ClassicalSchur.Residues.Energy.all_shifts \
      | lake env nanoda_bin "$root/tests/nanoda-energy.json"
fi
