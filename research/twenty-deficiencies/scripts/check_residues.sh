#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Twenty
audit=$(lake env lean AuditResidues.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.{noFifteen,good_avoids,pair_capacity,sign_count,trim,Geometry.has_even,representations,gap_rule,Geometry.large_gap,double_cover,lower_product,small_second,lost_hits,forced_difference,Geometry.two_cosets,Geometry.coset,Geometry.seven,Geometry.row_loss,Geometry.weighted,finish,twenty_of_checks} \
    explicit_twenty; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Count Residues.Window Residues.Lifts Residues.Intersections Residues.Deficiency Residues.Differences Residues.Signs Residues.Mass Residues.Outside Residues.Rules Residues.Twenty; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Twenty -- ClassicalSchur.Residues.twenty_of_checks ClassicalSchur.Residues.forced_difference ClassicalSchur.Residues.Geometry.two_cosets ClassicalSchur.Residues.Geometry.seven ClassicalSchur.Residues.Geometry.weighted \
      | lake env nanoda_bin "$root/tests/nanoda-residues.json"
fi
