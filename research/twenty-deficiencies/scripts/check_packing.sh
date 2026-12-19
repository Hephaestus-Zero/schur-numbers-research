#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Packing
audit=$(lake env lean AuditPacking.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Packing.{one,contained,four,seven,no_common,periodic,intersection,empty,capacity,twelve,fifteen} \
    ClassicalSchur.Residues.noSix ClassicalSchur.Residues.two_left explicit_packing; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Window Residues.Lifts Residues.Packing; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Packing -- ClassicalSchur.Residues.Packing.seven ClassicalSchur.Residues.Packing.periodic ClassicalSchur.Residues.Packing.capacity ClassicalSchur.Residues.Packing.twelve ClassicalSchur.Residues.Packing.fifteen \
      | lake env nanoda_bin "$root/tests/nanoda-packing.json"
fi
