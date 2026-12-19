#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Neighbours
audit=$(lake env lean AuditNeighbours.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Neighbours.{number,degree,count,repeated,intersection,disjoint,parallelogram} \
    explicit_rectangle; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Neighbours; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Neighbours -- ClassicalSchur.Residues.Neighbours.parallelogram \
      | lake env nanoda_bin "$root/tests/nanoda-neighbours.json"
fi
