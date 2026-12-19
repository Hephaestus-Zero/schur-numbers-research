#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.Cosets
audit=$(lake env lean AuditLocality.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.Locality.{within,single_row,dense,fill,localize,grouped,coset_limit} \
    example39; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Conditional.Cut Coupled.Locality Coupled.Cosets; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Coupled.Cosets -- ClassicalSchur.Coupled.Locality.coset_limit \
      | lake env nanoda_bin "$root/tests/nanoda-locality.json"
fi
