#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.Multiples
audit=$(lake env lean AuditEndpoints.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.Endpoints.{order_seven,changed,holes,apart,central,no_seven} \
    explicit_no_seven; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Coupled.Distinct Coupled.Endpoints Coupled.NoSeven Coupled.Multiples; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Coupled.Multiples -- ClassicalSchur.Coupled.Endpoints.no_seven \
      | lake env nanoda_bin "$root/tests/nanoda-endpoints.json"
fi
