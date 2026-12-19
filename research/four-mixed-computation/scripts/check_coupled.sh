#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.Distinct
audit=$(lake env lean AuditCoupled.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.{six,Pin.inactive,Valid.pair,Valid.total,repeated_selection} \
    explicit_repeat; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    lake env leanchecker Coupled
    lake env leanchecker-paranoid Coupled
    lake env leanexport Coupled.Distinct -- ClassicalSchur.Coupled.repeated_selection \
      | lake env nanoda_bin "$root/tests/nanoda-coupled.json"
fi
