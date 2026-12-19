#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.OffCentre
audit=$(lake env lean AuditOffCentre.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.{Eight.check,Eight.table,Growth.small,Growth.System.full,Growth.off_centre_greedy} \
    explicit_off_centre; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    lake env leanchecker Coupled
    lake env leanchecker-paranoid Coupled
    lake env leanexport Coupled.OffCentre -- ClassicalSchur.Coupled.Growth.off_centre_greedy \
      | lake env nanoda_bin "$root/tests/nanoda-off-centre.json"
fi
