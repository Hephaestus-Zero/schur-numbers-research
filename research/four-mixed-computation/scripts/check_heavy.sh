#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.Heavy
audit=$(lake env lean AuditHeavy.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.Three.{bounds,central,heavy,heavy_selection} explicit_heavy; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    lake env leanchecker Coupled.Heavy
    lake env leanchecker-paranoid Coupled.Heavy
    lake env leanexport Coupled.Heavy -- ClassicalSchur.Coupled.Three.heavy_selection \
      | lake env nanoda_bin "$root/tests/nanoda-heavy.json"
fi
