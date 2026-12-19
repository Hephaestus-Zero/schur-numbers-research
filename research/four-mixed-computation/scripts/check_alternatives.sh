#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.Alternatives
audit=$(lake env lean AuditAlternatives.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.{Ten.check,Ten.small,Ten.short,Score.split,Score.ten,Score.eight,Ten.alternatives} \
    explicit_alternatives; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    lake env leanchecker Coupled
    lake env leanchecker-paranoid Coupled
    lake env leanexport Coupled.Alternatives -- ClassicalSchur.Coupled.Ten.alternatives \
      | lake env nanoda_bin "$root/tests/nanoda-alternatives.json"
fi
