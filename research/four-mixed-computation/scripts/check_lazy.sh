#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Coupled.Concentrated
audit=$(lake env lean AuditLazy.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Coupled.Lazy.{lower,upper,Seven.large,Setup.three,Setup.four_bound,Setup.impossible} \
    explicit_walk explicit_seven explicit_ordinary; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
grep -Fqx "'ClassicalSchur.Coupled.Lazy.Seven.certificate' depends on axioms: [propext, Classical.choice]" <<< "$audit"
if [[ ${1:-} == --replay ]]; then
    for mod in Lazy Seven Concentrated; do
        lake env leanchecker "Coupled.$mod"
        lake env leanchecker-paranoid "Coupled.$mod"
    done
    lake env leanexport Coupled.Concentrated -- ClassicalSchur.Coupled.Lazy.Setup.impossible \
      | lake env nanoda_bin "$root/tests/nanoda-lazy.json"
fi
