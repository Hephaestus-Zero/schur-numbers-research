#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Triple
audit=$(lake env lean AuditTriple.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Triple.{moments,at_shift,bound,nonzero,from_word} \
    explicit_triple; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Triple; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Triple -- ClassicalSchur.Residues.Triple.from_word ClassicalSchur.Residues.Triple.bound ClassicalSchur.Residues.Triple.moments \
      | lake env nanoda_bin "$root/tests/nanoda-triple.json"
fi
