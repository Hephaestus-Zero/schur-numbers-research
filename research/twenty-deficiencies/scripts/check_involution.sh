#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build Residues.Involution
audit=$(lake env lean AuditInvolution.lean)
printf '%s\n' "$audit"
for name in ClassicalSchur.Residues.Involution.{projection,signs,six,frame,ten} \
    explicit_involution; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if [[ ${1:-} == --replay ]]; then
    for mod in Residues.Involution; do
        lake env leanchecker "$mod"
        lake env leanchecker-paranoid "$mod"
    done
    lake env leanexport Residues.Involution -- ClassicalSchur.Residues.Involution.ten \
      | lake env nanoda_bin "$root/tests/nanoda-involution.json"
fi
