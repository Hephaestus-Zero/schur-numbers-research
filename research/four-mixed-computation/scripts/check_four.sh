#!/usr/bin/env bash
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/lean"
lake build ClassicalSchur.ThreeSplitFour
audit=$(lake env lean Audit.lean)
printf '%s\n' "$audit"
for name in four_le_mixedLabels four_le_word; do
    expected="'ClassicalSchur.ThreeSplit.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if grep -Eq 'sorryAx|trustCompiler|ofReduceBool' <<< "$audit"; then
    echo "Unexpected dependency in the proof" >&2
    exit 1
fi
if [[ ${1:-} == --replay ]]; then
    lake build ClassicalSchur
    lake env leanchecker ClassicalSchur
    lake env leanchecker-paranoid ClassicalSchur
    lake env leanexport ClassicalSchur.ThreeSplitFour -- \
        ClassicalSchur.ThreeSplit.four_le_mixedLabels ClassicalSchur.ThreeSplit.four_le_word \
      | lake env nanoda_bin "$root/tests/nanoda.json"
fi
