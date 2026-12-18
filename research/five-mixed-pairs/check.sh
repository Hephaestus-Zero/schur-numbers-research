#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
lean_dir=$(cd "$here/../../lean" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/ClassicalSchur"
cp "$lean_dir/lean-toolchain" "$work"
for module in ColourPresence GreedyEndpoint546 MixedPairCore ObstructionClosure546 \
    ThreeSplitCore ThreeSplitCoverage TwoColourCore \
    ThreeSplit{Degree,Parts,Units,Walk,WalkCert,Frame,Link,Relations,Cases,Palette,Profiles,Projection,Blocks,Four}; do
    cp "$lean_dir/ClassicalSchur/$module.lean" "$work/ClassicalSchur/"
done
cd "$work"
printf '%s\n' 'import ClassicalSchur.ThreeSplitFour' > ClassicalSchur.lean
printf '%s\n' 'name = "FiveMixedPairs"' '[[lean_lib]]' 'name = "ClassicalSchur"' > lakefile.toml
cp -R "$here/lean/Conditional" "$here/lean/Conditional.lean" "$here/lean/AuditFive.lean" .
printf '%s\n' '[[lean_lib]]' 'name = "Conditional"' >> lakefile.toml
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
lake build Conditional.Five
audit=$(lake env lean AuditFive.lean)
printf '%s\n' "$audit"
for name in Eser546.CyclicSchur.Four.{only18,Low.endpoints} \
    ClassicalSchur.Row.{all_impossible,close,not_four,five_le_mixedLabels,five_le_word} \
    explicit_five; do
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    grep -Fqx "$expected" <<< "$audit"
done
if grep -Eq 'sorryAx|trustCompiler|ofReduceBool' <<< "$audit"; then
    echo "Unexpected dependency in the proof" >&2
    exit 1
fi
if [[ ${1:-} == --replay ]]; then
    lake build ClassicalSchur Conditional
    for lib in ClassicalSchur Conditional; do
        lake env leanchecker "$lib"
        lake env leanchecker-paranoid "$lib"
    done
    lake env leanexport Conditional.Five -- \
        ClassicalSchur.Row.five_le_mixedLabels ClassicalSchur.Row.five_le_word \
      | lake env nanoda_bin "$here/tests/nanoda-five.json"
fi
