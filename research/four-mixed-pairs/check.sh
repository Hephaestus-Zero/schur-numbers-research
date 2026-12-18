#!/usr/bin/env bash
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
lean_dir=$(cd "$here/../../lean" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/ClassicalSchur"
cp "$lean_dir/lean-toolchain" "$here/Audit.lean" "$work"
for module in ColourPresence GreedyEndpoint546 MixedPairCore ObstructionClosure546 \
    ThreeSplitCore ThreeSplitCoverage TwoColourCore \
    ThreeSplit{Degree,Parts,Units,Walk,WalkCert,Frame,Link,Relations,Cases,Palette,Profiles,Projection,Blocks,Four}; do
    cp "$lean_dir/ClassicalSchur/$module.lean" "$work/ClassicalSchur/"
done
cd "$work"
printf '%s\n' 'import ClassicalSchur.ThreeSplitFour' > ClassicalSchur.lean
printf '%s\n' 'name = "FourMixedPairs"' '[[lean_lib]]' 'name = "ClassicalSchur"' > lakefile.toml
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
      | lake env nanoda_bin "$here/nanoda.json"
fi
