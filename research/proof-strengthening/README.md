# Proof-strengthening probes

These Lean probes back the [proof-strengthening survey](../../docs/proof-strengthening-survey-2026-12-18.md).
Each probe imports the tracked `lean/ClassicalSchur` modules, except the
axiom-audit files, and reads their existing oleans. None of them builds the
library. Run them from the repository root:

```sh
research/proof-strengthening/run.sh axioms    # every theorem whose axioms go beyond propext, Classical.choice, Quot.sound
research/proof-strengthening/run.sh unused    # Prop hypotheses that the proof does not use, followed transitively
research/proof-strengthening/run.sh nofive    # theorems that apply a NoFive hypothesis directly
research/proof-strengthening/run.sh bridges   # NoFive and schurNumber 5 ≤ 160 in both directions; 545 ≤ schurNumber 6
research/proof-strengthening/run.sh docnames  # inline-code names in tracked Markdown that the library lacks
```

If `lake build --no-build` reports stale modules, run `lake build` first.

The `.lean.in` files are fragments without imports. `run.sh` adds the import
header. `bridges.lean` is a complete file. The per-cluster probes of
survey §3.1 are now library theorems (commit `15b67f7`) and were removed.

Known positive controls:

- `axioms` should report the open inputs listed in the
  [live blueprint](../../docs/live-blueprint.md) together with
  `BlueprintS6.remainingRows`, `BlueprintS6.no_proper546` and the top-level
  `schurNumber_six`. The proved `BlueprintS6.no_sevenLast` is absent.
- `unused` must report positions 1 and 5 of `BlueprintS6.no_sevenPair`.
- `nofive` must report `MixedPairCore.pull_mono`.

In Lean v4.37.0, `ConstantInfo.value?` returns `none` for theorems unless
it is called with `allowOpaque := true`, so the probes match on `thmInfo`
directly. A sweep that uses `value?` reports no `sorryAx` anywhere.

The `unused` scan errs toward reporting a hypothesis as used. It analyzes
only the leading lambdas of a theorem. It also treats every argument of a
definition, constructor, recursor or matcher as used.
