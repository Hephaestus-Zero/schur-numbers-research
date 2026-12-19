# Ways to strengthen the proofs: survey of 18 December 2026

This survey lists the places where the proofs in this repository can be
strengthened. A proof is stronger when it uses fewer or weaker premises,
proves a stronger conclusion, or rests on a smaller trusted base. The survey
does not establish a new bound on S(6). Each item carries one label:

- **EMPIRICALLY VERIFIED (Lean probe):** a scratch file compiled against the
  library's oleans. It printed only `propext`, `Classical.choice` and
  `Quot.sound`. The kernel accepted the proof, but it has not had the
  adversarial audit that the project requires for PROVEN.
- **EMPIRICALLY VERIFIED:** a whole-library scan or arithmetic check that was run.
- **CONJECTURED:** a candidate whose stronger statement has not been compiled.

The probes are small. Their full source is in
[`research/proof-strengthening/`](../research/proof-strengthening/README.md)
so they can be audited and rerun. The one exception is `eight_le_hits` in
§3.1, which compiled only inside a renamed copy of a module.

**Scope.** The probes import every tracked `lean/ClassicalSchur` module
except the axiom-audit files, plus `SchurSix538`. They were first run at
`136d419` and rerun at `b2aecaf` after another session committed new
`Seven*`/`Projection182` modules. The numbers below are from the rerun.
`lake build --no-build` confirmed that the oleans were current. The probes
read oleans and never build.
[`research/proof-strengthening/run.sh`](../research/proof-strengthening/run.sh)
reruns each one. Literature questions went to the local `nthdegree docs`
corpora first.

## Summary of decisions for Adam

| # | Decision | Effect on the conditional S(6) theorem |
|---|---|---|
| D1 | **Done** (merged in `96c4153`). Merge [PR #2](https://github.com/mysticflounder/schur-numbers-research/pull/2) | Adds `*_of_noFive` versions of `four_pair_support18`, `four_pair_low_endpoint18`, `no_outside18` and `remaining_rows` without the R₅(3) ≤ 307 premise. Audited CERTIFIED in [the PR #2 review](skeptic-pr-2-four-splits-2026-12-18.md); hosted CI has not yet passed (runner shutdown). The premises of `schurNumber_six_of_rows` do not change by themselves: R₅ is derived from `TriangleRamsey 4 62`, which `no_sevenPair_of_bounds` still needs. D1 is what makes D4 reach S(5) ≤ 160 alone. |
| D2 | **Done** in `SixClosure` (`noFive_iff_schurNumber_le`, `schurNumber_six_lower`, `schurNumber_six_of_bounds`). Add the verified bridge lemmas of §2.2 and the unconditional lower bound of §2.3 | The blueprint input `noFive` becomes the literal statement `schurNumber 5 ≤ 160`; `545 ≤ schurNumber 6` gets its own theorem. |
| D3 | Add the whole-library axiom sweep of §2.1 to CI | Every theorem is checked for `sorryAx` and other nonstandard axioms on each push, not just the 18 + 17 named ones. The two audit files no workflow runs would also be covered. |
| D4 | Restate blueprint row obligations with the weakest premises the internal evidence supports (§1.2) | R₄(3) ≤ 60 is the least-certified input (§5.1). Together with D1, the evidence would remove `RamseyFour60` from the conditional theorem. The four open listed fields would need S(5) ≤ 160 alone, and `no_exactlyFive` would need no Ramsey bound. The open obligations become harder to discharge. |
| D5 | Revise the 538 paper to cite Eşer's 545 preprint and the library's partition counts (§4.4) | A publication decision. |
| D6 | **Done** (`15b67f7`; `seven_le_universal` and the cycle and gcd forms included). Apply the per-cluster strengthenings of §3.1 and link the Lean theorems from the notes of §4.1 | None. The largest items: `one_column_restriction` would state what its docstring claims, `Threshold162` would lose its duplicate `NoFive162`, and two.md's general two-difference claim would get a Lean proof. |

## Coverage

Not every check reached every proof. The table records which checks were
applied to which clusters.

| Check | Clusters covered |
|---|---|
| Axiom sweep (§2.1) | every theorem in the library |
| Unused hypotheses (§3) | every non-auxiliary theorem in the library |
| Doc-cited names (§4.3) | every tracked Markdown file |
| Premise map and weakening (§1) | the S(6) spine: `SixClosure`, `BlueprintS6`, `ObstructionClosure*`, `Reflection546*`, `SparseTerminalRuns`, `MixedPairCore`, `PullbackOccurrences` |
| Stronger conclusions, generality (546, `Fin 6`) and over-strong hypotheses | the spine, plus the headline theorems of seven clusters (§3.1) |

A review agent read the statements of the headline theorems in seven
clusters (§3.1), proved candidate strengthenings in scratch files, and
compiled them. The clusters, with the statements it read:

1. **One-step extension:** `blockerCount_eq_zero_iff`,
   `exists_extension_iff_blockerCount`, `exists_extension_iff_pairs`,
   `no_extension_iff_all_colours_blocked`, `extension_545_iff`,
   `no_six_colour_extension_545_iff`, `not_extend_742`, `not_extend_744`,
   `absorptionCost_eq`, `sumFree_union_Icc_iff`,
   `schur_six_frontier_structure`, `schur_six_frontier_parity`,
   `lift_lemma`, `le_erL_of_groupPartition`.
2. **545 bound, families and edit bound:** both `many_partitions`,
   `TripleTest.proper`, `all_proper_iff`, `proper_respects_prune_iff`,
   `exists_exact_blockers`, `exists_proper_min_blockerCount`,
   `distance_by_colour`, `fixed_distance_by_colour`, `check_sound`,
   `Locked545.covers`, `seven_le_universal`, `eight_le_universal`,
   `classify_universal`, `matchedParity545`, `matchedUniqueLifts545`, the
   `doubledMatched*` theorems, `modular_triangle_two_splits`.
3. **Two exceptions, three splits, greedy endpoint:** `no_two`,
   `forced_orbit`, `three_le_mixedLabels`, `projected_triangle_condition`,
   `mixed_of_greedy_orbit`, `four_le_of_orbit`, `four_le_of_unit_coset`,
   `four_le_of_exception`, `four_le_of_graph_exclusions`, `coverage`,
   `covers_of_available`.
4. **Threshold 162:** `passes_test`, `exists_mono_triangle`,
   `six_le_mixedLabels_of_graph_certificates`.
5. **Projection 182:** `sixteen_le_deficient`, `fifteen_le_deficient`,
   `Classes.sixteen`, `four_palette`, `good_classes`, the `rainbow`
   theorems, `eleven_projection`, `exceptional_degree_sum`,
   `exceptional_pivot`, `exclusive_palette_card_le_two`, `four_exterior`,
   `no_next_in_translatedIntersection`.
6. **Charge, DFT and Seven:** `scaled_inversion` and the
   `SevenFullExclusions` signatures.
7. **General Schur theory:** `triangleRamsey_succ`,
   `not_coveredBySumFree_Icc_of_triangleRamsey`,
   `triangleRamsey_succ_of_odd`,
   `not_coveredBySumFree_Icc_sub_one_of_triangleRamsey`,
   `schur_six_bounds_of_four_sixtyOne`, both `FiniteTriangleRamsey`
   theorems, `blockerCount_le_card_ne`, `blockerCount_le_add_card_ne`.

The agent's probe files were recompiled for this survey and removed once
the items were applied to the library (§3.1). Some modules were reviewed
only by name or docstring:

- `EdgeSwitch182` and the internals of `DiagonalRows182`;
- `Threshold162Exact`, `Threshold162Padding`, `Threshold162Selection` and
  `Threshold162Terminal`;
- `ThreeSplitOrientation`, `ThreeSplitResidual` and most of the
  Charge/DFT/Seven cluster.

## 1. The proof spine

### 1.1 Premise map

**EMPIRICALLY VERIFIED** by `git grep` over the tracked Lean sources:

| Premise | Lean form | Files that state it |
|---|---|---|
| S(5) ≤ 160 | `MixedPairCore.NoFive` | 29 |
| S(5) ≤ 161 | `Multiplier162.NoFive162` | 7 (`Multiplier162`, `Threshold162*`) |
| R₄(3) ≤ 60 | `RamseyFour60`, `TriangleRamsey 4 60` | `BlueprintS6`, `SixClosure`, `SparseTerminalRuns`, `IsolatedTriples` (generic in `k`, `H`) |
| R₄(3) ≤ 62 | `TriangleRamsey 4 62` | 11 |
| R₅(3) ≤ 307 | `IntervalExtension.RamseyFive307` | 7 |
| S(4) ≤ 44 | inline `noFour : ∀ f : ℕ → Fin 4, ∃ x y, … x+y ≤ 45 …` | `CapInteraction` (`palette_from_noFour`, `not_both_shapes`); no other module uses either theorem |

A grep for named premises misses the inline S(4) form. `SevenStarts` also has a field called `noFour`, but that field
bounds cliques and is not S(4).

The top-level `schurNumber_six_of_obligations` uses `NoFive` and
`RamseyFour60` plus six row exclusions. `schurNumber_six_of_rows` already
needs only `TriangleRamsey 4 62` once the rows are supplied. R₄(3) ≤ 60
enters only through the row signatures `no_sevenLast`, `no_signature905`
and `no_otherSignatures`.

### 1.2 Row obligations stated with more premises than the evidence uses

**CONJECTURED.** The blueprint states `no_sevenLast` with `RamseyFour60`. The
closure matrix records a newer internal replay that excludes the support
(56,182,231,238) with no external Ramsey bound. Restating the obligation
without `RamseyFour60` would make the conditional theorem stronger. It
would also make the open obligation harder to discharge, so this is D4.
The same applies to the three `initial13` supports (26,156,182,208),
(52,130,182,234) and (78,104,182,260), which the matrix records as excluded
by the edge test without R₄.

These replays have no Lean proof. They carry their own **EMPIRICALLY
VERIFIED** labels in the closure matrix, and the checks were not rerun here.

**CONJECTURED.** The two decisions combine. PR #2's
`four_pair_support18_of_noFive` derives membership in the 18 supports from
S(5) ≤ 160 alone. With D1, a listed exclusion replayed without a Ramsey
bound could drop both `RamseyFour60` and `TriangleRamsey 4 62` from its
field among the four open listed fields (`initial13`, `sevenLast`,
`signature905`, `otherSignatures`). `no_sevenPair_of_bounds` is already
proved with `TriangleRamsey 4 62` and could stay as it is. The five-split
row has similar evidence. The
[closure matrix](../research/obstruction-closure-matrix/README.md) records
that the five-split calculation with the 162-site extension "gives a minimum
of six splits without external R₄ or R₅ bounds". That result is
EMPIRICALLY VERIFIED, conditional on S(5) ≤ 161 and its checks. So `no_exactlyFive` could drop `RamseyFive307`. No evidence yet
supports any premise set for `no_sixTo272`.

### 1.3 Where R₄(3) ≤ 60 is load-bearing

**EMPIRICALLY VERIFIED (arithmetic of the existing argument).**
`SparseTerminalRuns` uses the bound once, in
`exists_stepCover_card_le_59`: an alternating selection with four available
colours has at most R − 1 = 59 vertices. That gives 118 sites per colour.
`thirteen_splits_and_saturation` then counts 544 − 4·118 − 59 = 13 splits.
With R₄(3) ≤ 62 the same count is 544 − 4·122 − 61 = −5. With 61 it is 4.
At 61 it gives four splits, which `MixedPair546.four_le_mixedLabels` already
gives from S(5) ≤ 160 alone. At 62 it gives nothing. So
`fourteen_le_splits` cannot be moved to the 62 premise by substitution.
This does not rule out a different argument.

### 1.4 Where S(5) ≤ 160 is consumed

**EMPIRICALLY VERIFIED** by `run.sh nofive`. That probe searches every
theorem's proof term for a binder of type `NoFive` applied as a function. A
grep for binder names had found only the first two of the three:

- `MixedPairCore.pull_mono` and `Reflection546.pullback_two_split_occurrences546`
  apply `NoFive` to a five-colouring of the multiples u·i mod 546 for
  1 ≤ i ≤ 161.
- `SparseTerminal.terminal_step_dvd_and_bound` applies it to the dilations
  i ↦ c(i·d) for d = 1, 2, 3.

Every other theorem receives `NoFive` through these three. The dilation use
also works with `NoFive162`, because 162·3 = 486 < 546. The conclusion then
weakens from x ≤ 161 to x ≤ 162.

For the two multiplier lemmas: replacing `NoFive` by the weaker `NoFive162` keeps the same
multipliers, because an order above 161 in ℤ/546 is at least 182. Every
`hclean`-style certificate would then have to hold for triples with
x + y ≤ 162 rather than 161. The `Multiplier162`/`Threshold162*` modules
do this for the five-split threshold. **CONJECTURED:** the same migration is
feasible for `no_atMostThree`, the four-split rows and `Reflection546*`.
It needs a rerun of each orientation certificate at 162. Until then those
theorems keep S(5) ≤ 160.

## 2. Trusted base and statement fidelity

### 2.1 Whole-library axiom sweep

**EMPIRICALLY VERIFIED.** A memoized walk over the type and value of every
theorem under `ClassicalSchur` (`run.sh axioms`) scanned 1,868 theorems. Exactly 11 reach an
axiom outside `propext`, `Classical.choice` and `Quot.sound`. All 11 are in
`BlueprintS6`, and the axiom in each case is `sorryAx`: the eight open
inputs, `remainingRows`, `no_proper546` and `schurNumber_six`.
`SchurWitness538.schur_six_538` is clean. At HEAD, `lean.yml` checks 18
named declarations and the Comparator audit checks 17, with overlap.
`EditBound545AxiomAudit` (17 declarations behind the "PROVEN in Lean" edit
bound) and `TriadRestrictionAxiomAudit` are not run by any workflow.
`EditBound545AxiomAudit` has no current olean. A sweep in CI would
check every theorem, including `three_le_mixedLabels`,
`six_le_mixedLabels_of_graph_certificates`, `fourteen_le_splits`,
`sixteen_le_deficient` and the `Eleven*` bounds that the notes call PROVEN.
The probe is [`axiom_sweep.lean.in`](../research/proof-strengthening/axiom_sweep.lean.in).

In Lean v4.37.0, `ConstantInfo.value?` returns `none` for a theorem unless it
is called with `allowOpaque := true`. The probe therefore matches on `thmInfo`
directly. A first version that used `value?` reported zero hits, including
for `BlueprintS6`. A CI sweep should keep a known-positive control: for
example, it should fail unless the blueprint's `sorryAx` set is exactly the
eight listed inputs and their three consumers.

### 2.2 Bridges from the premises to the published statements

**EMPIRICALLY VERIFIED (Lean probe).** `NoFive` and the library's `schurNumber` are
connected in both directions, and `NoFive` implies `NoFive162`. Before this,
`schurNumber 5` appeared only in `Multiplier162`, for the 161 bound.

The proofs are in [`bridges.lean`](../research/proof-strengthening/bridges.lean)
(`run.sh bridges`):

```lean
theorem noFive_of_schurNumber_le (h : schurNumber 5 ≤ 160) : NoFive
theorem schurNumber_le_of_noFive (h : NoFive) : schurNumber 5 ≤ 160
theorem noFive162_of_noFive (h : NoFive) : Multiplier162.NoFive162
```

### 2.3 The lower bound as a statement about `schurNumber`

**EMPIRICALLY VERIFIED (Lean probe).** The library proves `∃ c, SchurColoring 545 c` but has no
theorem `545 ≤ schurNumber 6`. The inequality appears only inside the
conditional `schurNumber_six_of_rows`. One line supplies it (also in
`bridges.lean`):

```lean
theorem le_schurNumber_six_545 : 545 ≤ schurNumber 6 :=
  le_csSup (bddAbove_schurColoring 6) BlueprintS6.exists_schurColoring545
```

The [universal-obstruction review](skeptic-universal-obstruction-2026-12-17.md)
cites `ClassicalSchur.le_schurNumber_six_545`, which is not declared here.
**CONJECTURED (proposal).** A Lean-core-only statement of the 545 bound
would give it the trusted-statement standard of `SchurSix538.lean` and
`Challenge.lean`.

## 3. Hypotheses that the proofs do not use

**EMPIRICALLY VERIFIED.** Batteries' `unusedArguments` linter checks only
binders before the colon. Over 3,218 declarations it reports eight unused
instance arguments and nothing else:
`CleanRowBounds.fibre`, `finite_card_lt_of_triangle_free`,
`IndependentSwaps.indexed_swap_bound`, `IndependentSwaps.partial_columns_bound`,
`RowPlacement42.parityCount_map_addRight`,
`SevenColumnCounting.indexed_incidence_bound`,
`TranslationCharge.indexed_charge_bound` and `TranslationCharge.alignment_count`.

A transitive analysis was also run. It treats a hypothesis as unused when
every occurrence sits in an argument slot that the called theorem itself
ignores, applied recursively. It covers binders after the colon. Over 1,518
non-auxiliary theorems (`run.sh unused`,
[`deep_unused.lean.in`](../research/proof-strengthening/deep_unused.lean.in)),
it reports:

| Theorem | Unused Prop hypotheses | Note |
|---|---|---|
| `BlueprintS6.no_sevenPair` | `RamseyFive307`, `LowEndpoints c` | Kept as the original row interface; `no_sevenPair_of_bounds` is the stronger form. |
| `card_nbhd_le_five`, `exists_col_notMem_of_sixteen_le` | symmetry of `col` | Already documented in the docstring. |
| `erProperty_of_ramseyBound` | positivity and average of `A` | Intentional ("whatever the average"). |
| `CleanRowBounds.rowColumn42_pairwiseDisjoint` | two `∈ Finset.univ` facts | Trivial. |
| `IsolatedTriples.Graph.restrict` | `_hb : b ∈ K` | Named as unused. |
| Two `sizeOf_spec` lemmas | structure fields | Auto-generated. |

Apart from `no_sevenPair`, the scan found no spine hypothesis that its proof
ignores. The scan errs toward reporting a hypothesis as used:

- Only the leading lambdas of a theorem's value are analyzed. A hypothesis
  introduced later inside a tactic proof is not examined.
- Every argument of a definition, constructor, recursor or matcher counts
  as used. A hypothesis that only feeds a discarded `have`, a `match` motive or
  `Exists.casesOn` therefore counts as used.
- An occurrence in a later binder's type counts as used.
- It was checked against one known positive, `no_sevenPair`. Its
  unused-binder positions agree with the source.

A hypothesis the scan reports as used may still be removable. A weaker
spine premise has to come from a new argument or from such a reading.

### 3.1 Per-cluster review of headline theorems

**Applied.** Commit `15b67f7` puts every item below into the library,
including the two CONJECTURED ones (`seven_le_universal` without `hr`, and
the cycle and gcd forms for odd h). The probe files were removed. Library
names: `eight_le_hits`, `foldedSites`/`universal_fold`,
`no_two_of_ne_273`, `no_two_general`, `blockerCount_le_card_ne_local`,
`fixed_pairs_le_fixed_changes`, `MatchedAt`/`colourSupportAt` with
`matchedParity_odd` and `doubledMatched{Disjoint,Card,Cycle,Gcd}_odd`,
`finite_card_lt_of_two_avoided`, `eighteen_le_rainbow_add_splits_of_91`,
`Threshold162.six_le_mixedLabels_of_schurNumber` and
`schur_six_bounds_of_four_sixty`. The rest are in-place changes to the
theorems named in the first column.

None of these items changes a premise of the conditional S(6) theorem.
Label key:

- **EV (rerun):** EMPIRICALLY VERIFIED (Lean probe). Recompiled from the
  named probe, since removed. Every such probe printed only `propext`,
  `Classical.choice` and `Quot.sound`, or a subset.
- **EV (agent):** EMPIRICALLY VERIFIED (Lean probe). The review agent
  compiled it and reported only the standard axioms. Its probe file was not
  kept.
- **CONJECTURED:** the agent did not compile it.

File paths are relative to `lean/ClassicalSchur/`.

**Weaker hypotheses**

| Theorem | Strengthening | How | Label |
|---|---|---|---|
| `eight_le_universal` (`CoverEight545`) | `eight_le_hits`: from `∀ r ∈ constraints, S ∩ r.toFinset ≠ ∅` alone, 8 ≤ S.card. No `Universal` and no range hypothesis. | the existing body after its first `have`; about five lines inside the file, because `Hits`, `row_hit`, `no_cut`, `replay` and `hint` are private | EV (agent) |
| same | `eight_le_universal_unnormalized`: `Universal S → 8 ≤ S.card` without `hr : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 273` | recolour 0 as 0 and every x ≥ 546 as 1, so no out-of-range x can witness; then fold S by x ↦ min x (546−x) | EV (rerun) |
| `seven_le_universal` (`CoverLower545`) | the same fold removes `hr` | as above | CONJECTURED |
| `TwoException.no_two` | `no_two_of_ne_273` replaces `0 < d.val`, `d.val < 273` and `d ≠ 182` by the single `d ≠ 273` | for d ∈ {0, ±182}, the nonzero part of `offsets d` lies in `offsets 1`; for d.val > 273, use `offsets (−d)`. The case d = 273 does not reduce this way | EV (rerun) |
| `absorptionCost_eq` (`IntervalAbsorption`) | holds without `hLU : L ≤ U`: `absorptionCost_eq_without_le` | when U < L both sides are 0 | EV (rerun) |
| `blockerCount_le_card_ne` (`ColouringRules`) | `SchurColoring M c'` can be replaced by "c' has no blocker of M in colour c' M" | the proof uses only that consequence. Probe `blockerCount_le_card_ne_local`, which also restricts the count (below) | EV (rerun) |
| `triangleRamsey_succ_of_odd` (`SchurBound`) | `hN : 2 ≤ N` follows from `hN' : Odd (N − 1)` | `omega` on the witness of `hN'`; in `rerun_three.lean` | EV (rerun) |
| `Threshold162.six_le_mixedLabels_of_graph_certificates` | takes `Threshold162.NoFive162`, a second constant with the same body as `Multiplier162.NoFive162`. The `schurNumber` bridges exist only for the `Multiplier162` constant. A wrapper with premise `schurNumber 5 ≤ 161` compiles | `Multiplier162.noFive162_of_schurNumber_le`, accepted by definitional unfolding. The strength is unchanged; the fix is to remove the duplicate constant | EV (rerun) |

**Stronger conclusions and generality**

| Theorem | Strengthening | How | Label |
|---|---|---|---|
| `matchedParity545` (`MatchedParity545`) | for every odd h: from `SchurColoring (2h−1) w`, a matched with w a = w(2h−a) = i, w b = w d = i and (a+b) % h = d % h, it follows that a+b+d is odd. h = 273 gives the library case | split by (a+b)/h < 4 and d/h < 2, then `interval_cases`. Probe `matchedParity_odd` | EV (rerun) |
| `doubledMatchedDisjoint545`, `doubledMatchedCard545` (`MatchedSupport545`) | every odd h; the card form becomes 2·\|S\| + 1 ≤ h | the library proof with 273 replaced by h, a two-lift lemma and `ZMod.natCast_eq_natCast_iff'`. Probes `doubledMatchedDisjointOdd`, `doubledMatchedCardOdd` | EV (rerun) |
| the cycle and gcd forms in `MatchedSupport545` | the same generalization | — | CONJECTURED |
| `seventeen_le_rainbow_add_splits` (`RainbowColumns182`) | if 91 ∈ `mixedLabels w`, then 18 ≤ rainbow + splits | 91 folds to itself, outside 1..90. Probe `eighteen_le_rainbow_add_splits_of_91`, with the library's hypotheses `w 182 ≠ w 546` and `w 364 ≠ w 546` | EV (rerun) |
| `one_column_restriction` (`RainbowColumns182`) | the docstring says both central colours avoid the terminal colour, but the conclusion is only `15 ≤ (rainbowLabels w).card`. The unchanged proof gives `w 182 ≠ w 546 ∧ w 364 ≠ w 546 ∧ 15 ≤ …` | the proof already builds both facts as `ha` and `hb`. Probe `one_column_restriction_central` | EV (rerun) |
| `blockerCount_le_card_ne` | the count can be restricted to sites x with c x = c' M | `blockerCount_le_card_ne_local` | EV (rerun) |
| `finite_card_lt_of_triangle_free` (`FiniteTriangleRamsey`) | `Fin 6` can be any `Fin m` | the proof uses only `Fin.val` injectivity. Probe `finite_card_lt_of_triangle_free_fin` | EV (rerun) |
| `finite_card_le_61_of_two_avoided` | `Fin (k+2)` and any `TriangleRamsey k N` give V.card < N | `finite_card_lt_of_two_avoided` | EV (rerun) |
| `schur_six_bounds_of_four_sixtyOne` (`SchurBound`) | the library's six-colour corollaries start from `TriangleRamsey 4 61`. At the blueprint premise `TriangleRamsey 4 60` they give `TriangleRamsey 6 1778` and `¬ CoveredBySumFree (Icc 1 1777) 6`, so S(6) ≤ 1776 conditional on R₄(3) ≤ 60. Neither parity step applies. The centred bound, which gives 1801 at 61, gives only S(6) ≤ 1777 here. 1776 is Masbatin's conditional bound (§5.2). The conditional S(6) = 545 theorem already uses this premise | `triangleRamsey_succ` twice; in `rerun_three.lean` | EV (rerun) |

**Doc claims with a Lean statement that the notes do not link**

| Note | Claim | Lean | Label |
|---|---|---|---|
| [two.md](../research/five-split-strengthening/two.md), [lean-status.md](../research/five-split-strengthening/lean-status.md) | no cover by any set of at most two unsigned differences from 1,…,272 | Lean states only {182, d}. `no_two_general` proves it for any d₁, d₂ ≠ 273 with exceptional set {±d₁, ±d₂}: `htri` at (182, 364) with `hsym` puts ±182 in the set, then `no_two'` applies. The note's differences lie in 1,…,272, so the condition ≠ 273 excludes none of them. The one set `no_two_general` leaves open is {±182, 273}, which lies outside the note's claim | EV (rerun) |
| [edit bound](../research/edit-bound-545/README.md) | at least \|P\| fixed c-sites change, for a general partial colouring K | not in the library, which has only the total-colouring `blockerCount_le_card_ne`. Probe `fixed_pairs_le_fixed_changes`: for any `K : ℕ → Option (Fin n)` and `SchurColoring M v`, #{a ∈ [1, M/2] : K a = K(M−a) = some (v M)} ≤ #{x ∈ [1, M−1] : K x = some (v M) ∧ some (v x) ≠ K x}. Recipe: complete K by `getD (v x)` and apply the restricted `blockerCount_le_card_ne` above | EV (rerun) |

The four PROVEN claims of [local-counts](../research/local-counts/README.md)
still have no Lean counterpart in `IndependentSites`. The agent judged the
third of them closest to the restricted `blockerCount_le_card_ne`, but that
probe does not cover it. CONJECTURED.

In the Charge/DFT/Seven cluster the agent found nothing. `Orthogonal` is
already discharged by `orthogonal_fast`.

## 4. Documentation

### 4.1 Pen-and-paper claims that already have Lean proofs

**EMPIRICALLY VERIFIED** by reading the statements. The following paragraphs
say PROVEN or PROVEN (pen-and-paper) without linking the Lean theorem:

| Note | Claim | Lean theorem |
|---|---|---|
| [edit bound](../research/edit-bound-545/README.md) | At least \|P\| fixed c-sites change | the instance for the 23 locked cores, `Locked545.fixed_distance_by_colour` (`LockedDistance545`). The library has no general-K lemma; §3.1 gives a probe for one |
| same | a + b ≡ d (mod 273) forces a + b + d odd | `matchedParity545` |
| same | S and S + a are disjoint | `doubledMatchedDisjoint545` (linked only via the module) |
| same | at least eight pairs | `CoverEight545.eight_le_universal` |
| [two.md](../research/five-split-strengthening/two.md) | no two-exception cover | `TwoException.no_two`, for the exceptional set {182, d} only (§3.1) |
| [threshold.md](../research/five-split-strengthening/threshold.md) | 162-site multiplier test | `Multiplier162.passes_test` |
| [five-split strengthening](../research/five-split-strengthening/README.md) | "If m ≠ q is a label and all labels in O(m) … have chosen colour A, then m is split" | `GreedyEndpoint.mixed_of_greedy_orbit` (`GreedyEndpoint546`), with M = 3q |
| same | label 182 splits, and the projected triangle condition | 182 ∈ `mixedLabels` and `ThreeSplit.covers_of_available` (`ThreeSplitCore`) with the `selected` endpoints |
| [universal obstruction](../research/universal-obstruction/README.md) | a monochromatic modular triangle forces two split occurrences | `modular_triangle_two_splits` (`TriadRestriction`) |

The last three rows were found by the per-cluster review (Coverage). Their
Lean statements were then compared with the notes, which is how every row
here was checked. Probes, since removed, also restated two of the three
claims in the note's own wording and derived them from the library. All
three are EV (rerun):

- **Endpoint lemma:** `endpoint_lemma_note`. It defines the note's d(z) as
  the smaller of the nonnegative residues of z and −z mod M, and the note's
  choice rule.
- **Modular triangle:** `modular_triangle_two_splits_note`.
- **Label 182 and the triangle condition:** `two_split_occurrences_note`
  states the conclusion in the note's wording. Three links are matched only
  by reading:
  - the library's `projected` colouring is the note's "chosen colour of
    d(v−u)";
  - the claim of at most five colours comes only from the `Fin 5` type of
    `projected`;
  - any triangle translates to one through 0.

Before that review, a name search had found no counterpart for the
five-split claim. The four [local-counts](../research/local-counts/README.md) PROVEN claims still
have no Lean counterpart and are candidates for formalization.

### 4.2 A PROVEN label whose proof is not in this repository

The closure matrix labels the 16-split bound for the two-site terminal class
as PROVEN, conditional on S(5) ≤ 160 and R₄(3) ≤ 60. It adds that "the
stronger internal proof records are not yet published here". The public
theorem `fourteen_le_splits` gives 14. Under the project's rules the 16- and
17-split claims should cite their proof records. Without an audit they
should not carry PROVEN.

### 4.3 Cited names that do not resolve in this library

**EMPIRICALLY VERIFIED** by `run.sh docnames`. It resolves every inline-code
identifier in the tracked Markdown against the library declarations. The
first run was at `136d419` against 3,093 declarations. Excluding axioms,
module names, files and the four PR #2 exports, these do not resolve:

- [universal-obstruction review](skeptic-universal-obstruction-2026-12-17.md):
  `ClassicalSchur.le_schurNumber_six_545` and `SevenDeficient182.seven_le_deficient`.
  Neither is declared in this library.
- Same review: `FoldedPullbackRigidity.sameLabel_nsmul`,
  `PullbackOccurrences.pullback_two_split_occurrences546` and
  `ObstructionClosureProducers546.no_atMostThree` use the file name. The
  namespaces are `FoldedPullback`, `Reflection546` and `ObstructionClosure546`.
- `SchurSixClaims.schurNumber_six` is in the Comparator library, which
  the probe did not import.

### 4.4 The 538 paper

[`paper/schur-six-538.md`](../paper/schur-six-538.md) proves S(6) ≥ 538.
It says 537 is "the largest lower bound in the sources that we read on
11 November 2026". Eşer's preprint of 12 December 2026 gives 545 and cites
538 as the bound it improves (§5.2). **CONJECTURED (proposal).** A revision
could cite that preprint. It could also add the library's own contribution
at 545, the kernel-checked lower bounds on the number of distinct partitions
(`Family545.many_partitions`, `Stronger545.many_partitions`). Whether to
revise a published Zenodo record is D5.

## 5. Literature

The sources were searched in the local `nthdegree docs` corpora first.
Handles are `corpus handle`. Statements marked *read* were checked in the
chunk text for this survey. The others come from a delegated search that
read the chunks.

### 5.1 Status of the external premises

| Premise | Strongest source | Refereed | Certification |
|---|---|---|---|
| S(5) ≤ 160 | Heule, AAAI 2018, doi 10.1609/aaai.v32i1.12209 (`heule-aaai2018` 8WKFTN); preprint arXiv 1711.08076 (`h17-…` 6F8EYV) | yes | 2.18 PB compressed LRAT, checked by an ACL2-verified checker. The CNF encoder was not verified. No Lean, Isabelle or Coq formalization found. |
| R₄(3) ≤ 62 | Fettes, Kramer and Radziszowski, Ars Combin. 72 (2004) (`fkr04…` KWSGV0) | yes | Custom search, no certificates. |
| R₄(3) ≤ 60 | Tatarević, arXiv 2610.36648v2, 6 Nov 2026 (`tatarevic-2610-36648v2` G9H7E3) | no | *Read* (4V3FBG, 7SRFHN). 296,081 formulas returned UNSAT under both Kissat and CaDiCaL. "Lean checks the classification certificates, but not the SAT exclusions." v1 claimed 61 and is a different document; the library holds only v2. |
| R₅(3) ≤ 307 | Radziszowski DS1 rev. 18, 24 Apr 2026 (`r26-radziszowski…` ACAFA5) | survey | Recurrence from R₄(3) ≤ 62; nothing sharper found. R₄(3) ≤ 60 would give 297. |
| S(4) ≤ 44 | Golomb and Baumert, JACM 1965 (`gb65…` DHKBMK) | yes | Backtrack search, no certificate. |

Consequences for the strengthening items:

1. **R₄(3) ≤ 60 is the weakest-supported input.** It rests on an
   unrefereed preprint whose SAT exclusions are not proof-checked. R₄(3) ≤ 62
   is refereed. **CONJECTURED** (the evidence
   is the empirical notes of §1.2): after D1 and D4 the conditional theorem's
   external inputs would be S(5) ≤ 160, which has a verified-checker
   certificate, and R₄(3) ≤ 62. The second enters only through the
   already-proved `no_sevenPair_of_bounds`.
2. **S(5) ≤ 160: the trust gap is the encoding.** **CONJECTURED (proposal).**
   Define in Lean the plain CNF for five-colourings of [1,161] and prove that
   a proper colouring yields a satisfying assignment. This would turn `NoFive`
   into the single named premise "this CNF is unsatisfiable", the form in
   which Heule's checked certificate speaks. It does not cover Heule's
   symmetry-breaking re-encoding step, which has its own DRAT proof and
   would need a separate bridge. `UniformK60.ramsey60_of_exact_unsat` follows
   the same pattern.
3. **S(4) ≤ 44.** In Lean it appears only as the inline premise of
   `CapInteraction.palette_from_noFour` and `not_both_shapes` (§1.1). Several
   EMPIRICALLY VERIFIED projection-182 branches in the closure matrix are also
   conditional on it.

### 5.2 Bounds on S(6)

- **Lower bounds.** 536 is from Fredricksen and Sweet, EJC 7 (2000) (`fs00`
  WFJ7EQ). 537 is from Chen, Zhu and Long, arXiv 2610.31362 (preprint). 538 is
  McKenna's Zenodo record. 545 is from Eşer, 12 Dec 2026, preprint v1, not peer
  reviewed (`e26-eser…` 9KSCN3, *read*). Eşer's partition is checked in Lean;
  his distance claim (≥ 50 changes on [1,539] from his family C) is checked
  only by Python (T1ERFA, *read*). This repository's edit bound
  (`Locked545.fixed_distance_by_colour`, ≥ 51 changes from completions of 23
  locked patterns) is a different statement and is checked in Lean.
- **Upper bounds.** S(6) ≤ 1836 is from Eliahou and Revuelta, Discrete Math.
  2021 (`er21` NTP0FC), via S(k) ≤ R_k(3) − 2. Masbatin (Zenodo, unrefereed)
  gives 1776 conditional on R₄(3) ≤ 60. The library's lemmas give the same
  1776 from `TriangleRamsey 4 60` (§3.1). No published upper bound below 1776
  was found.

### 5.3 Structural results that bear on the steps here

- No published one-step extension lemma, prefix reduction to 545, or bound on
  the number of disagreeing pairs (x, 546 − x) was found. The search covered
  Abbott–Hanson, Rowley, Ageron et al. and Exoo. This records a search, not a
  proof of absence.
- Fredricksen and Sweet's symmetric partitions allow exactly the pair
  ((n+1)/3, 2(n+1)/3) to disagree, which is (182, 364) here (`fs00` 4YGVVX).
  Multiplying by a unit modulo n+1 preserves symmetric sum-free partitions.
  The multiplier pullbacks in `pull_mono` use the same maps i ↦ u·i mod 546.
  Whether the repository's argument descends from that paper was not checked.
- Masbatin Cor. 6.4 (`m26b…` 52TVYE, unrefereed): every finite set of Schur
  triples that refutes six-colourings contains a triple whose smallest term
  is at least 176. **CONJECTURED (cross-check).** It constrains the same
  objects as the eight-pair lower bound `CoverEight545.eight_le_universal`.
  A Lean statement of the 176 bound for the fixed tests used here would be an
  independent check.

## 6. Routes checked that give nothing

- R₄(3) ≤ 62 in `SparseTerminalRuns`: the count becomes negative (§1.3).
- Deleting hypotheses from the spine: only `no_sevenPair` (§3).
- A smaller certificate for S(5) ≤ 161 or a published bound on disagreeing
  pairs (x, 546 − x): none found (§5).
