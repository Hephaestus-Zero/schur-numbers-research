# Formalization review: the universal obstruction at 546

**Target:** `../schur-numbers/docs/classical-schur-s6/universal-obstruction.md`
in the main `schur-numbers` repository, as inspected on 2026-12-17 Pacific.

**Verdict: NEEDS WORK.** This is a scoped review of formalization coverage,
not a complete audit of every mathematical claim or computational receipt in
the note. The conditional implications identified below have since been built
and independently reviewed; the remaining computational receipts have not
thereby been certified. The ledger includes progress through 2026-12-18.

## Claim and task ledger

| Note | Evidence inspected | Assessment |
|---|---|---|
| Lines 10–22: lower bound and row coverage | `ClassicalSchur.le_schurNumber_six_545`; `ObstructionClosure546.unique_row`, `unique_word_row`, `unique_first546_row`, `proper_first546` | Formalized; the cited coverage audit and axiom record should be consulted for their exact scope. Coverage alone does not exclude the rows. |
| Lines 125–131: complementary-pair extension test | `OneStepExtension.no_six_colour_extension_545_iff` | Formalized, including the midpoint. |
| Lines 30–34, 494–540: seven deficient labels; tasks 1–2 | `Projection182`, `CliqueSubgroup182`, `SevenDeficient182.seven_le_deficient`; `seven-deficient-lean-plan.md` records a pinned build, axiom checks and independent source audit | Already formalized with the stated assumptions; do not treat these tasks as open. |
| Lines 279–285, task 33 at 790–793: listed-row endpoint restriction | `Reflection546.listed_low_endpoints18` and `listed_row_low_endpoint18` in this research checkout | **PROVEN**, conditional on `NoFive` and the stated listed support. The result avoids `RamseyFive307`; its source was independently reviewed, the target built, and the new lemma uses only standard Lean axioms. It does not exclude the row. |
| Task 3, lines 541–551: independently pinned blockers | `MultipleProjection.no_extension_of_three_witnesses`, `no_extension_of_independent_blockers545`, and `no_extension_of_exterior_blockers545` in this research checkout | **PROVEN**, conditional on the stated pins and blockers, including the midpoint. The module built, a fresh import checked its axioms, and the argument was independently reviewed. Existence of the blockers is a separate obligation. |
| Task 5, lines 560–568: propagation checker | `PropagationCertificate`, `PropagationBridge`, and `Product2517Certificate` in this research checkout | **PROVEN**, conditional on the specified pins: singleton, conflict and bounded exterior witness checks preserve proper completions; six branches cover all colours. Lean checked the product-2517 trace and established that no proper 546-colouring agrees with its 140 singleton pins. The checker and trace were independently reviewed; this does not establish that all prefixes belong to the product family. |
| Lines 35–47 and tasks 15–19: four-split exclusions | `ObstructionClosureProducers546.no_atMostThree`, `no_outside18`; `SevenFullExclusions`, `TranslationChargeMasks`, `HalfSumset`, `MarkAveraging42` and `BlueprintS6.no_sevenPair` in this research checkout | The first two row producers exist. **PROVEN**, conditional on `NoFive` and `TriangleRamsey 4 62`: both `sevenPair` supports are impossible; the blueprint uses these theorems. **PROVEN**, under their explicit hypotheses: the two recorded 78-cycle masks give the stated translation-charge inequality; the signed-residue empty-row bound follows from row addition and large signed rows; and the 18-mark averaging inequality follows from its coverage and overlap assumptions. These results built and were independently reviewed. The clean-intersection condition, application of the row assumptions, remaining listed-row exclusions and exhaustive search coverage remain separate obligations. Replay counts are not Lean certificates. |
| Lines 48–104 and tasks 20–32: five splits; task 16 | Five-split computational filters, survivors and reductions in the note | Necessary-condition checks and their completeness require formalization. Five-split exclusion remains open; survivors are not witnesses. |
| Task 4: strict translates | `StrictTranslate42.strict_overlap`, `index4_card_le` | **PROVEN**, for the stated hypotheses, including the recorded mask. Five-support coverage remains separate. |
| Task 6: gap-39 residue bound | `FiveWitness.card_residue_pair_le_nineteen_of_no_gap39_witness` | **PROVEN** for any number of colours, without assuming properness, given no exterior gap-39 witness. |
| Task 7: locked patterns | `LockedCore.core_spec`, `agree_on_core_of_card_edits_le_one`, `RadiusBound.card_edits_renamed` | **PROVEN** for the greatest locked core and its single-site consequence. The radius-22 replay remains a separate premise. |
| Tasks 8–9: clean parts and pruning | `CleanRowBounds.fullColumn_lower_bound`, `cleanBound_insert_iff`, `two_parts_of_saturated_rotation_representatives` | **PROVEN** for the general implications under their stated partition and rotation assumptions. Concrete representative witnesses and profile coverage remain open. |
| Task 10 and part of task 18: exterior rows | `ExteriorRows42.row_neg`, `disjoint_row_sum`, `double_row_empty`, `signed_large_bound` | **PROVEN**, conditional on a proper 545-colouring and all split labels being multiples of 13. Wrapped sums and repeated summands are covered; the mark and profile certificates remain separate. |
| Task 11: three-layer inequality | `ColumnLayers42.row_three_layers_bound` | **PROVEN**, conditional on a proper 545-colouring, split labels divisible by 13, and the stated nonempty layer hypotheses. |
| Task 12: ordinary shifted patterns | `OrdinaryShift.card_lt_ramsey_int_of_nonempty`, `card_le_one_of_all_int` | **PROVEN** for integer starts and shifts with a nonempty prescribed colour set. The matched cyclic version, orientation and reserve remain separate. |
| Tasks 13–14: row graph and placement | `SevenStarts.seven_starts_one_row`, `RowPlacement42.disjoint_differences_distanceMask`, `WeightedRowOrder.sortRows_spec` | **PROVEN**, under their stated graph, colouring and permutation-invariance hypotheses. The concrete mask-pair checks, reserve transfer and placement enumeration remain open. |
| Task 21: terminal-colour blockers | `collapseBlocker_of_excluded_support`, `Reflection546.matched_candidate_of_excluded_support` | **PROVEN**, conditional on the stated excluded-support and no-pure-split hypotheses, including the candidate double, sums and differences. The pruning implementation and finite exclusion coverage remain open. |
| Tasks 22 and 27: folded pullbacks | `FoldedPullbackRigidity.sameLabel_nsmul`, `foldedMultiplier546`, `PullbackOccurrences.pullback_two_split_occurrences546` | **PROVEN**, under their explicit hypotheses; the occurrence checker is sound for supplied certificates. Concrete five-split orientation certificates and shared-label partition coverage remain open. |
| Task 23, sparse terminal colour | [`seventeen_le_splits_of_six_dvd`, `seventeen_le_splits` and `two_terminal_sites_of_le_sixteen`](../lean/ClassicalSchur/SparseTerminalSeventeen.lean), [signed cuts](../lean/ClassicalSchur/SparseTerminalSigned.lean) | **PROVEN (Lean), conditional on R₄(3) ≤ 60 and S(5) ≤ 160.** For a proper word through 546 with exactly two terminal-colour sites, 17 pairs must split. The direct bound takes 6 ∣ x in place of `NoFive`. The corollary for at most 16 splits gives two distinct labels carrying the terminal colour. |
| Tasks 40–41: switching at 182 | `EdgeSwitch182.switch_of_paired_views`, `local_selection_criterion`, `allowed_of_blockerOffsets`, `switched_eq_base_of_forbidden` | **PROVEN**, under their stated paired-view and colouring hypotheses. Constructing the concrete paired views and proving pattern coverage remain separate. |
| Task 42: disjoint monochromatic triples | `IsolatedTriples.Graph.incidence`, `two`, `three`, `four_linear`, `five_325` | **PROVEN** under the stated graph hypotheses; the 325-vertex five-colour bound additionally assumes `TriangleRamsey 4 60`. The translated-mark applications remain separate. |
| Task 48: five residues | `FiveResidues.card_le_four` | **PROVEN** under its stated proper-colouring and three-colour palette hypotheses, including repeated residues and the antipodal step. The selector and deficiency implications below use this result. |
| Task 49: subgroup selector | `SubgroupSelector182.exists_selector`, `four_outside_multiples14`, `four_outside_multiples13` | **PROVEN** under the stated selector and negative-coverage premises. The concrete orbit coverage and negative searches for the two subgroups are not yet certified. |
| Task 50: translated intersections | `Translated182.fifteen_le_deficient` | **PROVEN**, conditional on a proper 546-colouring with both central endpoint colours different from the terminal colour: at least fifteen labels in 1–90 are deficient. No external Ramsey input, parity or trimming hypothesis is needed. Deficiency alone does not exclude a split row. |
| Task 60: step and subgroup bounds | `StepBall`, `SubgroupCycleBounds`, `SubgroupChargeBounds` | **PROVEN** for the stated deficit, walk, coset-cycle and occupancy hypotheses. The concrete matched-child covers and 546-cycle column counts remain to be constructed. |
| Task 61: zero-sum triples | `ZeroSumTripleBudget` | **PROVEN** for the stated translation, outsider and endpoint bounds, including the 546-to-182 fibres. Concrete pivot caps, outsider selections and the search replay remain separate. |
| Task 62: destination bound | `Translated182.sixteen_le_deficient` | **PROVEN**, conditional on a proper 546-colouring and both central endpoint colours avoiding the terminal colour: at least sixteen labels in 1–90 are deficient. This uses the elementary four-colour bound 66, not the external bound 60. |
| Task 63: exclusive palette | `ExclusivePalette182` | **PROVEN** for the 65,160 triple-intersection threshold and its stated colouring hypotheses. The separate diagonal and four-cycle threshold certificate remains open. |
| Listed-row consequences | `Translated182.seventeen_le_rainbow_add_splits`, `singleton_row_restriction`, `one_column_restriction` | **PROVEN** under their stated properness, endpoint and listed-support hypotheses. They force rainbow columns in certain orientations and supports but do not exclude a row. |

Additional progress on the four-split cases:

- **PROVEN**, subject to its stated row and overlap hypotheses: `ChargeCorrelationBridge.tight_forces_periodic` forces period 3 or 26 when equality holds in the second mask's charge inequality.
- **PROVEN**, under their explicit hypotheses: `ChargeColourLoss.three_colour_loss` gives a five-unit saving; `ProjectedWindow49Geometry.site_rows_le_49` gives a 49-site bound from the specified support, three terminal-colour equalities, and clean-subset budgets. Deriving the budgets and the remaining hypotheses from a colouring, identifying the required even forbidden shifts, and certifying partition coverage remain open.
- **PROVEN**, under the stated abstract swap and occupancy assumptions: `IndependentSwaps` proves swap accounting and a three-cycle bound, including numerical consequences for signatures 905 and 3109. `Swap42Certificate.retained_clean` checks 196 clean-mark cases for 85 supplied assignments. Coverage of the assignments, the colouring bridge and profile coverage remain open.
- **PROVEN**, with the stated cleaning and row hypotheses: `TranslationCharge42` gives the order-three column charge, `FoldedMarkRows42` supplies an 18-mark overlap bound for 85 retained labelings, and `RetainedCharge42` proves the charged-mask premise for 72 of them. The predecessor assignment list, actual-row clean-bound transfer and profile coverage remain open.
- **PROVEN** for the supplied finite records: `Retained78Witnesses`, `Retained78Arithmetic`, and `Retained78Links` check 570 reserve witnesses, numerical data for 1,404 grids, and their linkage. Deriving the reserve inequality from a colouring and Ramsey input, and proving that these grids cover all relevant partitions, remain open.

## Priority and limitations

1. Tasks 33 and 3 are now formalized as conditional implications. They do
   not discharge a matrix row or prove the universal witness hypothesis.
2. Task 5 now has a checked certificate interface and one checked product
   instance; other instances and family coverage remain separate work.
3. Tasks 15–19 and 16 address the unverified bridge from the four-split
   replays to complete Lean row exclusions. Tasks 20–22 and later work concern
   the unresolved five-split case. Six or more splits also remain open.

The numbered handoff items are not all independent open theorems: the note
marks tasks 1–2 complete, and several other items contain both proved general
lemmas and separate unchecked finite coverage claims. This review does not
assert that every declaration outside the selected items is absent, and it
does not certify the note as a whole.
