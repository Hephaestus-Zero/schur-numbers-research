# S(6) obstruction closure matrix

Last reconciled 19 December 2026 Pacific. [Proof overview](../universal-obstruction/README.md)

This snapshot records the project’s proof status and computational counts.
The numbered tasks and theorem names identify work in the full proof
development. Only some of those proofs and computations are included
in this repository.

**CONJECTURED.** S(6) = 545 for ordinary Schur colourings, including
doubled summands. The lower bound is checked. The upper bound is open.

**PROVEN (Lean), conditional on S(5) ≤ 160.** Every proper six-colouring
through 546 has **at least five splits** without any external Ramsey bound:
[`BlueprintS6.five_le_mixedLabels_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean)
combines `no_outside18_of_noFive`, `no_sevenPair_of_noFive`,
`no_sevenLast_of_noFive` and the Ramsey-free exclusions in
[`Initial13Exclusion`](../../lean/ClassicalSchur/Initial13Exclusion.lean),
[`Signature905Exclusion`](../../lean/ClassicalSchur/Signature905Exclusion.lean)
and [`OtherSignaturesExclusion`](../../lean/ClassicalSchur/OtherSignaturesExclusion.lean).
The earlier empirical checks in
[the four-split replay](../../docs/skeptic-Centre-and-sevenLast-2026-12-19.md#four-split-replay)
and the older R₄(3) ≤ 60 replay of the last 85 assignments are retained below
for comparison.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 161 and the shared
mathematical deductions and graph checks.** The [five-split calculation](../five-splits-546/README.md),
with the [162-site extension](../five-split-strengthening/threshold.md),
gives a minimum of six splits without external R₄ or R₅ bounds. Independent
coverage and alternate graph replays have passed; a complete independent
audit of the shared deductions and mark data remains open. The case of
six or more splits remains open.

**PROVEN (Lean), conditional on S(5) ≤ 161, `Old161GraphCertificate`
and `New162GraphCertificate`.**
[`six_le_mixedLabels_of_schurNumber`](../../lean/ClassicalSchur/Threshold162Closure.lean#L168)
gives at least six splits in a proper word through 546.
The [Lean status](../five-split-strengthening/lean-status.md) lists what
the two graph replays still have to supply.

Some results below still rely on internal Lean files or computational
records. The [public Lean blueprint](../../lean/ClassicalSchur/BlueprintS6.lean)
now has four open obligations, consisting of the five-colour input,
R₄(3) ≤ 60 (retained for compatibility with the two remaining open row
signatures), and the two remaining split-count exclusions (`exactlyFive` and
`sixTo272`).

**PROVEN (Lean).** The [numerical bounds](../../lean/ClassicalSchur/SixClosure.lean)
include `schurNumber_six_lower`, giving 545 ≤ S(6). The theorem
`noFive_iff_schurNumber_le` proves both directions between S(5) ≤ 160
and the absence of a proper five-colouring through 161. The five-colour
bound itself remains an input.

**PROVEN (Lean), conditional on those open inputs.**
[`schurNumber_six_of_obligations`](../../lean/ClassicalSchur/SixClosure.lean)
combines the nine rows with the 545 construction. The [Comparator
challenge](../../lean/comparator/six/SchurSixChallenge.lean) states both
the implication and the unconditional equality. The implication,
unique-row, lower-bound and five-split proofs are complete. The equality is open.

**PROVEN in Lean, conditional on S(5) ≤ 160 and two row exclusions.**
[`schurNumber_six_of_two_rows`](../../lean/ClassicalSchur/FourSplitClosure.lean)
uses no Ramsey premise and closes all seven rows through four splits
(`atMostThree`, `outside18`, `initial13`, `sevenPair`, `sevenLast`,
`signature905` and `otherSignatures`). Its only remaining row inputs are
`exactlyFive` and `sixTo272`. Both `five_le_mixedLabels_of_noFive` and
`schurNumber_six_of_two_rows` are included in the twelve
[Comparator targets](../../lean/comparator/six/closure.json).

**PROVEN (Lean), conditional on S(5) ≤ 160 and seven row exclusions.**
[`schurNumber_six_of_seven_rows`](../../lean/ClassicalSchur/SixClosure.lean)
uses no Ramsey premise. It takes the five listed exclusions with the
low endpoints forced, plus the exactly-five and six-to-272 exclusions
with 182 among the splits. The two extra exclusions relative to the open rows are
`sevenPair` and `sevenLast`.

**PROVEN in Lean, conditional on S(5) ≤ 160 and six specialized row
exclusions.** [`schurNumber_six_of_rows_noFive`](../../lean/ClassicalSchur/SevenIsolatedColumns.lean)
supplies the `sevenPair` exclusion from S(5) ≤ 160 alone.
The [independent audit](../../docs/skeptic-SevenIsolatedColumns-2026-12-18.md)
checks the two supports and the passage to S(6).

**PROVEN in Lean, conditional on S(5) ≤ 160 and five row exclusions.**
[`schurNumber_six_of_five_rows`](../../lean/ClassicalSchur/SevenLastExclusion.lean)
also supplies `sevenLast`. Its two singleton rows `signature905` and
`otherSignatures` need only exclude representatives with w(364) = w(546).
The other inputs are `initial13`, `exactlyFive` and `sixTo272`.
This implication has no Ramsey premise. It is one of ten
[Comparator targets](../../lean/comparator/six/closure.json).

**PROVEN (Lean), conditional on S(5) ≤ 160, R₄(3) ≤ 62 and the six
specialized row exclusions.** Once those exclusions are supplied,
[`schurNumber_six_of_rows`](../../lean/ClassicalSchur/SixClosure.lean)
uses 62 only to handle the `sevenPair` group via
[`no_sevenPair_of_bounds`](../../lean/ClassicalSchur/SixClosure.lean).
Its only bound inputs are `NoFive` and `TriangleRamsey 4 62`.
The blueprint derives R₅(3) ≤ 307 for the open rows and still invokes
60 in the two open rows `signature905` and `otherSignatures`. [Comparator](../../lean/comparator/six/README.md)
also checks `schurNumber_six_of_bounds` with S(5) ≤ 160 directly.

## What would settle the question

| Obligation | Status | Evidence or missing step |
|---|---|---|
| Exhibit a proper six-colouring through 545 | **PROVEN** | Kernel-checked lower bound and axiom audit |
| Reduce the upper bound to length 546 | **PROVEN** | [Restriction and extension](../universal-obstruction/README.md). A colour missing a complementary pair on a proper 545-prefix can be appended. Count (273,273). |
| Exclude every proper word through 546 | **CONJECTURED** | Close every branch below with audited inputs, or give an independent universal obstruction. |
| Refute the proposed value | Open | A single verified proper word of length ≥546 suffices. Search continues for the longest possible word. No such witness is recorded here. |

## Exhaustive split by the number of mismatched pairs

For a putative word through 546 write L=w(546). A split is an index
x in 1…272 with w(x) ≠ w(546−x). The central split 182 is compulsory
by doubling. The cases below concern such a word, even if its
545-prefix resembles none of the known families.

**PROVEN.** [`ObstructionClosure546.unique_row`](../../lean/ClassicalSchur/ObstructionClosure546.lean)
puts every six-colouring of [1,546] in **exactly one** of the nine
rows below. This requires neither properness nor any Schur or Ramsey
bound. The support is the increasing list of actual split labels.
It has length at most 272. At length four, membership in the list
of 18 separates the outside row from five disjoint groups of sizes
13, 2, 1, 1 and 1. The other lengths have separate ranges.

`unique_word_row` gives the same partition for finite words of length 546.
For any length n ≥ 546, `unique_first546_row` classifies the first 546
sites. Their split pairs still sum to 546. Theorems `proper_first546` and
`proper_extendWord` transfer properness from the longer word to this
prefix and then to the natural-number formulation, including doubled
summands. These results use only the standard Lean axioms.

The theorem covers the row headings. For example, **all** five-split
words enter the five-split row before any computational filter.
`no_proper_of_row_exclusions` rules out a proper colouring through 546
once each row is excluded. Under the same nine exclusions,
`no_proper_long_word_of_row_exclusions` rules out every proper finite word
of length n ≥ 546. The subdivisions by grid assignment and signature and the
five-split computational filters require separate coverage proofs.

**PROVEN.** The two-exception graph theorem and its word-level bridge
exclude 0–2 splits without a Schur or Ramsey premise:
[`three_le_mixedLabels`](../../lean/ClassicalSchur/TwoExceptionBridge.lean).
The case of exactly three splits still needs the graph exclusions described
in the [Lean status](../five-split-strengthening/lean-status.md) to remove the
five-colour premise.

**PROVEN, conditional on S(5) ≤ 160.** The producer
[`no_atMostThree`](../../lean/ClassicalSchur/ObstructionClosureProducers546.lean)
excludes the row with at most three splits for every proper six-colouring
through 546. Under the same hypothesis, `no_outside18_of_noFive` excludes
the four-split row outside the listed 18 supports. The [degree argument](../../lean/ClassicalSchur/Reflection546NoFive.lean)
eliminates three of the 21 candidate supports without a Ramsey bound.
The [six witnesses](../../lean/ClassicalSchur/Reflection546NoFive.lean#L223-L232)
list the selected sites, multiplier and marked residues for each orientation.
By `remaining_rows_of_noFive`, a proper colouring must occupy one of the
five listed four-split groups or have at least five splits. With exactly
four splits, [`four_pair_low_endpoint18_of_noFive`](../../lean/ClassicalSchur/Reflection546Force.lean)
also forces the three low endpoints other than 182 to have colour L.

**PROVEN in Lean, conditional on S(5) ≤ 160.** All five listed four-split
groups are now excluded under `NoFive` alone:
[`no_sevenPair_of_noFive`](../../lean/ClassicalSchur/SevenIsolatedColumns.lean),
[`no_sevenLast_of_noFive`](../../lean/ClassicalSchur/SevenLastExclusion.lean),
[`no_initial13_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean),
[`no_signature905_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) and
[`no_otherSignatures_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean).
The earlier [proof with R₄(3) ≤ 62](../../lean/ClassicalSchur/SevenFullExclusions.lean)
and [centre recolouring](../../lean/ClassicalSchur/CentreNormalization546.lean)
remain available. Together these give
[`five_le_mixedLabels_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean):
every proper six-colouring through 546 has at least five split pairs.

| Branch | Status and dependencies | What remains |
|---|---|---|
| 0–3 splits | **PROVEN.** Lean excludes 0–2 splits without external bounds. **PROVEN, conditional on S(5) ≤ 160.** Lean also excludes three splits. **EMPIRICALLY VERIFIED, conditional on the graph checks, without S(5).** The [independent calculation](../five-split-strengthening/README.md) excludes at most three splits. | Certify the remaining graph exclusions for the unconditional four-split bound. |
| Exactly 4, outside the 18 supports | **PROVEN in Lean, conditional on S(5) ≤ 160.** The Lean producer rules out this row. | Discharge S(5) ≤ 160. |
| Exactly 4, thirteen of the 18 supports | **PROVEN in Lean, conditional on S(5) ≤ 160.** [`Initial13Exclusion.no_initial13_of_noFive`](../../lean/ClassicalSchur/Initial13Exclusion.lean) and [`BlueprintS6.no_initial13_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) exclude all 13 supports without a Ramsey bound. | Discharge S(5) ≤ 160. |
| Exactly 4, (14,182,196,231) or (56,105,182,238) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [Both exclusions](../../lean/ClassicalSchur/SevenIsolatedColumns.lean) hold for every subset of the displayed supports. The [331-site graph bound](../../lean/ClassicalSchur/IsolatedTriples.lean#L439) permits at most 15 period residues, hence [315 marked sites in every translate](../../docs/skeptic-Releases-and-periodic-marks-2026-12-19.md#periodic-marks). Each support needs 16 residues and 336 sites. | Discharge S(5) ≤ 160. |
| Exactly 4, (56,182,231,238) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [Pullbacks 23 and 29](../../lean/ClassicalSchur/SevenLastEndpoints.lean) force the high colours to agree. The [counting proof](../../lean/ClassicalSchur/SevenLastCapacity.lean) then [excludes every subset](../../lean/ClassicalSchur/SevenLastExclusion.lean) of this support. | Discharge S(5) ≤ 160. |
| Exactly 4, (65,182,234,247) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [`Signature905Exclusion.no_signature905_of_noFive`](../../lean/ClassicalSchur/Signature905Exclusion.lean) and [`BlueprintS6.no_signature905_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) exclude this support without a Ramsey bound. | Discharge S(5) ≤ 160. |
| Exactly 4, (26,182,195,208) | **PROVEN in Lean, conditional on S(5) ≤ 160.** [`OtherSignaturesExclusion.no_otherSignatures_of_noFive`](../../lean/ClassicalSchur/OtherSignaturesExclusion.lean) and [`BlueprintS6.no_otherSignatures_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean) exclude this support without a Ramsey bound. | Discharge S(5) ≤ 160. |
| Exactly 5 | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and the internal finite reductions.** A later bounded-grid check retains **1,019 representative terminal vectors on 866 supports**, without external R₄. All 1,019 [map to excluded graph cases](../five-split-bridge/README.md); the separate all-placement route above uses the weaker S(5) ≤ 161 input. | Open in the internal Lean development; certify the graph exclusions and their coverage. |
| 6–272 splits | Open | The [projection bounds](../universal-obstruction/projection-182.md) constrain both choices of the special colours. Neither branch has a complete exclusion. |

## Restrictions across rows

**PROVEN, conditional on S(5) ≤ 160.** In each of the five listed
four-split groups, the smaller endpoints of the three split pairs with
labels other than 182 have colour L. The same restriction applies to any
proper word with exactly four splits. See [`listed_row_low_endpoint18` and `four_pair_low_endpoint18_of_noFive`](../../lean/ClassicalSchur/Reflection546Force.lean)
and the [independent review](../../docs/skeptic-universal-obstruction-2026-12-17.md).

**PROVEN (Lean), conditional on S(5) ≤ 160.** [PR #2](https://github.com/mysticflounder/schur-numbers-research/pull/2)
derives the 18-support reduction and low-endpoint restriction without
R₅(3) ≤ 307. See the [review of PR #2](../../docs/skeptic-pr-2-four-splits-2026-12-18.md).

**PROVEN.** Every site of colour L below 546 in a proper word belongs to a
split pair. [`endpoint_colour_is_mixed`](../../lean/ClassicalSchur/Reflection546Force.lean#L15)

**PROVEN (Lean), conditional on w(182) ≠ L and w(364) ≠ L.**
At least [16 of the labels 1,…,90 are deficient](../../lean/ClassicalSchur/DestinationProjection182.lean).
The rainbow column count plus the split count is [at least 17](../../lean/ClassicalSchur/RainbowColumns182.lean#L75) and
[at least 18 if label 91 splits](../../lean/ClassicalSchur/RainbowColumns182.lean#L92).

**PROVEN (Lean), conditional on the listed support and the low-endpoint
condition.** For a proper word with support (26,156,182,208),
(52,130,182,234) or (78,104,182,260), suppose each split label other than
182 has colour L at its smaller endpoint.
[`one_column_restriction`](../../lean/ClassicalSchur/RainbowColumns182.lean#L140)
gives w(182) ≠ L, w(364) ≠ L and at least 15 rainbow columns.

**EMPIRICALLY VERIFIED, conditional on the same branch and the internal
intersection certificates.** The [projection calculation](../universal-obstruction/projection-182.md)
raises the minimum to 18 noncentral deficiencies. With the additional
four- and five-point and placement checks, it raises the minimum to 19
through 16 splits. The full calculation still needs independent review.

**EMPIRICALLY VERIFIED, conditional on the internal diagonal rule and
finite census.** Exactly five even deficient sign pairs force at least
14 odd deficiencies, counting 91 once. Thus there are at least 19 total
deficiencies and at least 18 noncentral ones. The internal check excludes
all 12,498 recorded assignments at odd budget 13.

**EMPIRICALLY VERIFIED, conditional on S(4) ≤ 44, the four-majority
projection, the diagonal rule and finite checks.** When one of 182 and
364 has colour L, at least nine noncentral deficiencies are necessary.
The uniform intersection test excludes seven and the fourth-class
anchor count excludes eight, with no split budget.

**EMPIRICALLY VERIFIED, conditional on the projection, two-good,
diagonal and five-residue rules and finite checks.** The census assumes
w(546) ∈ {w(182), w(364)} and takes signed good classes on the labels
1,…,90, excluding 0 and 91. At nine noncentral deficiencies including
at most three odd labels,
the [four-label census](../universal-obstruction/nine-deficiencies/README.md)
excludes all 48 eleven-site shapes. A translated pair with exactly four
available labels therefore has at most ten sites in its intersection.

**EMPIRICALLY VERIFIED, conditional on the same rules and the five-label
census.** At nine noncentral deficiencies with at most three odd and
exactly five available labels, the
[five-label ledger](../universal-obstruction/nine-deficiencies/README.md#five-available-labels)
accounts for **1,236 of 1,317** eleven-site shapes. The diagonal and
coset tests cover 57, the projected pilot 39, the projected first
pass 1,094, exact-deficiency retries three and ordinary lifts 55.
Twelve pilot keys also have lift exclusions. All 66 order-26 shapes
are covered. The [81 open keys](../universal-obstruction/nine-deficiencies/five-open-81.keys)
comprise five pilot cases and 76 first-pass cases. The seven-label
test removes 50 assignments on 40 of these keys. All 81 retain
assignments. [Replay instructions](../universal-obstruction/nine-deficiencies/README.md#ledger-replay)

**PROVEN (Lean), conditional on a proper word through 546 in the
four-majority branch and nonspecial colours A,B.** The
[marker theorem](../../lean/ClassicalSchur/ProjectionMarkers182.lean)
chooses one marker per sign pair, witnessed by a lift of either
sign. On a deficient representative in 1,…,90, the marker lies
outside A,B precisely when
that label is available. The remaining [projection constraints](../universal-obstruction/nine-deficiencies/projection-formulas.md)
also require the compatible census word and the projection rules.

**PROVEN (Lean), conditional on the seven palettes, special sites and
two majorities.** The [seven-label theorem](../../lean/ClassicalSchur/SevenRestrictedMultiples.lean)
excludes a proper partial colouring for any step. Only multiples 2
and 9 require a majority. The [census comparison](../universal-obstruction/nine-deficiencies/seven-labels.md)
counts individual assignment exclusions separately.

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
two-good, five-residue, diagonal and eleven-site rules and the finite
checks.** With at most six available noncentral labels, at most three
odd, each site in an eleven-site translated intersection has at most
seven good neighbours. The [block and lift checks](../universal-obstruction/nine-deficiencies/six-cross.md)
count step 91 as exceptional. Configurations satisfying this degree
bound remain open. The [six-label pilot](../universal-obstruction/nine-deficiencies/README.md#six-available-labels)
left all seven displacement cases unresolved.

**PROVEN (Lean), conditional on w(182) = L or w(364) = L.**
Any eleven distinct sites in translates of two distinct majority classes
have [at least 22 exceptional edges](../../lean/ClassicalSchur/ElevenProjection182.lean)
when they lie in the intersection. The proof derives the local graph
rules from properness. Step 91 always counts. Every other exceptional
edge has an available deficient label. The [abstract graph rules](../../lean/ClassicalSchur/ElevenExceptionalEdges.lean)
permit equality.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and
the joint and blocker checks.** For four splits the edge test
excludes (26,156,182,208), (52,130,182,234) and (78,104,182,260)
among the initial thirteen without using R₄.

**PROVEN (Lean), conditional on S(5) ≤ 160.** If the terminal colour
occurs exactly twice, its earlier site x is a multiple of six at most 161.
See [`terminal_step_dvd_and_bound`](../../lean/ClassicalSchur/SparseTerminalRuns.lean).

**PROVEN (Lean), conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** In this
two-site case at least **17 pairs split**. The [direct theorem](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
takes 6 ∣ x as a premise. Its corollary uses S(5) ≤ 160 only to obtain
that divisibility. The [signed-neighbour argument](../universal-obstruction/terminal-seventeen.md)
rules out equality in the [sixteen-split bound](../universal-obstruction/terminal-sixteen.md)
and includes every possible x that divides 546. It needs no smaller
Schur bounds.

**PROVEN (Lean), conditional on the same two bounds.** With at most 16
splits, [two different split labels](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
must have an endpoint of colour L below 546. At least one such endpoint
lies in [1,161]. Cases with three or more occurrences of L, including
546, remain open in general.

**PROVEN (Lean), conditional on R₄(3) ≤ 60.** In the two-site case
with x ∤ 546, the [prefix palette bound](../../lean/ClassicalSchur/SparseTerminalRuns.lean)
gives at least 12 splits plus the number of distinct colours before x.

## Five-split coverage

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307
and the internal finite reductions.** After later terminal, propagation,
paired-repair and bounded-grid tests, the wider run retains 2,727
endpoint partitions on 1,019 representative terminal vectors across 866
supports. Existence of a five-split word forces existence of a suitable
six-terminal representative; this does not assert that every such word
has exactly six terminal sites. The full stronger panel and certification
remain open. The tables below record earlier stages of the search.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, the finite checks
and the additional inputs shown.** After the first row the count
concerns representatives. For any realizable support choose a word
with the most sites of colour w(546) on that support. This can
change the terminal vector while preserving the split labels.

| Necessary test | Additional inputs, cumulative | Supports | Support–terminal vectors |
|---|---|---:|---:|
| Joint pullbacks | None | 7,865 | 42,774 |
| Maximal terminal class | None | 7,865 | 18,214 |
| Block collapse outside 18 | R₅(3) ≤ 307 | 7,862 | 17,751 |
| Five-colour marks | Same | 6,905 | 14,868 |
| Matched neighbourhoods | R₄(3) ≤ 62 | 6,870 | 14,802 |
| Matched neighbourhoods | R₄(3) ≤ 60 | 6,797 | 14,259 |
| Block all collapses and test marks | All four-split exclusions | 6,765 | 13,294 |

The joint triangle test
continues the two runs below separately, under their respective inputs.

| Triangle refinement | Input supports | Supports | Support–terminal vectors |
|---|---:|---:|---:|
| Five-colour marks only | 6,905 | 6,810 | 14,771 |
| Full four-split exclusions and R₄(3) ≤ 60 | 6,765 | 6,711 | 13,233 |
| Coset traversals without R₄ | 6,810 | 6,788 | 14,734 |
| Coset traversals with full exclusions | 6,711 | 6,670 | 13,078 |

**EMPIRICALLY VERIFIED, conditional on the respective inputs above.**
The all-word check
retains 34,962 vectors without R₄ and 29,355 with the full exclusions
before choosing representatives. With exactly three terminal sites
only five vectors remain without R₄, all on multiples of 13. Four
remain with the stronger inputs.

**EMPIRICALLY VERIFIED, conditional on the corresponding preceding
inputs.** The edge test
continues the all-word runs. With three terminal sites, the stronger
run leaves only splits 78,104,143,182,195 with terminal sites 78,195,546.

| Edge choices | Supports | Representatives | All vectors | Three terminal sites |
|---|---:|---:|---:|---:|
| Without R₄ | 6,779 | 14,711 | 34,852 | 2 |
| Full exclusions | 6,661 | 13,061 | 29,278 | 1 |

The five-split check compares the matrix with replay data to verify the
counts, nesting of keys and unchanged orientation masks.

A [separate check](../five-splits-546/README.md) examines the last
three-site vector above and links to a proposed exclusion of the full
five-split row. It begins with 7,871 supports and 43,255 terminal
vectors under its own tests; these counts are not the later representative
baseline above. Independent replays have checked its coverage and graph
exclusions, subject to the shared reductions and mark data noted above.

## Earlier four-split assignments with the Ramsey input

**EMPIRICALLY VERIFIED, conditional on the grid signatures and overlap
reduction.** A second enumeration
agreed on the full profile sets for all 20 inputs. Certification remains open.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307,
R₄(3) ≤ 60 and the finite reductions above.** The last two supports
lie on the multiples of 13. A signature describes which triples in
a row of 42 sites are forbidden monochromatic triangles under the
internal difference labelling. Counts refer to assignments on the
internal grid. A fit only satisfies the relaxed row constraints.
A work limit leaves the answer unknown. Both stay in the open count.

| Signature | Before this replay | Excluded in replay | Relaxed fit | Work limit | Open |
|---|---:|---:|---:|---:|---:|
| 905 | 13 | 13 | 0 | 0 | 0 |
| 3109 | 14 | 14 | 0 | 0 | 0 |
| 3237 | 58 | 58 | 0 | 0 | 0 |
| **Total** | **85** | **85** | **0** | **0** | **0** |

The price-12 replay
starts from the placement pass.
It reduced 1,093 assignments to 85 inputs,
including 17 relaxed fits and 68 work-limit cases.
The first swap replay
excluded 78 and reached the visit limit on seven. The table reports the full
retry on all 85.
The other row order
also excluded all 85. The two runs share the solver and the tables.
Neither independently certifies the completeness of the other.

## Other routes to a universal obstruction

These conditions overlap the main branches. Their counts cannot be
added to the exclusions in the split table. See also the related
[edit bound for length 545](../edit-bound-545/README.md).

| Route | Established part | Missing step |
|---|---|---|
| Fixed-site changes | **PROVEN in Lean.** Any completion of a tracked pattern differs from every proper target through 546 on [at least 60 fixed sites](../edit-bound-545/README.md), even after relabelling. All 138 pattern and terminal-colour cases are covered. | This does not classify proper 545-words or exclude targets making 60 or more changes. |
| Unit images of the 23 locked patterns | **PROVEN (Lean).** [Every proper image](../edit-bound-545/unit-images.md) is a tracked completion up to renaming, even when the source is improper. The 60-edit lower bound applies on the destination’s fixed sites. All five nine-pair tests survive without properness. | This closes no additional split row. A proper word outside these families would stay outside under every unit giving a proper image. |
| Feasible unit multipliers | **PROVEN (Lean).** Among 3,312 pattern and unit pairs, [296 admit a proper image](../edit-bound-545/unit-images.md#counting-which-pattern-and-unit-pairs-are-possible). For 284 a single completion is proper before and after multiplication. All 12 extra pairs come from pattern 4. | Each pair can use a different word. These counts leave words outside the tracked families open. |
| Proper images of a fixed tracked word | **PROVEN (Lean).** [All counts from 1 to 10 and also 12](../edit-bound-545/unit-images.md#which-counts-actually-occur) occur for proper sources. Distinct good residues give distinct partitions up to renaming. Allowing an improper source adds 0. Even one tracked image rules out 11. | Existence of a proper word outside all 23 families remains open. |
| Changes in three source colours | **PROVEN in Lean.** For any completion of one of the 23 patterns and every relabelling, [the colour at 546 loses at least 27 fixed sites, a second colour at least 12 and a third at least 5](../edit-bound-545/source-profile.md). These losses count toward the 60 fixed-site edits. | Extend the restriction to proper 545-prefixes outside the tracked patterns. |
| Frozen source colours | **PROVEN in Lean.** If every fixed site whose source colour lies outside R keeps its colour, [the colour at 546 and both colours of every fixed-site edit belong to R](../edit-bound-545/source-profile.md#freezing-some-colours). Thus at least three colours must be released. | This permits new occurrences of frozen colours at free sites and leaves four-colour releases open. |
| Releasing all old sites of selected colours | **PROVEN in Lean.** For a proper tracked source, freeze all old sites outside a nonempty palette R. One endpoint in R suffices. [Test every inclusion-maximal transfer](../edit-bound-545/release.md) into frozen colours and colour the remaining sites within R. Transfers avoid fixed pins. | The residual colouring problems remain open. A largest transfer can miss a repair. |
| A unique crossing into a frozen colour | **PROVEN in Lean.** For a proper tracked source, a [unique crossing to a given frozen colour](../edit-bound-545/release.md#forcing-one-crossing) may be required with any chosen released endpoint. For 0134 this reduces the test to site 395 in colour 5 when that is the unique crossing to 5. | Check uniqueness for the source and decide that branch. |
| Identifying a pattern from release counts | **PROVEN in Lean, conditional on membership in the tracked family.** For a proper source the [five mask counts and the change to 5 at site 395](../edit-bound-545/release.md#what-five-mask-counts-determine) force pattern 4. The crossing at 395 for mask 0134 and seven possible transfers to 1 for mask 2345 also determine the relabelling. | These observations alone do not certify membership or identify a particular word. |
| Mask 2345 across aligned pattern-4 completions | **PROVEN in Lean.** Every proper completion with 0, 1 mapped to pattern colours 2, 0 has at most three maximal transfer sets. One source attains three. A repair exists for some such source precisely when [one of D₀, D₃, D₅](../edit-bound-545/release.md#three-tests-for-the-whole-aligned-family) has a residual four-colouring. | The tests have 361, 359 and 360 sites. All are open. Other patterns and untracked words require separate arguments. |
| Mask 2345 at the count threshold | **PROVEN in Lean, conditional on that alignment.** With 375 released sites and at most 15 distinct candidate sites, [all 15 move together](../edit-bound-545/release.md#when-every-candidate-can-move-together). One 361-site problem suffices per word. | **EMPIRICALLY VERIFIED.** [All three choices D₀, D₁, D₂](../edit-bound-545/release_2345.py) occur even with the same mask counts and the same directed crossings for 2345. |
| Four-colour releases of one synthetic word | **EMPIRICALLY VERIFIED.** A [replay on a Lean-checked example](../edit-bound-545/release.md#a-reproducible-example) finds 28 maximal site sets over 15 masks. Keeping only largest sets loses ten. | This enumeration supplies no exclusion through 546. |
| Changes in four source colours | **EMPIRICALLY VERIFIED.** Under any colour permutation, at least four source colours must each lose at least four fixed sites. The [loss-set check](../edit-bound-545/source-losses.md) covers all 460 choices with checked LRAT proofs. | Certify the finite premise in Lean. The patterns need not cover every 545-prefix. |
| Limit of the loss-set test | **PROVEN.** [Lean](../../lean/ClassicalSchur/SourceLossCeiling545.lean) rules out a uniform threshold above four for this test using pattern 3. | A higher edit bound needs another argument. The partial colouring supplies no extension to 546. |
| Six direct pairs | **EMPIRICALLY VERIFIED.** [Family checks](../edit-bound-545/README.md) and separate sample checks | Prove every colour has a pair summing to 546 on every proper 545-word. Restriction to [216,330] is optional. |
| Five colours with one common gap | **PROVEN.** FiveWitness proves nonextension from the witnesses. | Prove the witnesses exist universally. Task 3 allows separate blockers. |
| Prefix forcing | **PROVEN in Lean.** For all 23 patterns under every colour permutation, [at least 1, 2, 3, 4 and 5 fixed sites change](../edit-bound-545/prefix.md) by positions 100, 178, 210, 255 and 272 respectively. Each bound uses just the pins through that position. | The counts overlap with the 60. Prefixes outside these patterns remain open. |
| Task 5, the split at 286 | **PROVEN in Lean.** The [six branches](../../lean/ClassicalSchur/Product2517Certificate.lean) exclude extension given product 2517’s 140 pins through 158. | [Pattern 23 leaves sites 81 and 138 free](../edit-bound-545/prefix.md#what-the-older-158-site-example-checks). The all-pattern proof above uses its actual pins. |
| Projection modulo 182 | **PROVEN, conditional on w(182) ≠ L and w(364) ≠ L.** [`Translated182.sixteen_le_deficient`](../../lean/ClassicalSchur/DestinationProjection182.lean#L29) gives at least sixteen deficient labels among 1…90 in a proper word through 546. Lean derives the four-colour bound of 66 used in the proof. See the [independent review](../../docs/skeptic-universal-obstruction-2026-12-17.md). | Derive a contradiction from the deficiency restrictions. |

## Proof dependencies and checks

The [centre and sevenLast audit](../../docs/skeptic-Centre-and-sevenLast-2026-12-19.md)
checks the terminal recolouring, the three multiples-of-seven supports
and the two stages of the four-split replay.

The [early changes audit](../../docs/skeptic-Early-pins-2026-12-19.md)
checks the 23 prefix trees, 493 supports and the scope of the split at 286.

The [19 December audit](../../docs/skeptic-Releases-and-periodic-marks-2026-12-19.md)
checks the two release reductions, transfer counts and periodic bound.
The [live blueprint](../../docs/live-blueprint.md) tracks the seven open inputs
after the `sevenLast` exclusion.

The [18 December survey](../../docs/proof-strengthening-survey-2026-12-18.md)
describes an earlier checkout. For the current status of its D3 and D4
see the [whole-library audit](../../lean/comparator/six/Audit.lean)
and the two conditional closure theorems above. The general
[fixed-pair lemma](../../lean/ClassicalSchur/ColouringRules.lean#L357)
and [seventeen-split proof](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
are also in the public library.

* S(5) ≤ 160 remains an explicit premise. The Lean inventory distinguishes
  builds under the pinned project toolchain from standalone checks.
* **PROVEN.** [Golomb and Baumert, §6](https://doi.org/10.1145/321296.321300)
  established S(4) = 44. A separate Lean formalization has been independently
  audited outside this repository. The calculation above keeps S(4) ≤ 44
  explicit.
* The [Tatarević preprint](https://arxiv.org/abs/2610.36648v2)
  and [accompanying repository](https://github.com/milostatarevic/r3333-upper-bound)
  report R₄(3) ≤ 60. The computation has not been independently
  audited here. The separate Ramsey matrix
  tracks work to discharge this dependence. The older matched-neighbourhood
  route retains three supports with just 62; the later internal
  listed-support and common-colour checks give the five-split minimum
  above without an external Ramsey input, conditional on S(5) ≤ 160 and
  their finite checks.

The coverage check concerns the branch definitions and support lists.
The four-split table check compares the matrix with the merged replay
results and retained assignments. It checks the arithmetic, unique keys,
verdict counts and the digest of the retained file. It does not certify
the underlying exclusions.

## Key to the numbered proof tasks

| Task | Subject |
|---|---|
| 1–2 | Projection modulo 182 and the earlier seven-deficiency count |
| 3 | Independent blockers for individual colours |
| 5 | Checking propagation certificates |
| 15 | Column count for multiples of 7 and the [Lean exclusions of the two corresponding supports](../../lean/ClassicalSchur/SevenFullExclusions.lean) under `NoFive` and `TriangleRamsey 4 62` |
| 16 | Certificates for the remaining finite exclusions |
| 17 | Charging after translation and classifying equality |
| 18 | Larger rows in the 42-cycle |
| 19 | Independent swaps |
| 20 | Five-split supports |
| 21 | Maximal terminal colour classes and triangle marks |
| 22 | Rigidity of the folded projection |
| 24 | Edge choices in the 42-cycle |
| 33 | [Lean restriction on the low endpoints](../../lean/ClassicalSchur/Reflection546Force.lean) in each listed four-split group under `NoFive` |
| 62 | [Lean bound of sixteen noncentral deficient labels](../../lean/ClassicalSchur/DestinationProjection182.lean#L29) when both 182 and 364 avoid L |

