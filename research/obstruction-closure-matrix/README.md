# S(6) obstruction closure matrix

Last reconciled 18 December 2026 Pacific. [Proof overview](../universal-obstruction/README.md)

This snapshot records the project’s proof status and computational counts.
The numbered tasks and theorem names identify work in the full proof
development. Only some of those proofs and computations are included
in this repository.

**CONJECTURED.** S(6) = 545 for ordinary Schur colourings, including
doubled summands. The lower bound is checked. The upper bound is open.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307
and the finite reductions below.** A proper word through 546 would
have **at least five splits**. An internal listed-support check leaves
six supports, and a common-colour separation check excludes those six
without an external four-colour Ramsey bound. The earlier replays of
the last 85 four-split assignments retain their R₄(3) ≤ 60 premise.
The computational exclusions still need certification.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 161 and the shared
mathematical deductions and graph checks.** The [five-split calculation](../five-splits-546/README.md),
with the [162-site extension](../five-split-strengthening/threshold.md),
gives a minimum of six splits without external R₄ or R₅ bounds. Independent
coverage and alternate graph replays have passed; a complete independent
audit of the shared deductions and mark data remains open. The case of
six or more splits remains open.

The internal proof development has advanced beyond the files currently
published here. Results below identified as internal have supporting Lean
files or computational records that are not yet in this repository.
Its current S(6) blueprint has eight open obligations: the five-colour
input, R₄(3) ≤ 60, and six remaining split-row exclusions. The
computational six-split result has not yet discharged those Lean goals.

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

`unique_word_row` gives the same partition for finite words. The theorem
`proper_extendWord` connects finite-word properness with the natural-number
definition, including sums with equal summands. These results use only the
standard Lean axioms.

The theorem covers the row headings. For example, **all** five-split
words enter the five-split row before any computational filter.
`no_proper_of_row_exclusions` derives the upper bound once each row
has been excluded for proper words. Those exclusions remain separate
obligations. The subdivisions by grid assignment and signature and the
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

An internal Lean proof also excludes the pair of four-split supports
listed below. The remaining rows still require exclusion.

| Branch | Status and dependencies | What remains |
|---|---|---|
| 0–3 splits | **PROVEN.** Lean excludes 0–2 splits without external bounds. **PROVEN, conditional on S(5) ≤ 160.** Lean also excludes three splits. **EMPIRICALLY VERIFIED, conditional on the graph checks, without S(5).** The [independent calculation](../five-split-strengthening/README.md) excludes at most three splits. | Certify the remaining graph exclusions for the unconditional four-split bound. |
| Exactly 4, outside the 18 supports | **PROVEN, conditional on S(5) ≤ 160.** The Lean producer rules out this row. | Eliminate the five listed groups. |
| Exactly 4, thirteen of the 18 supports | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and R₄(3) ≤ 62.** Initial reduction to five | Certify the finite eliminations and representative coverage. |
| Exactly 4, (14,182,196,231) or (56,105,182,238) | **PROVEN, conditional on S(5) ≤ 160 and R₄(3) ≤ 62.** An audited internal Lean proof excludes both supports; it does not need R₅ or the low-endpoint premise. | Publish the supporting Lean files and audit. |
| Exactly 4, (56,182,231,238) | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the listed-support finite checks.** A newer internal replay excludes this support without an external Ramsey bound. The older translation and equality test uses R₄(3) ≤ 60. | Certify the newer replay; Lean task 17 concerns the older route. |
| Exactly 4, (65,182,234,247) | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and R₄(3) ≤ 60.** Swapping marks excludes the last 13 assignments of signature 905. | Certify the larger-row profiles and recursion. |
| Exactly 4, (26,182,195,208) | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and R₄(3) ≤ 60.** Price 12 eliminates 2149. Final replay excludes all 72 left under 3109 and 3237. | Lean tasks 16, 18 and 19. |
| Exactly 5 | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and the internal finite reductions.** A later bounded-grid check retains **1,019 representative terminal vectors on 866 supports**, without external R₄. All 1,019 [map to excluded graph cases](../five-split-bridge/README.md); the separate all-placement route above uses the weaker S(5) ≤ 161 input. | Open in the internal Lean development; certify the graph exclusions and their coverage. |
| 6–272 splits | Open | Apply the [unrestricted conditions](../universal-obstruction/README.md) or prove a new global bound. Conditional deficiency bounds below do not close this row. |

## Restrictions across rows

**PROVEN, conditional on S(5) ≤ 160.** In each of the five listed
four-split groups, the three low endpoints other than 182 have colour L.
See [`four_pair_low_endpoint18_of_noFive`](../../lean/ClassicalSchur/Reflection546Force.lean).

**PROVEN, conditional on the internal intersection and integer
certificates.** If both 182 and 364 avoid L, at least 18 noncentral
deficient sign pairs are necessary. With the additional four- and
five-point and placement certificates, at least 19 are necessary through
16 splits. These are internal proof records, not a published end-to-end
Lean exclusion, and they do not close a row of the matrix.

**EMPIRICALLY VERIFIED, conditional on the internal diagonal rule and
finite census.** Exactly five even deficient sign pairs force at least
14 odd deficiencies, counting 91 once. Thus there are at least 19 total
deficiencies and at least 18 noncentral ones. The internal check excludes
all 12,498 recorded assignments at odd budget 13.

**EMPIRICALLY VERIFIED, conditional on S(4) ≤ 44, the internal
diagonal rule, profile bounds and mask coverage.** When one of 182 and
364 has colour L, at least eight noncentral deficiencies are necessary.
The seven-deficiency search covered 11,444,878 masks in 512 shards and
checked UNSAT proofs for the four normalized cases. At eight deficiencies
a conditional cap of eleven on the relevant intersections excludes the
104 combinations retained under that cap; proving the cap or excluding larger
intersections remains open. These records are not yet published here.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and
the joint and blocker checks.** For four splits the edge test
excludes (26,156,182,208), (52,130,182,234) and (78,104,182,260)
among the initial thirteen without using R₄.

**PROVEN, conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** If the
terminal colour occurs exactly twice then there are at least
16 splits, by the stronger internal argument; internal Lean supplies
the earlier bound of 14.
Its earlier site x must be a multiple of six at most 161.
This restriction does not require the four-split computations.
Under the same premises and the Schur bounds through four colours,
the prefix argument
raises the minimum to 17 by the internal argument. The earlier prefix
argument gives the bounds 15, 16 or 17 at x ≥ 6, 15 or 46
respectively when x does not divide 546. The stronger internal proof
records are not yet published here.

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

## Final four-split assignments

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
| Six direct pairs | **EMPIRICALLY VERIFIED.** [Family checks](../edit-bound-545/README.md) and separate sample checks | Prove every colour has a pair summing to 546 on every proper 545-word. Restriction to [216,330] is optional. |
| Five colours with one common gap | **PROVEN.** FiveWitness proves nonextension from the witnesses. | Prove the witnesses exist universally. Task 3 allows separate blockers. |
| Prefix forcing | **EMPIRICALLY VERIFIED.** Pinning through 158 and branching at 286 works on the recorded families. | Task 5 checks deductions. A proof must cover uncatalogued prefixes too. |
| Projection modulo 182 | **PROVEN.** Internal Lean task 62 gives at least sixteen deficient labels among 1…90 when neither 182 nor 364 has colour L, without an external R₄ input. The public overview states the earlier bound of seven among 1…91. | Publish the stronger Lean proof; the count and other deficiency restrictions do not yet imply a contradiction. |

## Proof dependencies and checks

* S(5) ≤ 160 remains an explicit premise. The Lean inventory distinguishes
  builds under the pinned project toolchain from standalone checks.
* **PROVEN.** S(4) = 44 has a kernel-checked Lean proof in the internal
  development. Its supporting files are not yet published here; the
  conditional statement above retains the explicit bound for clarity.
* The [Tatarevic preprint](https://arxiv.org/abs/2610.36648v2)
  supplies R₄(3) ≤ 60. Its computation has not been independently
  audited here. The separate Ramsey matrix
  tracks work to discharge this dependence. The older matched-neighbourhood
  route retains three supports with just 62; the later internal
  listed-support and common-colour checks give the five-split minimum
  above without an external R₄ input, conditional on their finite checks.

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
| 15 | Column count for multiples of 7; the two corresponding supports are excluded in internal Lean, publication pending |
| 16 | Certificates for the remaining finite exclusions |
| 17 | Charging after translation and classifying equality |
| 18 | Larger rows in the 42-cycle |
| 19 | Independent swaps |
| 20 | Five-split supports |
| 21 | Maximal terminal colour classes and triangle marks |
| 22 | Rigidity of the folded projection |
| 24 | Edge choices in the 42-cycle |
| 62 | Stronger sixteen-deficiency count in internal Lean; publication pending |

