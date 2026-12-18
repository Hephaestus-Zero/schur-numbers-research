# S(6) obstruction closure matrix

Last reconciled 17 December 2026 Pacific. [Proof overview](../universal-obstruction/README.md)

This snapshot records the project’s proof status and computational counts.
The numbered tasks and theorem names identify work in the full proof
development. Only some of those proofs and computations are included
in this repository.

**CONJECTURED.** S(6) = 545 for ordinary Schur colourings, including
doubled summands. The lower bound is checked. The upper bound is open.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307,
R₄(3) ≤ 60 and the finite reductions below.** A proper word through
546 would have **at least five splits**. The last 85 four-split
assignments failed both final replays. The computational exclusions
still need certification. The case of five or more splits is open.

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

**PROVEN, conditional on S(5) ≤ 160.** The producer
[`no_atMostThree`](../../lean/ClassicalSchur/ObstructionClosureProducers546.lean)
excludes the row with at most three splits for every proper six-colouring
through 546. Under the additional premise R₅(3) ≤ 307, `no_outside18`
excludes the four-split row outside the listed 18 supports. The theorem
`remaining_rows` combines both exclusions with unique coverage. A proper
colouring must then occupy one of the five listed four-split groups or
have at least five splits. Both bounds are explicit hypotheses. The other
rows remain to be excluded.

| Branch | Status and dependencies | What remains |
|---|---|---|
| 0–3 splits | **PROVEN, conditional on S(5) ≤ 160.** Four-split lower bound | Retain the five-colour premise in the final proof. |
| Exactly 4, outside the 18 supports | **PROVEN, conditional on S(5) ≤ 160 and R₅(3) ≤ 307.** The Lean producer rules out this row. | Eliminate the five listed groups. |
| Exactly 4, thirteen of the 18 supports | **EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and R₄(3) ≤ 62.** Initial reduction to five | Certify the finite eliminations and representative coverage. |
| Exactly 4, (14,182,196,231) or (56,105,182,238) | **EMPIRICALLY VERIFIED, conditional on the preceding inputs at 62.** Column count gives at most 536 matched sites against 537 required. | Lean task 15. |
| Exactly 4, (56,182,231,238) | **EMPIRICALLY VERIFIED, conditional on the preceding inputs with R₄(3) ≤ 60.** Translation and equality test gives 1,247 against 1,248 required. | Lean task 17. This branch reopens at 62. |
| Exactly 4, (65,182,234,247) | **EMPIRICALLY VERIFIED, conditional on the preceding inputs at 60.** Swapping marks excludes the last 13 assignments of signature 905. | Certify the larger-row profiles and recursion. |
| Exactly 4, (26,182,195,208) | **EMPIRICALLY VERIFIED, conditional on the preceding inputs at 60.** Price 12 eliminates 2149. Final replay excludes all 72 left under 3109 and 3237. | Lean tasks 16, 18 and 19. |
| Exactly 5 | **EMPIRICALLY VERIFIED, conditional on the inputs below.** Joint colours, recolouring and edge choices leave **6,779** supports without R₄ or **6,661** with the full four-split exclusions. | Open. Lean tasks 20–22 and 24. |
| 6–272 splits | Open | Apply the [unrestricted conditions](../universal-obstruction/README.md) or prove a new global bound. |

## Restrictions across rows

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160, R₅(3) ≤ 307 and
the joint and blocker checks.** For four splits the edge test
excludes (26,156,182,208), (52,130,182,234) and (78,104,182,260)
among the initial thirteen without using R₄.

**PROVEN, conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** If the
terminal colour occurs exactly twice then there are at least
14 splits.
Its earlier site x must be a multiple of six at most 161.
This restriction does not require the four-split computations.
Under the same premises and the Schur bounds through four colours,
the prefix argument
raises the minimum to 15, 16 or 17 at x ≥ 6, 15 or 46 respectively
when x does not divide 546.

## Five-split coverage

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
five-split row.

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
| Projection modulo 182 | **PROVEN.** At least seven deficient labels among 1…91 when neither 182 nor 364 has colour L. No R₄ input. | Tasks 1–2 formalize the projection and count. Neither the count nor the other deficiency restrictions imply a contradiction yet. |

## Proof dependencies and checks

* S(5) ≤ 160 remains an explicit premise. The Lean inventory distinguishes
  builds under the pinned project toolchain from standalone checks.
* The [Tatarevic preprint](https://arxiv.org/abs/2610.36648v2)
  supplies R₄(3) ≤ 60. Its computation has not been independently
  audited here. The separate Ramsey matrix
  tracks work to discharge this dependence. With just 62 retain three
  supports and do not infer a five-split minimum.

The coverage check concerns the branch definitions and support lists.
The four-split table check compares the matrix with the merged replay
results and retained assignments. It checks the arithmetic, unique keys,
verdict counts and the digest of the retained file. It does not certify
the underlying exclusions.

## Key to the numbered proof tasks

| Task | Subject |
|---|---|
| 1–2 | Projection modulo 182 and the resulting deficiency count |
| 3 | Independent blockers for individual colours |
| 5 | Checking propagation certificates |
| 15 | Column count for multiples of 7 |
| 16 | Certificates for the remaining finite exclusions |
| 17 | Charging after translation and classifying equality |
| 18 | Larger rows in the 42-cycle |
| 19 | Independent swaps |
| 20 | Five-split supports |
| 21 | Maximal terminal colour classes and triangle marks |
| 22 | Rigidity of the folded projection |
| 24 | Edge choices in the 42-cycle |
