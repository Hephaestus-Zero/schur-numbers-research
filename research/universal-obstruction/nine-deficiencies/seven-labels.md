# Seven restricted multiples at arbitrary step

**PROVEN (Lean), conditional on the palettes, majorities and special
sites below.** Let L be the terminal colour and e the other colour at
182 and 364. For each folded step d = 1,…,90 in ℤ/182, consider the
six lifts of each folded label {id, −id} in the table. A majority
requires at least two pairs {x, 546−x} in the indicated colour at
both ends. With v(546) = L and either order of L and e at 182 and
364, these restrictions preclude a proper colouring even on the
selected sites alone.

| Multiples i of d | Allowed colours on all six sites | Required majority |
|---|---|---|
| 1, 3 | L, e, D | |
| 2 | L, e, D | D |
| 4, 5, 8 | L, e, C | |
| 9 | L, e, C | C |

**EMPIRICALLY VERIFIED, conditional on the four-majority projection
and the two-good rule.** Within that projection, a gap omitting both
translated majority colours A and B and lying among the signed sums
of good C labels has palette L, e, D. Exchanging C and D supplies
the other palette. The obstruction then applies for any counts of
deficient and available labels. [Projection setup](README.md#setup)

## What Lean checks

**PROVEN (Lean), conditional on the displayed hypotheses.**
[`no_seven_restricted_multiples_on_sites`](../../../lean/ClassicalSchur/SevenRestrictedMultiples.lean)
requires properness only when both summands and their sum are selected.
The theorem allows any natural step, repeated rows and coincident
colour parameters. For steps 0 and 91 modulo 182 the required second
majority would lie in column zero, contradicting 182 + 182 = 364.
The companion theorem `no_seven_restricted_multiples` applies to a
proper word on the whole interval.

Each of the [20 refutations](../../../lean/ClassicalSchur/SevenGapCertificates.lean)
serves a range of actual steps in one special-colour order. Lean checks
the retained clauses at **every** such step. A positive clause expresses
a palette or the requirement that a majority meets any two of the three
pairs. Each negative clause is an ordinary sum exclusion, possibly a
double or a sum involving a special site. The
[replay code](../../../lean/ClassicalSchur/SevenGapReplay.lean) turns
unit propagation hints into proof terms checked by the kernel. The
[generator](generate_seven.py) reproduces the traces. Checking the
Lean files does not invoke a solver. Deriving the palettes for a
specific intersection remains a separate step.

## Seven even gaps in an eleven-site intersection

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
two-good, diagonal and five-residue rules and the finite four-site block
classification.** At nine noncentral deficiencies with five available
labels, at most three odd, every site of an eleven-site translated
intersection has at most **seven good neighbours**. The antipodal
step 91 counts as exceptional. Each site therefore has at least
three exceptional neighbours.

## Reduction to seven gaps

Let A and B be the two translated majority classes. Call the remaining
two majority colours C and D. The [Lean edge bound](../../../lean/ClassicalSchur/ElevenProjection182.lean)
gives at least 22 exceptional edges. The two colour graphs each have
degree at most four. Eight good neighbours of a site z would therefore
split into two blocks of size four.

**EMPIRICALLY VERIFIED, conditional on the preceding projection rules
and block classification.** Up to translation, multiplication by a
unit of ℤ/182 and exchange of C and D, the surviving placements have

- z = 20,
- C neighbours at 0, 2, 4, 6,
- D neighbours at −10, −2, 8, 16,
- two more sites chosen from −6, 10, 12.

The good C gaps include 14, 16, 18 and 20. Good D gaps include
4, 12 and 22. Every nonzero gap omits A and B on all lifts.
Differences among the four C gaps exclude C on 2, 4 and 6.
The sums and differences 12−4, 22−12, 12+4 and 22−4 exclude D
on 8, 10, 16 and 18. The two-good rule supplies these exclusions
for both signs. The [source manifest](source.sha256) identifies the
classification and original lift check.

## Ordinary sums in the generic cases

Write u(j) = v(2j) for 1 ≤ j ≤ 273. Then u(273) = L and
(u(91), u(182)) is either (L, e) or (e, L). To undo the normalization
of the even gap labels, take the inverse unit modulo 91 up to sign.
Its representative k lies in 1,…,45 and is coprime to 91. There are
36 choices, corresponding to steps d = 2k of order 91 in ℤ/182.

For each row i, take the three sites x = (ik mod 91) + 91j for j = 0, 1, 2,
together with the three reflected sites 273−x. A majority in a row
requires at least two of these three reflected pairs to have the indicated
colour at both ends. The test uses ordinary sums x+y=z in the selected
sites, including x=y. The modular action determines the sites only.

**EMPIRICALLY VERIFIED, conditional on the seven palettes and special
sites above.** Requiring D on row 2 and C on row 9 as majorities
leaves no proper partial colouring for any of the 72 choices of k
and order.

The direct enumeration starts with only the row 9
majority. It tries all three choices for the possibly exceptional pair.
A fixed colour at two summands rules out that colour at their sum.
Fixing a summand and its sum also rules it out at the other summand.
Doubling gives an exclusion as soon as either site is fixed. After these
deductions the search branches on all remaining colours at one site.
Each returned word is checked by a separate scan of the interval.
[Direct enumeration](seven_labels.py)

**EMPIRICALLY VERIFIED, conditional on the same palettes and only
the row 9 majority.** The sole surviving case has k = 22 and u(91) = L.
There are 24 partial words on the 45 selected sites.
All have u(138) = u(226) = L. These sites lie in different row 2
pairs, so at most one pair can be all D. In fact every word has four D
sites but just one D pair on row 2. Row 8 has zero, one or two C pairs
in 8, 12 and 4 words respectively. [The 24 partial words](row-nine.models)

A separate SAT enumeration blocked each of the 24 assignments on its
45 sites. The resulting unsatisfiability proof and the other 71
refutations passed DRAT checking. In the model file the first line
lists the sites. The remaining lines use 0, 1, 2, 3 for L, e, C, D.
As a positive control, omitting row 1 at k = 1 permits a word with all
three original majorities in both orders.

## Transfer to arbitrary steps in ℤ/182

Negation preserves the unordered reflected pairs, so steps can be
folded to 1,…,91. At d = 91 the required good label 2d is zero.
The retained steps are 1,…,90. In that range every id in the table
avoids residues 0 and 91, since each i is coprime to 91.

For each actual step d, the checker finds one of the 36 generic
steps k with the same floor vector for all seven rows.

\[
m_i = \lfloor ik/91\rfloor = \lfloor id/182\rfloor.
\]

Write a generic site as ak + 91b and map it to ad + 182b. The three
positive lifts on row i use a = i and b = j−mᵢ for j = 0, 1, 2.
Their images are exactly (id mod 182) + 182j. The reflected lifts
use the address (−a, 3−b), so the two images in each pair sum to
546. The addresses (0, 1), (0, 2) and (0, 3)
send the special sites 91, 182, 273 to 182, 364, 546 in order.

For an ordinary sum x+y=z among generic sites, the coefficients
of k in x+y−z sum to a multiple of 91 because k is a unit modulo
91. This coefficient has magnitude at most 27, so it is zero.
The coefficient of 91 is then also zero, and the image has an
ordinary sum at the same three addresses. This covers doubles.
A colouring of the actual restriction would pull back to the
generic restriction with its palettes, required majorities and
ordinary sum constraints. If two generic sites share an image,
both receive the colour of that actual site. Within each row the
three reflected pairs still map bijectively to the three actual
pairs, which preserves the majority count.

The checker compares each mapped row with the actual reflected
pairs obtained by scanning the interval and verifies the image
identity for every generic ordinary sum. The numbers of steps
checked in each of the two special orders are recorded below.
[Pullback verifier](seven_labels.py)

| Order of d | 7 | 13 | 14 | 26 | 91 | 182 |
|---|---:|---:|---:|---:|---:|---:|
| Steps checked | 3 | 6 | 3 | 6 | 36 | 36 |

## Effect on the census

**EMPIRICALLY VERIFIED, conditional on the five-label census and its
gap assignments.** The previous three-majority test required goodness
on rows 2, 8 and 9 and used steps of order 91. Each assignment is
counted once, in the first test it meets. All 105 assignments pass
the diagonal test. Together the two tests exclude 382 + 105 = 487
distinct assignments. [Extended hit ledger](six-label-next.hits)

| Grade | Test | Additional assignments | Cumulative |
|---|---|---:|---:|
| 0 | Three majorities at a step of order 91 | 53 | 53 |
| 1 | Three majorities at an arbitrary step | 42 | 95 |
| 2 | Two majorities at an arbitrary step | 10 | 105 |

The original 53 hits belong to distinct shape keys.
The recorded maximum good degrees are six for 18 hits, seven for 32
and eight for three. Each of the three degree-eight shapes loses one
of six assignments. All 53 shapes retain other assignments under the
original test and the diagonal test. [Original hits](five-blocks-close.hits)

Exactly one shape has every assignment covered by the 105 hits.
Its key is `813993233b60db70b526063b711ac7395567d2d198665165a4a35d9052167edf`
and its sites are 0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 178. Its sole
assignment is a grade 1 hit at d = 1 with hues exchanged. The
key already appears as `fast` in the [completed first pass](nine-five-projection-first-pass.out).
The arbitrary-step test therefore adds zero shape exclusions to
that checkpoint. Among the [81 open keys](five-open-81.keys) the test
removes 50 gap assignments on 40 shapes. Every one of these shapes
retains assignments after both filters.

The extended hit rows record the shape key, gap word, grade, folded
step and hue exchange flag. The ledger checker tests the palette
restrictions and checks disjointness from the diagonal exclusions.
The original proof receipts name both files for each of the 72
cases with three majorities. [Ledger checker](check.py)
[Original proof receipts](five-blocks-close.sha256)
