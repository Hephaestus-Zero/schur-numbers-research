# What projection modulo 182 rules out

This note tracks a restriction across the rows of the [closure matrix](../obstruction-closure-matrix/README.md).
A [split](README.md#reflection-restrictions) is a pair of sites summing to 546
with different colours. A deficient label counts a different object.

For a proper six-colouring w through 546 put L = w(546). Work in ℤ/182.
The lifts of a label d in 1,…,90 are d, d+182 and d+364. A lift is
matched when it has the same colour as its reflection about 273.
A label is good when at least two of its lifts are matched in one colour.
That colour is its majority. Otherwise the label is deficient. Let H be the
number of deficient labels in 1,…,90. Omit the antipode 91 even if it is
deficient. The signed classes in the census contain d and −d for
each good label d in 1,…,90 of the specified colour. They omit
0 and 91. Class sizes count both signs. The Lean definition
`majority` also permits the antipode, so bounds on its translates
apply to the census classes by containment.

**PROVEN (Lean).** The [two-good rule](../../lean/ClassicalSchur/TranslatedProjection182.lean)
excludes a majority colour from every positive lift through 546 of a
difference of two members of its class. Taking the same member twice
excludes w(182), w(364) and L as majority colours. Doubling forces
w(182) ≠ w(364). This gives two branches with at most three or four
remaining colours. The [five-residue test](../../lean/ClassicalSchur/FiveResidues.lean)
says that the positive differences through 546 among lifts of five
distinct residues require at least four colours.

## Both special colours differ from L

**PROVEN (Lean).** In this branch [H ≥ 16](../../lean/ClassicalSchur/DestinationProjection182.lean).
The number of fully matched, three-colour columns plus the split count
is [at least 17](../../lean/ClassicalSchur/RainbowColumns182.lean#L75) and
[at least 18 when label 91 splits](../../lean/ClassicalSchur/RainbowColumns182.lean#L92).
The bounds follow from properness through 546 and the two inequalities
defining this branch.

**PROVEN (Lean), conditional on the listed support and the low-endpoint
condition.** For a proper word with support (26,156,182,208),
(52,130,182,234) or (78,104,182,260), suppose each split label other than
182 has colour L at its smaller endpoint.
[`one_column_restriction`](../../lean/ClassicalSchur/RainbowColumns182.lean#L140)
then gives both w(182) ≠ L and w(364) ≠ L, as well as at least 15 fully
matched, three-colour columns.

**EMPIRICALLY VERIFIED, conditional on the internal intersection, integer
feasibility and placement checks.** The two-shift and quadratic counts
exclude all ten candidate profiles at H = 17 after the earlier size
restrictions. The minimum in this calculation is H ≥ 18. At H = 18,
four-point consistency excludes six of 19 profiles. Five-point
consistency excludes eleven more. The two surviving profiles have
the following necessary conditions.

| Signed class sizes | Required intersection of the two largest classes after translation | Minimum splits |
|---|---:|---:|
| (56,54,34) | 20 or more sites | 17 |
| (56,56,32) | 21 or more sites | 22 |

Consequently the calculation requires H ≥ 19 at up to 16 splits.
Through 21 splits only the first profile can remain at H = 18,
with maximum intersection exactly 20. The stronger conclusion H ≥ 19
at *every* split count would follow with the additional input R₄(3) ≤ 61.
The counts and terminal-site argument come from tasks 95–104. Their
complete certificates and an end-to-end audit are outside this repository.

## One special colour equals L

For two distinct signed majority classes I and J consider X = I ∩ (J+t).
A noncentral deficient label is *available* to this pair if no lift of
either sign has either of their colours. The [lift-palette rules](../../lean/ClassicalSchur/ExclusivePalette182.lean)
describe these restrictions. A bound on |X| concerns one pair of classes
and one translation. It is not a bound on H.

**EMPIRICALLY VERIFIED, conditional on S(4) ≤ 44, the projection, the
diagonal rule and the finite checks.** The minimum in this branch is
H ≥ 9 without a split budget.

* The preliminary noncentral calculation gives H ≥ 7. At H = 7 the
  uniform intersection search covered 11,444,878 mask representatives
  in 512 shards. All four normalized records passed relaxed controls
  and each true formula had a checked refutation.
* At H = 8 the movement and exit checks leave 35 of 94 marked rows.
  Counting anchors in the fourth class eliminates all 35 (tasks 152–154).

**EMPIRICALLY VERIFIED, conditional on the projection, pivot, subgroup
and fibre reductions.** A separate check at H = 8, with at most two odd
deficiencies and at most seven available labels, excludes 14 sites in X.
It covered 16,384 shards. All 262 remaining formulas passed a second
proof replay and relaxed-model checks. This check has the smaller
eight-deficiency budget.

## Exactly nine noncentral deficiencies

**EMPIRICALLY VERIFIED, conditional on the projection, parity, small-label
and movement checks.** At H = 9 at least six deficient labels are even.
In particular, at most three are odd. The grid of class sizes and marks
requires at least one translated pair intersection meeting a threshold
in the table. Imposing the complementary caps leaves 54 marked rows
after the anchor test and none after movement (task 155).

| Available labels for the pair | Required size of X | Status |
|---:|---:|---|
| 4 | ≥ 11 | Excluded subject to the four-label checks below |
| 5 | ≥ 11 | [1,236 of 1,317 shapes covered](nine-deficiencies/README.md#five-available-labels) |
| 6 | ≥ 11 | [All seven displacement cases open](nine-deficiencies/README.md#six-available-labels) |
| 7 | ≥ 12 | Open |
| 8 | ≥ 14 | Open |
| 9 | ≥ 15 | Open |

**PROVEN (Lean), conditional on w(182) = L or w(364) = L.**
For any eleven distinct sites in X, [`eleven_projection`](../../lean/ClassicalSchur/ElevenProjection182.lean)
derives the [local graph rules](../../lean/ClassicalSchur/ElevenExceptionalEdges.lean)
from properness. Join two sites when their difference has one of the two
remaining majority colours, reserving step 91 as exceptional. These
two graphs are simple, edge-disjoint and triangle-free with maximum
degree four. For each ordered pair of endpoints there is at most one
path using the first colour and then the second. An exceptional edge
has difference 91 or a sign of an available deficient label. The sum
of exceptional degrees is at least 44, giving at least 22 undirected
edges. Some vertex of exceptional degree h starts at least 12 + (h−4)²
non-returning exceptional walks of length two. A cyclic example on
eleven vertices attains both bounds. Realizing that example in a
projected colouring is a separate question.

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
parity, two-good, diagonal and five-residue rules and the audited finite
checks.** The [four-label ledger](nine-deficiencies/README.md) covers
all 48 normalized shapes in 2,293 records from 67,155 mask orbits.
An intersection of size at least eleven would contain an eleven-site
subset, so the cap is ten for exactly four available labels. The public
checker verifies the partition and receipt references. Reproducing the
census and the solver proofs requires the original audit artifacts.

**EMPIRICALLY VERIFIED, conditional on the same rules and the five-label
census.** With exactly five available labels, the diagonal and coset
checks cover 57 shapes. The projected pilot covers 39 and the first
pass covers 1,094 others. The exact-deficiency retry closes three
more. Ordinary lifts exclude 55, including twelve of the pilot
shapes. The [five-label ledger](nine-deficiencies/README.md#five-available-labels)
therefore leaves [81 shapes open](nine-deficiencies/five-open-81.keys)
after the first pass.

**PROVEN (Lean), conditional on the specified lift palettes, special
sites and majorities.** The [seven-label restriction](nine-deficiencies/seven-labels.md)
needs majorities on multiples 2 and 9 and works for any step. It
still requires the palette on multiple 8.

**EMPIRICALLY VERIFIED, conditional on the projection rules, the
eleven-site edge bound, the block census and the finite lift checks.**
For at most six available labels and at most three odd, each site in
an eleven-site intersection has at most seven good neighbours.
The [34 lift checks](nine-deficiencies/six-cross.md) rule out eight.
Step 91 counts as exceptional. This leaves intersections satisfying
the degree bound open.
