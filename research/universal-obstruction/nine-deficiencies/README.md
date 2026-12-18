# Eleven-site intersections at nine noncentral deficiencies

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
two-good and diagonal rules, five-residue bound, four-label census
and finite checks.** The 2026-12-18 audit records exclusions for all
48 normalized eleven-site shapes. With exactly nine noncentral
deficiencies, at most three odd, and exactly four available labels
for a pair A,B, every translated intersection A ∩ (B+t) has at most
ten sites. Any larger intersection would contain a census candidate
on eleven sites.

## Setup

For a hypothetical proper six-colouring through 546, work in ℤ/182.
A lift x is matched when x and 546−x have the same colour. A nonzero
label d, representing {d,−d}, is good when at least two of its three
lifts are matched in the same colour. Otherwise it is deficient.
The noncentral labels are 1 through 90. The antipode 91 is treated as
exceptional throughout the census and is outside the noncentral count.

In the four-majority projection, the good labels belong to four
majority colours after excluding the terminal colour and a second
colour at 182 or 364. A signed good class contains both signs of
each of its labels. The two-good rule forbids a colour on every lift
of a sum or difference of two good steps of that colour, for nonzero
resulting labels. The five-residue bound requires at least four
colours on the positive differences, through 546, between lifts of
any five distinct residues.

Fix distinct signed good classes A and B. A noncentral deficient
label is *available* if all lifts of both signs omit A and B.
The branch has exactly nine noncentral deficient labels, at most
three of them odd, and exactly four available labels for A and B.
The census includes all four available labels in each mask, including
any that do not occur as differences of the candidate sites. It enumerates
eleven-site candidates in A ∩ (B+t). All their nonzero differences
omit A and B on the lifts. The [eleven-site Lean bound](../../../lean/ClassicalSchur/ElevenProjection182.lean)
requires at least 22 exceptional edges. The archived census covers 67,155
available-label mask orbits in 128 shards and gives 2,293 records.

## Four available labels

| Shapes | Evidence in the original audit |
|---|---|
| 1 in an order-13 coset and 6 in order-14 cosets | The coset-capacity calculation rules out eleven sites in each of the two classes' cosets of the same subgroup. |
| 3 in six antipodal pairs with unit step | One combined refutation covers the common set of 28 normalized gap assignments. The relaxed model and the true formula were checked separately. |
| 21 individually keyed shapes | Independent checks of the relaxed models and true-budget refutations in batches of 11, 3, 6 and 1. |
| 6 at spacing one and 6 at spacing two between order-seven fibres | A combined refutation for each spacing covers 35 normalized gap assignments. Both relaxed models and true formulas passed independent checks. |
| 3 in six antipodal pairs with step 7 | The two-good and diagonal rules rule out the eight recorded gap assignments per shape. |
| 1 even progression {0,2,…,20} | Common-displacement clauses follow from a finite search on the four-label masks. The added clauses, relaxed model and refutation were checked. |
| 1 order-26 progression {0,7,…,70} | An exterior-row check rules out five assignments using the total deficiency bound and two using the odd deficiency bound. A second enumeration matched all 14 maximal-set families. |

A shape is the lexicographically least sorted coordinate tuple
obtained by translation and multiplication by a unit modulo 182.
Negation is included in the unit action. A coset of a subgroup of
order m is a congruence class modulo 182/m. An antipodal window
with step d consists of both lifts of each of a, a+d, …, a+5d
modulo 91. A unit-step window with eleven sites occupies six
residues modulo 7 because all six columns are occupied and the two
lifts of a column agree modulo 7. A step-7 window occupies one
residue modulo 7. Translation and unit multiplication preserve the
number of residues modulo 7, so the two window groups are disjoint.
Order-seven fibres are the cosets modulo 26. Two occupied fibres can
be moved to residues 0 and 1 precisely when their difference modulo
26 is coprime to 26.

The order-26 window calculation uses the common good hue D at 28 and 63
in all eight assignments for each shape. The two-good rule excludes
D at 35, 56 and 91. These labels already omit A and B, so their lifts
use only the other majority hue C and the two special hues. The
diagonal rule applied to 35 and 91 makes 56 deficient, and applied
to 56 and 91 makes 35 deficient. Each recorded assignment requires
at least one of 35 and 56 to be good.

## Five available labels

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
parity, two-good and diagonal rules, five-residue bound and finite
checks.** Keeping the same nine deficiencies and changing the available
count to five gives 1,001,856 mask orbits. The 512-shard census records
92,570 candidates, 1,317 normalized shapes and 30,039 gap assignments.
The [census hashes](five-complete.sha256) identify the underlying files.

Two implementations each report 382 rejected assignments across the
census. In [50 shapes](five-diagonal-closed.out) all assignments are
rejected. Those shapes account for 80 of the 382 rejections. The seven
shapes in cosets of order 13 or 14 are disjoint from the 50. The coset
argument uses the deficiency budget and five-residue bound and works
for any number of available labels. These two tests cover 57 shapes.
The ten-site cap above applies to four available labels.

**EMPIRICALLY VERIFIED, conditional on the same rules and the block
classification.** The [seven-label test](seven-labels.md) bounds the
number of good neighbours of any site by seven. Allowing arbitrary
steps and requiring only two good labels extends the original 53
assignment exclusions to [105 on 95 shapes](six-label-next.hits).
Twenty-four of these shapes have independent exclusions in the
checkpoint below. Only one shape loses every assignment to this test,
and its key already occurs in the projected first pass.

**EMPIRICALLY VERIFIED, conditional on the projection, parity, two-good,
diagonal and five-residue rules, the census and the recorded finite
checks.** The [1,001-key checkpoint](nine-five-projection-1001.out)
of 18 December covers **1,001 of 1,317 shapes** and leaves **316 open**.
It retains all 320 keys and reasons from the
[earlier checkpoint](nine-five-projection-checkpoint.out).
The table counts each shape key once.

| Recorded exclusions | Distinct shapes |
|---|---:|
| Diagonal test | 50 |
| Coset capacity | 7 |
| Projected pilot only | 27 |
| Projected first pass | 864 |
| Ordinary lifts only | 41 |
| Both projected pilot and ordinary lifts | 12 |

The projected test places a marker on each label, flags colours absent
from all its lifts and enforces the five-label availability bound.
The [48 pilot keys](nine-five-projection-pilot.keys) have
[39 checked LRAT refutations and nine timeouts](nine-five-projection-pilot.out).
Of those nine, two have separate lift exclusions and seven remain open.
The first pass tests 1,173 other keys outside the order-26 subgroup.

Of the 66 order-26 shapes, 11 fail the diagonal test. The ordinary-lift
test uses six pairs of exterior rows modulo seven for each of the
remaining 55 shapes. The audit records 319 checked refutations in 330
cases. This closes [51 shapes](nine-five-lifts.closed) and leaves
[11 cases on four shapes](nine-five-lifts.open.tsv). A one-row
interval argument excludes all remaining distinct-row cases on
[two further shapes](nine-five-lifts.interval.closed). For the other
two, `541048f9ea79` and `f082d9121354`, the [five remaining cases](nine-five-lifts.final-receipt)
timed out. The [hashes](nine-five-lifts.sha256) identify the inputs
and the supporting audit files.

## Six available labels

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
parity and the finite checks.** At nine deficiencies with at most
three odd, there are 11,448,477 six-label masks up to units. A
translated intersection of size at least eleven would have nonzero
displacement because the two classes are disjoint. The 72 units
modulo 182 partition the 181 nonzero displacements into seven orbits
represented by 1, 2, 7, 13, 14, 26 and 91. The [pilot](nine-five-displacement-pilot.out)
with availability at most six left all seven cases unresolved.

## Ledger replay

Run from this directory with Python 3.10 or later.

```sh
uv run --offline --no-project python -I -B check.py
uv run --offline --no-project python -I -B seven_labels.py
```

The checker compares the archived copies with their recorded SHA-256
digests. It checks coordinate normalization, panel totals, geometric
membership and that the first eleven individual receipt keys match
the first eleven panel rows. It checks the three order-26 replay
rows against the panel and reconstructs the order-26 progression
shape hash from its seven recorded assignments. It computes coverage
from the disjoint groups and the archived receipts.

The checker counts mask orbits for four, five and six available labels
by averaging fixed subsets over units modulo 182. For five labels it
verifies the totals on the 50 fully rejected shapes, enumerates the
seven coset shapes and checks disjointness by coordinates. It also
checks the projected and ordinary-lift key lists, the unresolved
cases and all 105 seven-label witnesses. The separate seven-label
program solves 72 ordinary restrictions, compares its 24 control
words with the independent enumeration and verifies the transfer to
all 90 noncentral steps. Repeating the projected and ordinary-lift
proof checks requires their full proof packets.

The [panel](nine-four.panel) gives the shape hash, record count,
distinct gap-assignment count and eleven coordinates per row. The
shape hash commits to the coordinates and the sorted normalized
gap assignments. The individual receipts give the shape hash followed
by hashes of the relaxed formula, true formula, relaxed model and
DRAT proof in batches of [eleven](prefix11.replay),
[three](extra.individual.replay), [six](extra2.individual.replay)
and [one](last-even.individual.replay). The combined [window](nine-window.sha256) and
[fibre](nine-fibres.sha256) receipts identify the original formulas,
proofs, controls and inputs.
The [order-26 window replay](nine-order26.replay) lists its three
panel rows. The [order-26 progression replay](nine-order26-ap.replay)
lists all seven checked assignments and the exterior-row counts.
The [even progression receipt](nine-align.shape.sha256) identifies the
common-displacement input, formulas, relaxed model and proof.

The [source manifest](source.sha256) identifies the archived copies
and the original audit notes and scripts. Replaying the entire census
and the exclusions requires the original 128 shards, gap assignments,
finite-check scripts, formulas, models and DRAT files.
