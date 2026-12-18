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

The four-majority branch assumes w(546) = w(182) or w(546) = w(364).
The nonspecial colours are the four outside {w(182), w(364)}.
Here A, B, C and D contain both signs of the good labels in 1,…,90
for those respective colours. **The census omits 0 and 91 from all
four classes**, even if 91 has a majority. Lean’s `majority` can
include 91. Its intersection bounds apply to the smaller classes
by containment. The two-good rule forbids a colour on every lift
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
The [census](five-complete.census) records the coordinates and counts.
The [compressed assignments](five-complete.patterns.xz) list each
shape key with each of its normalized words. The [census hashes](five-complete.sha256)
commit to the uncompressed data.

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
Fifty-five of these shapes have independent exclusions in the
checkpoint below. Only one shape loses every assignment to this test,
and its key already occurs in the projected first pass. On the 81 open
shapes this test excludes 50 words across 40 shapes. Each retains at
least one word after both the diagonal and seven-label tests.

**EMPIRICALLY VERIFIED, conditional on the projection, parity, two-good,
diagonal and five-residue rules, the census and the recorded finite
checks.** The [completed first pass](nine-five-projection-first-pass.out)
of 18 December covers **1,236 of 1,317 shapes** and leaves **81 open**.
It retains the keys and reasons from the checkpoints at
[320](nine-five-projection-checkpoint.out),
[1,001](nine-five-projection-1001.out) and
[1,126](nine-five-projection-1126.out).
The table counts each shape key once.

| Recorded exclusions | Distinct shapes |
|---|---:|
| Diagonal test | 50 |
| Coset capacity | 7 |
| Projected pilot only | 27 |
| Projected first pass | 1,094 |
| Exact-deficiency retry | 3 |
| Ordinary lifts only | 43 |
| Both projected pilot and ordinary lifts | 12 |

The [projected test](projection-formulas.md) places a marker on each
label, flags colours absent from all its lifts and enforces the
five-label availability bound. Its [Lean marker theorem](../../../lean/ClassicalSchur/ProjectionMarkers182.lean)
justifies the marker choices and the availability count.
The [48 pilot keys](nine-five-projection-pilot.keys) have
[39 checked LRAT refutations and nine timeouts](nine-five-projection-pilot.out).
Of those nine, four have separate lift exclusions and five remain open.
The first pass on 1,173 other keys outside the order-26 subgroup
returned [1,094 checked refutations and 79 timeouts](nine-five-fast.out).
The [formula table](nine-five-fast.meta) records the shape key, option
count, variable count and clause count. Each option count uses the
full set of normalized words on that shape, before the two assignment
filters. The two files are the key-sorted union of 37 batches.
[Table digests](nine-five-fast.sha256)

The [ten-case retry](nine-five-tighten-retry.keys) required exactly
nine noncentral deficiencies. A gap assignment already using all five
available labels forces any further deficiency to have an A or B
marker. Three fixed odd deficiencies likewise exhaust the odd budget.
Of the [ten results](nine-five-tighten-retry.out), three refutations
came from first-pass timeouts. The [formula table](nine-five-tighten-retry.meta)
and [hashes](nine-five-tighten-retry.sha256) identify the inputs.
A [shared-displacement retry](nine-five-shared-retry.out) on the other
seven also timed out. The open count consists of 79 − 3 = 76 first-pass
cases and five pilot cases. Of the [81 open keys](five-open-81.keys),
45 generate the subgroup of order 91 and 36 generate the full group
of order 182.

Of the 66 order-26 shapes, 11 fail the diagonal test. The ordinary-lift
test uses six pairs of exterior rows modulo seven for each of the
remaining 55 shapes. The [exact manifest](nine-five-lifts.exact.sha256)
records 319 checked refutations in 330 cases. This closes [51 shapes](nine-five-lifts.closed) and leaves
[11 cases on four shapes](nine-five-lifts.open.tsv). A one-row
interval argument excludes all remaining distinct-row cases on
[two further shapes](nine-five-lifts.interval.closed). For the other
two, `541048f9ea79` and `f082d9121354`, the [five remaining cases](nine-five-lifts.final-receipt)
timed out. The [hashes](nine-five-lifts.sha256) identify the inputs
and the supporting audit files.

The [coupled lift check](nine-five-lifts.coupled.closed) then closed
both remaining shapes. For the paired shape it eliminates all 12
remaining subgroup patterns. For the progression it eliminates six
of eight patterns and tests the last two in each of the three
distinct-row cases. All 66 order-26 shapes are therefore covered
under the stated premises. The [formula and proof hashes](nine-five-lifts.coupled.sha256)
cover 18 subgroup cases and nine exact row-pair cases, including
six earlier same-row checks. The [independent replay receipt](nine-five-lifts.coupled.audit.sha256)
records the supporting audit.

## Six available labels

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
parity and the finite checks.** At nine deficiencies with at most
three odd, there are 11,448,477 six-label masks up to units. A
translated intersection of size at least eleven would have nonzero
displacement because the two classes are disjoint. The 72 units
modulo 182 partition the 181 nonzero displacements into seven orbits
represented by 1, 2, 7, 13, 14, 26 and 91. The [pilot](nine-five-displacement-pilot.out)
with availability at most six left all seven cases unresolved.

**EMPIRICALLY VERIFIED, conditional on the projection, two-good,
diagonal, five-residue and eleven-site rules and the finite checks.**
The [six-label pivot test](six-cross.md) excludes eight noncentral
good neighbours at any site of an eleven-site intersection under
these same deficiency and parity bounds. It checks 34 signatures
with 34 relaxed controls. The test still permits configurations
with at most seven such neighbours at every site.

## Ledger replay

Run from this directory with Python 3.10 or later.

```sh
uv run --offline --no-project python -I -B check.py
uv run --offline --no-project python -I -B seven_labels.py
uv run --offline --no-project python -I -B projection_formulas.py --sample
uv run --offline --no-project python -I -B six-cross.py --formulas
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
recomputes every shape key from the eleven sites and sorted words,
checks all 30,039 words and reproduces the original diagonal output
digest and both seven-label hit lists. The first diagonal witness
uses hue order 1, 2 and increasing side pairs. The folded diagonals
may coincide. The checker also enumerates the seven coset shapes,
matches the 319 exact cases to their receipts and compares the open
list with the complement of the covered keys in the census.

The [projection sample](projection-formulas.md#regeneration) tests
two formulas per run. Omit `--sample` to regenerate all 1,231.
The separate seven-label program solves 72 ordinary restrictions,
compares its 24 control words with the independent enumeration and
verifies the transfer to all 90 noncentral steps. The six-label
command regenerates the 68 ordinary and relaxed formulas and
compares their hashes. [Six-label replay details](six-cross.md)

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
and the original audit notes and scripts. The ledger checks the
normalized census. Enumeration from scratch requires the original
search programs and the 128 four-label or 512 five-label shard runs.

## Five-label enumeration replay

**EMPIRICALLY VERIFIED.** A fresh run of all 512 shards reproduced
the 1,317 census rows, 30,039 normalized words, the complete diagonal
output and the 53 original seven-label hits. Only the CPU time in
the combined census header changed. The rerun checks reproducibility.
Completeness still depends on the pruning and normalization arguments.

For a replay using the original sources listed in the manifest,
place those sources in `inputs/` beside a new working directory.
The run used GCC 16 and two workers. From the working directory
the following commands regenerate the census and diagonal witnesses.

```sh
set -eu
uv run --offline --no-project python -B ../inputs/nine-band.py
g++-16 -I. -I../inputs -std=c++20 -O3 -march=native \
  -DINTERSECTION_SIZE=11 -DAVAILABLE_LABELS=5 ../inputs/nine-band.cpp -o run5
./run5 > control.out
mkdir shards
seq 0 511 | xargs -n 1 -P 2 sh -ec './run5 "$1" 512 > "shards/$1.out"' shard
uv run --offline --no-project python -B ../inputs/nine-census.py \
  shards 5 512 --patterns five-complete.patterns > five-complete.census
uv run --offline --no-project python -B ../inputs/nine-diagonal-filter.py \
  five-complete.census five-complete.patterns > five-complete.diagonal
```

Check for 714 control records and 92,570 census records. Compare the
two uncompressed outputs with the pattern and diagonal digests in
[five-complete.sha256](five-complete.sha256). When the same set of
coordinates can be obtained in several ways, the audit chooses the
least unit among the minimizing placements. It then minimizes over
C,D exchange. Further permutations of a shape's sites by units that
preserve its coordinates can change the archived word list.

## Proof-packet replay

The full solver packets are separate from this repository. With the
five [named archives](five-packets.sha256), `zstd`, `cake_lpr` and
`drat-trim` on PATH, run the [packet checker](replay_packets.py)
after the ledger check.

```sh
uv run --offline --no-project python -I -B replay_packets.py /path/to/packets
```

The checker verifies archive and member hashes, then checks each
CNF with its proof. It expects 39 pilot, 1,094 first-pass and three
retry LRAT proofs plus 319 exact-lift DRAT proofs. Use `--only` with
`pilot`, `fast`, `retry` or `exact` for one group. The checker requires
an explicit success line from each verifier. Timeout receipts do
not count as proofs. The interval and coupled lift checks, the
four-label proofs and the six-label pivot checks have separate
inputs. A successful proof replay certifies the stated formulas.
The reductions from colourings to those formulas are additional
premises of the coverage count.
