# Releasing four colours of a proper 545-word

**PROVEN in Lean.** Suppose a proper word w on [1,N] has colours in a
finite palette. Choose a subset R of colours. Freeze **every** old site
whose colour is outside R, including any site where the original pattern
left a choice. A repair is a proper word through N + 1 respecting these
frozen sites. Released sites may take any colour. The new endpoint has
a specified colour j.

This differs from [freezing just the fixed sites](source-profile.md#freezing-some-colours).
It also gives no bound on the number of edits one is allowed to make.

## Reducing the search to maximal transfers

**PROVEN in Lean.** A transfer is a set D of released sites that can
simultaneously take colours outside R while keeping the old word unchanged
elsewhere and proper through N. Maximal means that no strictly larger
feasible set contains D. When enlarging the set, the assigned colours
may all change.

For j in R, [`Release.repair_iff_maximal`](../../lean/ClassicalSchur/Release.lean)
gives the following test. A repair exists precisely when **some
inclusion-maximal transfer** leaves a solution of this smaller problem.

1. Keep the released sites outside D and add N + 1.
2. Colour just those sites from R, assigning j to N + 1.
3. Forbid every monochromatic sum supported on those sites, including doubles.

Given a repair, collect all released sites sent outside R. Restoring the
other released sites to their original colours gives a feasible transfer.
Every colour class is then a subset of an old class or of a repaired
class. Enlarge the transfer to a maximal one and restrict the remaining
colouring. Conversely, combine the transferred sites and frozen sites
with any solution on the remainder. A monochromatic sum would have all
three sites in one of the two disjoint palettes.

For j outside R, any repair implies that simply appending j to the
original word works. The old j-sites were all frozen. Swapping any two
colours within R preserves all frozen sites, so one representative
endpoint in R suffices for the released colours.

**PROVEN in Lean.** For a proper tracked 545-word the
[fixed-site bound](README.md) rules out any direct extension.
For any nonempty R, [`tracked_repair_iff_maximal`](../../lean/ClassicalSchur/ReleaseCounts545.lean)
therefore tests all endpoint choices with one selected j in R. Every
transfer into frozen colours avoids the fixed pins. A blocker for a
new frozen colour at a pin would force a second pin of that frozen
colour to change.

### Why individual placements and largest sets can mislead

**PROVEN in Lean.** Call a site a candidate if it can move to some
frozen colour by itself. The union of the maximal transfers is exactly
the candidate set. There is a unique maximal transfer precisely when
all candidates can move together. Deleting all candidates always gives
a necessary residual test. If they can all move together, the same test
also suffices.

**EMPIRICALLY VERIFIED.** Two small examples in
[`release_counts.py`](release_counts.py) use the colours 0, 1, 2 with
R = {0} and j = 0. Sites are numbered from 1.

* For `010202012`, the unique largest transfer {1,3,7} leaves
  5 + 5 = 10 in colour 0. The smaller maximal transfer {5,7} works.
  A repair is `0102122120`.
* For `0120110`, deleting all candidates leaves just the endpoint 8.
  The maximal transfers {1,7} and {4} each leave a forbidden sum.
  There is no repair.

## What five mask counts determine

Write a mask as its four released colour labels, numbered 0 through 5.
Count only old sites. A legal addition of colour d is a site initially
of a different colour where changing that site alone to d leaves the
whole 545-word proper.

| Released colours | 2345 | 1345 | 1245 | 1235 | 1234 |
|---|---:|---:|---:|---:|---:|
| Released sites | 375 | 340 | 401 | 348 | 392 |

**PROVEN in Lean.** These counts determine the six class sizes
(81, 89, 124, 63, 116, 72). Each count omits label 0 and one other
label. Summing the five counts counts each site of nonzero colour
four times. This recovers the size of class 0, and subtraction gives
each other size.

**PROVEN in Lean, conditional on membership in the tracked family.**
Suppose a proper word through 545 has the five counts above and agrees
with one of the [23 patterns](../../lean/ClassicalSchur/LockedData545.lean)
after a colour permutation. [`pattern_of_five_counts`](../../lean/ClassicalSchur/ReleaseCounts545.lean)
shows that a legal addition of colour 5 at site 395 forces **pattern 4**
(numbering from 1). If the old colour at 395 differs from 2 and at least
seven distinct sites allow legal additions of colour 1, then
`alignment_of_five_counts` gives both the old colour **4** and the map
from word labels to pattern labels **(2, 0, 1, 3, 4, 5)**.

The seven-site threshold rules out mapping colour 1 to pattern colour 2.
That pattern colour has 96 sites allowed by the fixed pins. Its 89 old sites
and seven possible additions would fill all 96. Four disjoint pairs
starting at 98, 158, 205 and 265 differ by 183, a fixed site of colour 2.
An old site in any such pair would block the other endpoint. All eight
endpoints would therefore have to be additions.

The theorem `alignment_of_five_counts_and_crossings` takes the two
conditions directly from masks. A legal transfer at 395 to colour 5 in
mask 0134 excludes old colour 2. Seven directed transfers to 1 in mask
2345 have distinct source sites because the destination is fixed.
These conditions do not establish membership in the family or identify
a particular word.

## A reproducible example

**PROVEN in Lean.** [`exists_release_count_example`](../../lean/ClassicalSchur/ReleaseExample545.lean)
supplies a proper completion of pattern 4 satisfying the five counts,
with old colour 4 at 395, a legal transfer there to 5 under mask 0134,
and at least nine transfers to 1 under mask 2345. This is a synthetic example constructed
from public pins.

**PROVEN in Lean.** Across all 15 masks of size four, each old site is
released ten times. Each legal directed change is from a released to a
frozen colour in four masks. These identities count site and colour
pairs. A site with two possible destinations in one mask contributes
twice to the second count.

**EMPIRICALLY VERIFIED** for the example. The
[replay](release_counts.py) checks the packed Lean word and enumerates
the following data independently of any solver. A transfer can have
more than one assignment to the frozen colours.

| Quantity | Count |
|---|---:|
| Legal directed changes across the whole word | 91 |
| Distinct sites of those changes | 88 |
| Directed changes summed over masks | 364 |
| Candidate sites summed over masks | 361 |
| Inclusion-maximal site sets summed over masks | 28 |
| Assignments on those maximal sets | 31 |
| Masks permitting a simultaneous move of every candidate | 8 |
| Maximal sets missed by keeping only the largest sizes | 10 |

For mask 2345 all 15 candidates can move together, six to 0 and nine
to 1. For mask 0134 only site 395 can move to 5. Its 25 candidates
give two maximal transfers of sizes 23 and 24. Neither the counts nor
the enumeration settle the residual colouring problems through 546.

Run the checks from the repository root.

```sh
uv run --offline --no-project --no-cache python -I -B research/edit-bound-545/release_counts.py
```
