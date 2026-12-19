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

### Forcing one crossing

**PROVEN in Lean.** Suppose x is the only old site with a legal crossing
to the frozen colour d. For a repair with a released endpoint,
[`update_of_unique_crossing`](../../lean/ClassicalSchur/Release.lean)
allows us to set x to d. All old sites of d are frozen. Any other site
newly coloured d would itself give a legal crossing, since all its
companions of colour d in the original word remain d. The endpoint is
outside this class. Thus setting x to d is safe, and every maximal
transfer contains x.

For a proper tracked 545-word,
[`tracked_repair_iff_forced`](../../lean/ClassicalSchur/ReleaseCounts545.lean)
combines this update with the representative endpoint test. For example,
if site 395 is the unique crossing into 5 for mask 0134, testing 395 in
colour 5 suffices. This still requires a colouring of the remaining sites.

**PROVEN by direct check.** The endpoint restriction matters. Starting
with the one-site word `0` and releasing {0}, the unique crossing to
colour 1 is legal on the old interval. The word `01` is proper, but
changing its first site to 1 makes 1 + 1 = 2 monochromatic.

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

## Mask 2345 without counts

**PROVEN in Lean, conditional on the pattern and alignment.** Let the
source be a proper completion of pattern 4 with source colours 0 and 1
mapped respectively to pattern colours 2 and 0. Release 2, 3, 4 and 5.
There are **at most three inclusion-maximal transfer sets** for any such
source. A single proper source attains the bound.

The construction in [`Release2345.lean`](../../lean/ClassicalSchur/Release2345.lean)
uses two sets H₀ and H₁. A site lies in Hᵢ when putting it in source
colour i causes no sum using the fixed sites of that colour. The second
set is sum-free. From the first, remove one of six lists Oₖ to obtain
a sum-free set. The choice is admissible when Oₖ avoids the old sites
of colour 0. Put Uₖ = (H₀ ∖ Oₖ) ∪ H₁. The residual domain Dₖ consists
of the old sites outside Uₖ together with 546.

| k | Oₖ | Sites in Uₖ | Sites in Dₖ |
|---:|---|---:|---:|
| 0 | 158, 265, 281, 388 | 185 | 361 |
| 1 | 98, 158, 388, 448 | 185 | 361 |
| 2 | 98, 158, 265, 388 | 185 | 361 |
| 3 | 98, 205, 341, 448 | 187 | 359 |
| 4 | 98, 205, 158, 448 | 186 | 360 |
| 5 | 98, 205, 158, 265 | 186 | 360 |

For an admissible k, keep the old frozen sites unchanged. Send all
released sites in H₀ ∖ Oₖ to 0 and those in the rest of Uₖ to 1.
Overlapping hulls cause no conflict. Conversely, after any feasible
transfer the new word still agrees with every fixed pin. In particular,
183, 256, 290 and 363 still have colour 0. The case split
`avoid_omit` uses sums with these four pins to find a list avoiding
all sites then coloured 0. Thus the transferred set is contained in
the transfer for an admissible k.

The domains satisfy D₃ ⊂ D₄ ⊂ D₁ and D₅ ⊂ D₂. Together with D₀, these
make three chains. Within each chain, a smaller residual domain gives
a larger transfer when both choices are admissible. Only one distinct
maximal set can come from each chain.

### Three tests for the whole aligned family

**PROVEN in Lean.** Fix any endpoint colour j in {2, 3, 4, 5}.
If **any** aligned completion admits a repair, then at least one of
**D₀, D₃, D₅** admits a proper colouring using the released colours
with 546 coloured j. Restrict a residual solution to the smallest
domain of its chain.

Conversely, start with the [synthetic example](#a-reproducible-example)
and change sites 98 and 448 to colour 3. This proper source admits
all three choices at once. A solution on **any one** gives a repair
of that source. The proof of
[`exists_repair_iff_three`](../../lean/ClassicalSchur/ReleaseExample545.lean)
uses this same witness in the reverse direction. It releases 377 sites.
For a specified source, `repair_iff_six` instead tests those k for which
the omission list is admissible. The three colourability tests remain open.

### When every candidate can move together

**PROVEN in Lean, conditional on the pattern and alignment.** Let F be
the number of frozen old sites and C the number of distinct released
sites that can individually move to a frozen colour. A transfer for
an admissible k covers at least 185 sites together with the frozen
sites. Consequently F + C ≥ 185. If F + C ≤ 185, equality holds, every
candidate can move together and exactly one maximal transfer remains.
Its residual domain has 361 sites, so it is one of **D₀, D₁, D₂**.

In particular, the [five counts and two crossing observations](#what-five-mask-counts-determine)
give the required alignment for a proper tracked source and F = 170.
If there are at most 15 directed crossings in mask 2345,
[`of_counts`](../../lean/ClassicalSchur/Release2345.lean)
gives exactly 15 directed crossings at 15 distinct sites.
The word determines which of the three 361-site domains to test.

**EMPIRICALLY VERIFIED.** The [replay](release_2345.py) realizes all
three domains with the same 15 mask counts, the same populations, the
same 6/9 split and even the same list of 15 directed crossings for 2345.
It also checks an example where one of 15 candidates has two possible
destinations. In a different example F + C = 186 and all candidates
cannot move together. Sites 98 and 281 can only move to 0, but
98 + 183 = 281 and 183 already has colour 0.

To check the examples, the six domains and the CNF encoding, run

```sh
uv run --offline --no-project --no-cache python -I -B research/edit-bound-545/release_2345.py
```

Add `--cnf-dir scratch/2345` to write `2345-0.cnf` through `2345-5.cnf`.
Each file lists sites in increasing order in a comment. The four
variables for site index i, starting at index zero, are 4i + 1 through
4i + 4. Each site gets exactly one colour. The clauses exclude every
monochromatic sum, including doubles, and fix the endpoint to the
first colour by permutation. These files encode the open tests.
