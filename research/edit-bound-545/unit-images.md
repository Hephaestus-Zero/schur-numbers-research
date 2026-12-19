# Unit images of the 23 locked patterns

**PROVEN (Lean).** Let w complete one of the
[23 patterns](../../lean/ClassicalSchur/LockedData545.lean), allowing a
global permutation of the six colours. For any u coprime to 546 put

> v(i) = w(u·i mod 546) for 1 ≤ i ≤ 545.

If v is proper, then v also completes a tracked pattern up to renaming.
The source w may have monochromatic sums. In the reverse direction,
if v completes a tracked pattern up to renaming and w is proper, then
w completes a tracked pattern up to renaming. See
[`inPatterns_unitImage` and `inPatterns_of_unitImage`](../../lean/ClassicalSchur/UnitImages545.lean).

In particular a proper word outside the tracked families cannot enter
them via multiplication by a unit. Whether any proper word outside the
families exists remains open.

## What survives multiplication

**PROVEN (Lean).** A unit sends x and 546 − x to positive residues whose
sum is 546. It fixes the midpoint 273. For *any* prefix with an extension
of terminal colour c, a proper image prefix also has an extension of
colour c. The inverse unit gives the reverse transport when the original
prefix is proper. Only sums ending at 546 remain to be checked in the
receiving prefix.

**PROVEN (Lean).** For a tracked source, all
[five tests on nine complementary pairs](README.md#fixed-tests-with-nine-complementary-pairs)
survive multiplication. Each test on the image maps onto the pairs of
some source test, allowing swapped endpoints. Every colour therefore
occurs on both ends of some pair in each test. Neither word needs to be
proper. In particular, no such image can be the first 545 sites of a
proper word through 546.

**PROVEN (Lean).** For a proper image choose its destination pattern K
and a permutation π taking image colours to the labels of K. This one
choice works against every proper candidate f through 546 and every
relabelling σ of f. On the fixed sites of K, v differs from σ ∘ f at
least 52 times, except when K is the fifth pattern and π(σ(f(546))) = 3.
In that case the bound is 51. This uses
[`InPatterns.fixed_distance_by_colour`](../../lean/ClassicalSchur/UnitImages545.lean)
and gives no claim that either bound can be attained.

**EMPIRICALLY VERIFIED.** Multiplication can destroy properness of the
prefix. In the first pattern the pins at 363 and 180 have colour 3.
For u = 545 the image has a monochromatic sum 183 + 183 = 366.
The [pattern reader](three_source.py) checks a proper source completion
from the first product.

## Counting which pattern and unit pairs are possible

**PROVEN (Lean).** There are 23 distinct patterns and 144 unit residues.
Each entry counts pairs (K, u) for which **some** completion w of K meets
the indicated condition. Different entries can use different words.

| Source pattern | Proper image | Same source and image both proper |
|---|---:|---:|
| Each of the 22 patterns other than pattern 4 | 12 | 12 |
| Pattern 4 | 32 | 20 |
| Total pairs | 296 | 284 |

A pair counts once regardless of how many words, colour permutations
or destination patterns witness it. In the last column the very same
w must be proper before and after multiplication. See
[`feasible_units_per_pattern` and `feasible_unit_totals`](../../lean/ClassicalSchur/UnitFeasibility545.lean).
The [finite checker](../../lean/ClassicalSchur/UnitFeasibleCheck545.lean)
uses three kinds of [evidence](../../lean/ClassicalSchur/UnitFeasibleCert545.lean).

- **3,016 impossible images.** The checked membership tree has only
  clashes at its leaves, ruling out every proper image.
- **12 possible only with an improper source.** A full word gives a
  proper image. A separate tree rules out every jointly proper witness
  by finding a monochromatic sum in the source or in its image.
- **284 jointly possible pairs.** One full word meets the pins and
  passes both properness checks.

The checker records sites of each colour as bits. For each positive
summand x it compares the sites of the colour at x with their translate
by x. A common bit at x + y would witness a monochromatic sum, including
the case x = y. The proof checks actual words for positive claims. A
failed attempt to construct a word supplies no negative evidence.

## How many proper images can one word have?

**PROVEN (Lean).** The sharp maximum for a fixed tracked word is **12**.
It holds even if the word is improper. More generally, having just one
tracked unit image suffices for the upper bound. This explains why the
20 jointly possible multipliers for pattern 4 cannot all work on one
completion.

The [proof](../../lean/ClassicalSchur/UnitOrbit545.lean) first shows
that two proper images of the same word at distinct residues cannot
complete a common tracked pattern, even after separate colour
permutations. To see this, take one image as the source and multiply
by the quotient of the two residues. Fifteen pairs of fixed sites rule
out all returns to the same pattern except the identity and a possible
reversal for pattern 4. Each separating pair has equal pinned colours
on one side and different pinned colours on the other. The checked
refutation for pattern 4 at residue 545 rules out reversal when both
words are proper. For a tracked source, every proper image is tracked,
so distinct good residues give distinct partitions up to renaming.

With at least two proper images, at least one completes a pattern other
than pattern 4. Multiplication by its unit permutes the 144 residue
classes under consideration. Taking that image as the new source
preserves the number of proper images, and its row in the table bounds
the count by 12.

The pattern 4 witness at residue 85 in the
[count certificate](../../lean/ClassicalSchur/UnitFeasibleCert545.lean)
is itself proper. Its twelve good residues are

> 1, 61, 73, 85, 205, 319, 331, 349, 355, 421, 445, 493.

The theorem `goodUnits_twelve_attained` checks the pins and all twelve
images of this one word. The distinction between images is
`goodUnits_distinct`. These results leave the existence of proper words
outside the 23 families open.

## How the membership proof works

**PROVEN (Lean).** After normalizing the source colours it suffices to
handle each source pattern and each unit residue. The
[checker](../../lean/ClassicalSchur/UnitImageCheck545.lean) computes the
144 units in increasing order. It requires one tree per unit and rejects
missing or surplus trees. The [certificate](../../lean/ClassicalSchur/UnitImageCert545.lean)
contains one such row for each of the 23 patterns. The kernel checks
every row and the final proof consumes all rows.

A bit at 6j + d means the source site j is known to have colour d.
A branch at image site i tries all six colours at source site
u·i mod 546. Along the branch selected by the actual word, all marked
bits remain true. There are two kinds of leaves.

- A clash gives positive a and b with a + b ≤ 545. All three image sites
  a, b, a + b have the same known colour. This contradicts properness
  of the image and includes the case a = b.
- A target gives a pattern index and a permutation from its labels to
  actual colours. The checker verifies the permutation and every pin.
  The inverse permutation normalizes the image.

The destination is chosen along the path of the actual word. The proof
does not require a single destination for every completion of a given
source pattern and unit.

## Reproduction

The [generator](unit_images.py) reads the public Lean patterns and
cross-checks their order and contents against the 3,072 products.
It propagates singleton choices using sums, positive differences and
exact halves. When needed, it tries one further site and propagates
each choice. A backward pass drops unused splits. The Lean proof uses
the resulting trees and explicit witness words.

From the repository root, check both tracked files byte for byte with

```sh
uv run --no-project python -I -B research/edit-bound-545/unit_images.py
```

Use `--output-dir DIR` to write both candidates in an existing directory.
The default Lean build imports `ClassicalSchur.UnitImages545`,
`ClassicalSchur.UnitFeasibility545` and `ClassicalSchur.UnitOrbit545`.
The proofs use only the standard axioms.
