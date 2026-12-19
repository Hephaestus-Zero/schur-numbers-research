# A repeated colour away from 182

Assume a proper six-colouring of 1 through 546 with exactly four unequal complementary pairs. At each label take the low colour unless it equals the colour of 546, in which case take the high colour. **Two of the three labels other than 182 have the same selected colour.** This uses no numerical Schur or Ramsey assumption. It does not rule out four mixed pairs.

Run `./scripts/check_off_centre.sh --replay` in the root with Lean 4.37.0. [AuditOffCentre](../../lean/AuditOffCentre.lean) gives the exact word-level statement, including repeated summands and every boundary. The main theorem is [off_centre_greedy](../../lean/Coupled/OffCentre.lean). The six axiom checks show only `propext`, `Classical.choice` and `Quot.sound`. Both Lean replays and Nanoda passed. The latter checked 4,435 declarations.

## The one new case

The [first counting argument](targets.md) already forces some repeat. If the three other labels have distinct colours, one has the same colour as `q = 182`. Call that colour red. Write `x` for one of the two orientations of the other red label. Two colours each have one mixed label and the other two colours have none.

We can choose the sign of `x` so that `q − x` is not red. Otherwise both it and `q + x` would be red. The greedy projection lemma `mixed_of_orbit` would then make every representative in this orbit a mixed label. They cannot all be the one available noncentral red label. [Place](../../lean/Coupled/Place.lean) proves the sign choice before renaming colours.

## Eight offsets and three tests

Translate a vertex to zero. At least two edges of a red triangle must have step in `{±q, ±x}`. The sign choice rules out the remaining step `±(q − x)`. All link edges therefore have endpoints in the following ordered list.

```text
q, −q, x, −x, 2x, −2x, q+x, −(q+x)
```

[Offsets](../../lean/Coupled/Offsets.lean) verifies the list for every possible step. When `x = 455` only the first four positions are needed. On these eight positions there are at most ten possible red edges. [Eight](../../lean/Coupled/Eight.lean) gives the full edge list.

In a clique on colours A, record which of the three other colours at `q−x`, `q+2x` and `3x` are allowed. Denote the answers by a, b and g. If the step is red, use an arbitrary other colour as a substitute. This is safe because a pair of present positions that requires a test has a nonred difference, by [Joined](../../lean/Coupled/Joined.lean). Overestimating availability only weakens the obstruction.

| Available tests | Upper bound for the number of red neighbours to delete |
|---|---:|
| None | 1 |
| Both a and b and also g | 4 |
| Both a and b without g | 3 |
| Every other nonempty choice | 2 |

The check considers all 256 subsets of positions. For each it covers the induced red edges. With no tests available every vertex is in at most one red triangle. With only g available a cost of two requires the offset `x` to be present.

## Using the same colours in every smaller clique

For a palette A, let `B(A)` bound the size of any clique using colours from A. At any vertex the degree in colour i is at most the number of deletions for i plus `B(A ∖ {i})`. Once all link edges have been covered, only the remaining colours occur among the remaining neighbours.

Add the bounds and one. If equality requires an odd regular degree on an odd number of vertices, subtract one. If equality forces the same translate `d` at every point, the size n satisfies `nd = 0` modulo 546. For a nonzero step other than 182, 273 or 364, this requires n to be divisible by 6, 7 or 13. With two colours the argument also uses the bound of six for disjoint monochromatic triangles, and the link partition bound of eight against a triangle-free colour. [Growth](../../lean/Coupled/Growth.lean), [Palette](../../lean/Coupled/Palette.lean) and [Specs](../../lean/Coupled/Specs.lean) justify these rules.

There are five target colours. Red has three tests and each single label has the test at three times its step. A target has four options distinct from its source. [Compute](../../lean/Coupled/Compute.lean) checks all 1,024 assignments by kernel reduction. The full clique has at most **542** vertices. It would have to contain all 546 elements of the group.

The remaining task is to handle a repeat away from 182. The proof does not assert the conclusion for every alternative choice of endpoints.
