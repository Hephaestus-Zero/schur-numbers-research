# Switching one endpoint in the subgroup of order seven

Let `w` be a proper six-colouring through 546. A sum `x + y = z` with all three positions the same colour is forbidden, including `x = y`. Write `L = w(546)`. At a distance `a`, select `w(a)` unless it is L, in which case select `w(546 − a)`. A label is mixed when the two colours differ.

**If at most four labels are mixed, the selected colours of 78, 156 and 234 cannot all agree.** The [word theorem](../../lean/Coupled/Multiples.lean) uses neither a numerical Schur bound nor an external graph computation. [AuditEndpoints](../../lean/AuditEndpoints.lean) states it with the original sum condition and the explicit filter on labels 1 through 272. Run `./scripts/check_endpoints.sh --replay` with Lean 4.37.0.

## The forced switch works at any length 7d

Suppose the choices at d, 2d and 3d through 7d are all red. In this paragraph write j for position jd and L for the last colour. If 1 is L, then 6 is red and 2 is not L, so 2 is red. Either 3 or 4 is red. Both alternatives contradict the colour of 6 by `3+3` or `2+4`. Hence 1 is red, 2 is L and 5 is red. Then `1+4=5` forces 4 to be nonred, so 3 is red. Finally `3+3=6` excludes red at 6, and `2+2=4` excludes L at 4.

| Position in units of d | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Forced information | red | L | red | neither red nor L | red | nonred | L |

This is [order_seven](../../lean/Coupled/Endpoints.lean). Thus all three labels are mixed and one may replace the selection at 3d by the colour at 4d. More generally, `holes` says that the unselected positions of the mixed pairs are sum-free or some pair admits a change to a different nonterminal colour. Indeed every unselected position must have the last colour if no change is possible.

## At d = 78 there is no room for another exception

Since `182+182=364`, the four mixed labels now have to be precisely 78, 156, 182 and 234. Switch from 234 to 312. Every selected colour still differs from L. Project to the five-coloured cyclic graph, colouring an edge of unsigned distance a by the selected colour at a. At least two edge occurrences in every monochromatic triangle have mixed labels, by [covers_of_available](../../lean/ClassicalSchur/ThreeSplitCore.lean).

**If 182 is nonred**, every red triangle has at least two occurrences of 78 or 156. A pair 78,156 forces its third label to be 78 or 234, and a pair 156,156 forces 234. The latter label is nonred. Thus 156 can be removed from the list of marks without losing the two-occurrence property. The [collision lemma](../../lean/Coupled/Distinct.lean) on 78,182,234 now forces 182 and 234 to select the same colour. Steps 52 and 130 cannot both have that colour since `52+130=182` and neither is marked. This supplies the sign choice for [the eight-offset bound](off-centre.md). Only 78 needs a singleton mark. The unused singleton slot in the bound can be occupied by any triangle-free colour, whose link has no edges. The bound is below 546.

**If 182 is red**, the actual red sites include 78, 390 and one of 182 and 364. Unmixed labels selected in red have both sites red. If 182 is the red site then `78+104=182`, `78+182=260` and `182+208=390` rule out labels 104, 260 and 208. If 364 is red then `78+364=442`, `78+286=364` and `364+26=390` rule out labels 104, 260 and 26. Together with the nonred 234, this leaves only the following possibilities for the red triangle steps. The last column is one side of a bipartition of the link on the signed steps.

| Possible unsigned red triangle steps | One side |
| --- | --- |
| 78, 156, 182, 26 | 78, 182, 390, 520 |
| 78, 156, 182, 208 | 156, 182, 208, 468 |

[NoSeven](../../lean/Coupled/NoSeven.lean) checks both lists, including repeated triangle labels, by arithmetic and kernel reduction. Either partition contradicts [the odd cycle required for three red marks](heavy.md).

## Why this removes a graph search exception

The six nonzero multiples of 78 form the nonzero part of the unique subgroup of order seven. Multiplying by a unit permutes these six elements. A cyclic graph with the three unsigned steps in a single red core therefore identifies the same three labels in the original word. When their selections are still greedy, the theorem applies even if the choice at 182 was changed. No ordering of a transformed word is assumed.

The result excludes this configuration in a proper word. A graph problem on these distances alone can forget the colour at 312 and need not have the same answer.
