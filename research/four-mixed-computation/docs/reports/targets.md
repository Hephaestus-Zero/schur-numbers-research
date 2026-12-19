# Four mixed pairs cannot all select different colours

A mixed pair has label `d` when positions `d` and `546−d` differ, for `1 ≤ d ≤ 272`. Suppose a proper six-colouring through 546 has exactly four mixed pairs. From each complementary pair choose either endpoint whose colour differs from that of 546. **Some two of the four mixed pairs must choose the same colour.** This holds for every choice, even when both endpoints are eligible.

[The theorem](../../lean/Coupled/Distinct.lean) needs no Schur or Ramsey hypothesis. It does not rule out a selection using at most three colours. Run `./scripts/check_coupled.sh --replay` with Lean 4.37.0 for the [raw statement and axiom audit](../../lean/AuditCoupled.lean), the two Lean replays and the [Nanoda export](../../tests/nanoda-coupled.json). Nanoda checked 3,057 declarations.

## One colour constrains several palettes

Assume that all four choices are different. Use the usual five-colour projection of differences on the cycle. A triangle with two matched labels cannot be monochromatic. For a colour chosen at exactly one mixed label `d`, every monochromatic triangle in that colour therefore uses `d` at least twice. Call the colour marked. The fifth colour has no such triangle.

At a point, the edges between its neighbours of a marked colour that have that same colour can only form part of the path

```text
−2d — −d — d — 2d.
```

Indeed each edge meets a step `±d`. If its other endpoint lies outside `±d`, translating the triangle to that endpoint shows that the remaining difference is also `±d`. For `d = 182` the path reduces to one edge.

If two distinct edges of the path occur, two of their endpoints are at difference `3d`. For `d ≠ 182` this is nonzero and has another colour. Otherwise the triangle with steps `d, 2d, 3d` has only one occurrence of `d`. Call the colour at `3d` the target. We count an arrow only when the target is distinct and both colours are in the palette. The same target must work for all palettes containing the given colour. See [Target](../../lean/Coupled/Target.lean).

In a clique using a palette, count the neighbours of one colour at a vertex. Deleting the neighbours at `±d` leaves a clique on the other colours. If the arrow is absent, the triangles of this colour inside the clique are vertex-disjoint. Only one deletion is needed. For an unmarked colour no deletion is needed. A monochromatic clique has size at most three. Size four would require both offsets at every vertex, hence `4d = 0` modulo 546, impossible in the label range.

## Two colours

For a fixed palette let `b` count marked colours and `e` count arrows within it.

* If `e = 0`, four neighbours of one colour would have at most one edge of that colour between them. This forces two intersecting triangles of the other colour. Hence both degrees are at most three. A seven-vertex clique would be regular of degree three in either colour, impossible by parity. See [Disjoint](../../lean/Coupled/Disjoint.lean).
* With one arrow, the two degrees are at most four and five. Equality at ten vertices would require the two deletion offsets of the source colour at every vertex. This forces `10d = 0` modulo 546, also impossible.
* With two arrows both degrees are at most five. The resulting bound of eleven may be rounded up to twelve.

Thus `6 + 3e` works in all cases. See [Pair](../../lean/Coupled/Pair.lean).

## Sum before taking maxima

In a palette of `k` colours the bound is one plus the sum of the bounds after removing each colour, plus `b + e` for the deletions. Each marked colour occurs in `k−1` smaller palettes. An arrow occurs in exactly `k−2` because both its endpoints must remain.

| Colours | Upper bound |
|---:|---:|
| 2 | 6 + 3e |
| 3 | 19 + b + 4e |
| 4 | 77 + 4b + 9e |
| 5 | 386 + 17b + 28e |

This is the [budget calculation](../../lean/Coupled/Budget.lean). The compulsory mixed label 182 gives no arrow, so `b ≤ 4` and `e ≤ 3`. The full five-colour clique has size at most **538**, contradicting the 546 points of the cycle.

## What to try next

For a colour with two chosen directed steps `a,b`, consider the colour of `a−b`. If that colour is absent from a palette, at most one of `a,b` and at most one of `−a,−b` can occur among any vertex's neighbours. This saves two of the four deletions. If that difference has the source colour, isolate the cases `b = 2a` or `a = 2b` modulo 546 before applying the saving. The endpoint argument for these exceptional relations depends on the order in the original word.
