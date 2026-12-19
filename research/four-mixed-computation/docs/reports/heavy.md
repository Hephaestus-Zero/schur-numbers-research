# A colour selected three times forces an odd cycle

Consider a proper six-colouring through 546 with exactly four mixed pairs. At every unsigned distance choose either endpoint whose colour differs from the colour at 546. Make the corresponding five-coloured cyclic graph. **If three or four mixed labels select the same colour, its link at zero cannot be bipartite.** In particular, the conclusion survives any change of endpoint that still satisfies these assumptions.

The link of red has as vertices the nonzero red steps, with an edge between different steps when their difference is red. The result only concerns the colour selected by at least three mixed labels. It does not constrain the links of the other colours in the same way.

Run `./scripts/check_heavy.sh --replay` with Lean 4.37.0. The [audit](../../lean/AuditHeavy.lean) states the word-level claim with the actual choices of endpoints. [Three.heavy_selection](../../lean/Coupled/Heavy.lean) and the audit use only `propext`, `Classical.choice` and `Quot.sound`. Both Lean replays and Nanoda passed. The Nanoda export checked 4,489 declarations. No numerical Schur or Ramsey hypothesis is used.

## Two independent parts

Call the repeated colour red. An edge of the red link has at least one endpoint equal, up to sign, to a mixed red label. Thus the two signs of all the red mixed labels cover the link. This applies to any choice of available endpoints, by [covers_of_available](../../lean/ClassicalSchur/ThreeSplitCore.lean) and [touches](../../lean/Coupled/Distinct.lean).

Assume the link is bipartite. In a clique using red and a palette B, look at the red neighbours of an arbitrary vertex. Each of the two parts uses only B internally. If B-cliques have size at most `k`, this gives at most `2k` red neighbours. A cover of size `t` separately gives at most `k + t`. Hence the red clique bound is three, and against a triangle-free colour the pair bound is eight. In the red and blue pair, when only one mixed label selects blue, the blue clique bound is three. The red degree is then at most `2 min(k, 3) ≤ k + 3`.

[Three](../../lean/Coupled/Three.lean) combines these inequalities with the smaller-palette bounds. Here `q = 182` necessarily labels a mixed pair since `q + q = 364`.

| Mixed labels selecting red | Treatment of the remaining label | Bound for the full clique |
| --- | --- | ---: |
| All four | Four triangle-free colours | 534 |
| The three away from q | The single step of order three | 543 |
| q and two others, with a five-point cover | The remaining single step | 544 |
| q and two others, with the tests below | The remaining single step | 536 |

## Three differences for the last case

Suppose the red mixed labels are `q,x,y` and removing `q` from the signed six-point cover leaves an uncovered link edge. This edge runs from `q` to a vertex outside the five remaining positions. Translating the corresponding triangle to another of its vertices forces its third step to be a signed copy of `x` or `y`. Up to exchanging their names there is a link edge from `q` to a signed copy of `x`.

The steps `q` and `−q` are adjacent. Negating the preceding edge gives an edge from `−q` to the other sign of `x`. In a bipartition the signs of `x` are therefore on opposite sides. Choose the sign of `x` on the side of `q`. If a sign of `y` is on this side, use it. Otherwise both signs of `y` are on the opposite side, so use the three vertices there and negate all of them. In either case we obtain signed representatives `q,u,v` with all three pairwise differences nonred. [ThirdCentral](../../lean/Coupled/ThirdCentral.lean) proves this choice.

In each palette, test availability of the three difference colours. With no test available at most one of the three vertices and one of their three negatives can occur. If at least one test is missing, at most two on each side can occur. Otherwise allow all six. [ThreeMarks](../../lean/Coupled/ThreeMarks.lean) justifies the deletion bounds 2, 4 and 6. There is one further target for the remaining single step. All 256 assignments of the four targets give a full bound at most 536. Each row of the table contradicts 546.

## Use in a search

The theorem permits discarding bipartite links before any expensive graph computation. It is also safe to discard a bipartite supergraph of the true red link. When the red link is nonbipartite, this argument alone gives no exclusion. It remains necessary to check the other candidates.
