# At least four mixed pairs at 546

Let `w` be a six-colouring of the integers from 1 through 546. Assume that `x`, `y` and `x + y` are never all the same colour when `x + y ≤ 546`. The summands may coincide. Then at least four of the pairs `{x,546−x}` with `1 ≤ x ≤ 272` have different colours.

This is a formal proof of the four-pair conclusion studied by [McKenna in the upstream project](https://github.com/mysticflounder/schur-numbers-research/tree/a3abd5ab5819bc6da4421332e791270375c9168b/research/five-split-strengthening). The new part is a direct argument about vertex neighbourhoods. It does not require enumerating the exact triangle cores of a whole colouring.

## Reproduce the proof

From the repository root, with Lean 4.37.0 installed, run

```sh
research/four-mixed-pairs/check.sh
research/four-mixed-pairs/check.sh --replay
```

The script copies the 21 required Lean modules to a temporary Lake project that uses only the standard library. The [audit](Audit.lean) checks both theorem statements and their dependencies. It includes an example with the full colouring constraint and the explicit filter on the 272 pairs. The optional replay runs `leanchecker` and `leanchecker-paranoid` and checks the two exported theorems with Nanoda. The [configuration](nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

## 1. Project the word onto a circle

Assume at most three mixed pairs. The pair `{182,364}` is mixed because `182 + 182 = 364`. Enlarge the set of mixed labels, if necessary, to `{182,a,b}` with three distinct members in 1 through 272. Including extra matched labels only weakens the constraints below.

At each unsigned distance `r` from 1 through 273, choose the site `r` unless it has the colour of 546. In that case choose `546−r`. The chosen colour differs from the colour of 546, since two complementary sites of that colour would sum to 546. The midpoint works by the same argument with equal summands.

Give an edge of the circle `ℤ/546ℤ` the chosen colour at its unsigned distance. Write `c(d)` for the edge colour at directed step `d`. We have `c(d) = c(−d)` and only five colours. For a colour `i`, let `P` consist of the chosen **directed** sites among the three padded labels with colour `i`. Write `±P` for the steps in `P` together with their negatives.

We use the upstream [greedy endpoint theorem](../../lean/ClassicalSchur/GreedyEndpoint546.lean). If `d` is outside `{0,182,364}`, then `d, d+182, d−182` cannot all have colour `c(182)`. Otherwise there are already at least four mixed pairs. This rule also covers the coset containing the midpoint.

## 2. A link has only three kinds of edges

The link of colour `i` at zero has a vertex for every nonzero step of that colour. Two such vertices are adjacent if their difference also has colour `i`. It suffices to study the link at zero because translation preserves edge colours.

Take the three clockwise gaps `r,s,t` of a monochromatic triangle. They are positive and sum to 546. At each gap at least one of the gap and its complement has the triangle colour in the word. If both do not have it, the selected site belongs to `P`.

* If all three gaps have the triangle colour in the word, the complement of each is the sum of the other two and has a different colour. All three gaps belong to `P`.
* Otherwise, suppose `r` lacks that colour. Its complement `s+t` has it, so at least one of `s,t` also lacks it. The complements of two gaps belong to `P`.

Thus two occurrences agree in direction, including when the two labels coincide. For `u,v ∈ P` the only possible link edges, up to reversing their endpoints, are

```text
{u, −v}      {u, u+v}      {−u, −u−v}.
```

The sum `t = u+v` must be nonzero and have colour `i`. If `t ∉ ±P`, then `2t ∉ ±P`. Otherwise the triangle on `0,t,−t` would contain two ordinary occurrences. Also discard `t` if it would complete the forbidden coset of `182` described above. These two tests only discard impossible edges. Additional allowed edges make our upper bounds weaker and are safe.

See [ThreeSplitProjection](../../lean/ClassicalSchur/ThreeSplitProjection.lean), [ThreeSplitFrame](../../lean/ClassicalSchur/ThreeSplitFrame.lean) and [ThreeSplitLink](../../lean/ClassicalSchur/ThreeSplitLink.lean).

## 3. Two parts, three parts and a small exceptional relation

Call a colour clean when it has no exceptional step. Its monochromatic cliques have size at most two. In a clique using only red and a clean blue, each independent part of the red link contains at most two neighbours of any vertex. All its internal edges would have to be blue. In an all-red clique such a part contains at most one neighbour.

The natural first part of the red link is the set of steps and the negatives of their possible pair sums. Put everything else in the second part. The three edge forms above show that this works whenever no pair sum equals a step and no two pair sums are opposite.

We can change all signs simultaneously to put the compulsory step at `q = 182`. The link calculation uses this symmetry after the projection. It never assumes that multiplication by a unit preserves the original endpoint selection rule.

With three exceptional labels the only failures of the natural partition come from a relation with three or four terms. Up to interchanging the directed steps `a,b`, the possibilities for `b` are

```text
91,   2a,   q+a,   q−a,   −3a,   273−a,   −q−2a       (mod 546).
```

[ThreeSplitRelations](../../lean/ClassicalSchur/ThreeSplitRelations.lean) proves completeness of this list. It may include extra cases. The two steps different from `q` remain distinct up to sign and avoid `0,182,273,364`.

Because `546 = 6 × 7 × 13`, a unit can preserve the residue of `a` modulo 6 and send each nonzero component modulo 7 and 13 to 1. This leaves just twenty representatives. [ThreeSplitUnits](../../lean/ClassicalSchur/ThreeSplitUnits.lean) supplies the multipliers and checks their inverses. [ThreeSplitCases](../../lean/ClassicalSchur/ThreeSplitCases.lean) checks the proposed partitions for each relation. It also checks a block containing just the two variable steps, without assuming that the colour of 182 belongs to that block.

For one variable step, or for `q` together with one variable step, the link is bipartite. This gives a monochromatic bound of three and, against a clean colour, a two-colour bound of `1 + 2·2 + 3 = 8`. For a block of two variable steps or the whole support, a deletion of at most two vertices makes the link bipartite, apart from the exceptional relation handled below.

If the deletion bound two is used, an all-red clique has at most `1 + 2 + 2 = 5` vertices. Equality requires both deleted offsets at every vertex. A finite vertex set `X` closed under translation by a nonzero `d` satisfies

```text
|X| · d = 0   (mod 546).
```

Indeed, the translation permutes `X`, so summing the translated vertices gives this identity. Since 5 is coprime to 546, equality is impossible. The monochromatic bound is four. Against clean blue, blue neighbours form a red clique, giving at most `1 + 2 + 4 + 4 = 11` vertices. Equality would again force translation closure, and 11 is coprime to 546. The two-colour bound is ten.

## 4. The exceptional eleven-point case

When `q + 2a + b = 0` the certificate can use the three independent parts `P`, `−P` and the remainder of the link. The same bounds before sharpening are now `1 + 3 = 4` and `1 + 3·2 + 4 = 11`. At size eleven every vertex sees exactly two neighbours in `P` and exactly two in `−P`.

Choose an origin in the eleven-point set whose forward `q`-step is absent. Such an origin exists by the translation identity. Start with the origin and consider the two lists of three translates from every included vertex. Each list must have exactly one absent member.

* If a list has no missing member, the branch fails.
* If at least two are missing, branch on the unique point that stays absent and add the others.
* If all lists already have exactly one absent member, the included subset is closed inside any completion. A nonempty remainder must contain at least five points because each outside vertex has four distinct neighbours outside the subset.
* Reject a branch containing the forbidden point `q` or more than eleven points.

Every accepting branch of the checker means a verified contradiction. Exhausting its fuel produces no certificate. Of the twenty representatives, two yield an invalid `b`. The checks for the others finish at depth at most twelve. [ThreeSplitWalk](../../lean/ClassicalSchur/ThreeSplitWalk.lean) proves the search sound and [ThreeSplitWalkCert](../../lean/ClassicalSchur/ThreeSplitWalkCert.lean) runs it in the Lean kernel.

## 5. Count all five colours

For a palette `A` write `B(A)` for the upper bound on the number of vertices in a clique whose edges use only colours in `A`. For each colour `i` let `Dᵢ` be offsets meeting every edge of its link. Removing their translates from the `i`-neighbours leaves a clique on the other colours. We obtain

```text
B(A) ≤ 1 + Σᵢ ( |Dᵢ| + B(A without i) ).
```

The ordinary deletion list is `±P`. If the only exceptional step of a colour is `182`, the only link edge is between `182` and `364`, and deleting just `182` suffices. At equality every listed offset must occur at every vertex. Whenever the translation identity fails for even one of them we lower the bound by one. Two distinct variable steps cannot both have order six, since the only such steps are `91` and `455`, which are opposite.

| Exceptional steps of a colour | Deletions | Monochromatic bound | Additional bound with a clean colour |
| --- | ---: | ---: | ---: |
| None | 0 | 2 | |
| 182 only | 1 | 3 | |
| One other step | 2 | 3 | |
| 182 and one other | 4 | 3 | 8 |
| Both other steps | 4 | 4 | |
| All three | 6 | 4 | 10 |

The recurrence and the equality test are proved in [ThreeSplitDegree](../../lean/ClassicalSchur/ThreeSplitDegree.lean), [ThreeSplitParts](../../lean/ClassicalSchur/ThreeSplitParts.lean), [ThreeSplitPalette](../../lean/ClassicalSchur/ThreeSplitPalette.lean) and [ThreeSplitProfiles](../../lean/ClassicalSchur/ThreeSplitProfiles.lean). [ThreeSplitBlocks](../../lean/ClassicalSchur/ThreeSplitBlocks.lean) supplies those hypotheses from the actual word.

| Distribution of the three labels | Upper bound on the full clique |
| --- | ---: |
| All three together | 531 |
| Variable steps together, 182 separate | 538 |
| 182 together with one variable step | 537 |
| Three distinct colours | 525 |

Each bound is strictly below 546. The entire cycle would be a clique on these five colours, a contradiction. [ThreeSplitFour](../../lean/ClassicalSchur/ThreeSplitFour.lean) concludes the proof for both functions and finite words.

## Scope

The contradiction assumes at most three mixed pairs. A word with four or more mixed pairs is outside this argument. No numerical five-colour Schur bound, Ramsey bound or imported graph-search result occurs among the hypotheses of either final theorem.
