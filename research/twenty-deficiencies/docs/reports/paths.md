# A two-edge path is determined by its endpoints

Suppose a proper six-colouring through 546 has at most eight deficient labels in 1 through 90. Let A and B be good residue classes of distinct colours, including 91 if it is good. If $X=A\cap(B-s)$ has size at least 12, then

* **at least 26 unordered pairs in X have deficient difference**, and
* **one such difference has at least four directed starts in X**.

The first statement also holds without the bound on the number of deficiencies. Both statements hold for any X whose lifted differences avoid two distinct colours. They do not settle the [question about eleven](https://github.com/mysticflounder/schur-numbers-research/blob/a3abd5ab5819bc6da4421332e791270375c9168b/research/obstruction-closure-matrix/README.md#restrictions-across-rows).

[Paths.intersection](../../lean/Residues/Paths.lean) proves the word-level result in Lean. [AuditPaths](../../lean/AuditPaths.lean) spells out both conclusions. Run `./scripts/check_paths.sh --replay` with Lean 4.37.0. All nine axiom checks and both Lean replays passed. Nanoda checked 3,030 declarations. No external graph bound, catalogue or Schur input is needed.

## The path count

Write $n=|X|$. As in [the one-vertex count](neighbours.md), an edge between two distinct points of X has good difference in one of two remaining colours, or has deficient difference. Call the two good colours red and blue. At a point x let $r_x,b_x$ be the numbers of red and blue neighbours. Each is at most four.

Fix ordered endpoints y and z. Consider a red edge from y to x followed by a blue edge from x to z. Two possible middle points would give a nonzero difference **in all four difference sets**. Indeed their difference occurs between points of X, between red neighbours of y and between blue neighbours of z. Its six lifted vertices would have only two edge colours, impossible. A path back to the same endpoint would require a difference good in both colours. Consequently

$$
\sum_{x\in X} r_x b_x \le n(n-1).
$$

Since $(4-r_x)(4-b_x)\ge0$, we have $4(r_x+b_x)\le16+r_x b_x$. If M counts **directed** edges of deficient difference, summing now gives

$$
4M\ge n(3n-19).
$$

At $n=12$ this gives $M\ge51$. Negation preserves deficiency, so edges come in opposite pairs and $M\ge52$. This means at least 26 of the 66 unordered pairs. There are at most 17 nonzero deficient directions, including 91. With only three starts in each direction one could account for at most 51 directed edges. This proves the four-start claim. The [disjoint-edge lemma](neighbours.md) gives a parallelogram even when some starts are endpoints of other edges.

## Two uses in a search

A necessary condition on any 12 points with difference counts $r_X(d)$ is that the eight largest counts for $1\le d\le90$, plus $r_X(91)/2$, sum to at least 26. Omit the last term if 91 is known to be good. This cheap test needs no knowledge of which labels are deficient. Once a label is known to be good, drop it from the list.

For each x the red neighbours have at most $n-1$ blue continuations in total, with equal endpoints forbidden. If there are four red neighbours and $n=12$, their blue degrees sum to at most 11. This is a useful local restriction alongside the global bound. Apply both colour orders.
