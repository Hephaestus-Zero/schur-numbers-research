# Every large intersection contains two parallel edges

Let $w$ be a proper six-colouring through 546, including doubled summands. Let $A$ and $B$ be [good residue classes](residues.md) of distinct colours. Suppose **at most eight labels from 1 through 90 are deficient**. For any shift $s$ take $X=A\cap(B-s)$.

**If $|X|\ge12$, some nonzero deficient difference $d$ has at least three starts in X. Two starts give disjoint edges.** Thus X contains four distinct points
$$x,\quad x+d,\quad y,\quad y+d.$$

The difference 91 is allowed here. It is counted only once among possible directions, and both orientations of any edge of length 91 count as starts. This makes the disjoint-edge conclusion important. The shift s is completely arbitrary. Both cases for the final colour are covered.

[Neighbours.parallelogram](../../lean/Residues/Neighbours.lean) proves this from the word, without an external census, Schur or Ramsey bound. [AuditNeighbours](../../lean/AuditNeighbours.lean) restates the result. Run `./scripts/check_neighbours.sh --replay` with Lean 4.37.0. The eight axiom checks, leanchecker, leanchecker-paranoid and Nanoda passed. The last checked 2,985 declarations.

[The two-edge argument](paths.md) improves this to at least four starts and 26 unordered deficient edges on twelve points. The single-vertex bound below remains useful at each anchor.

## Count at one point

In fact X can be **any** set whose lifted differences avoid two distinct colours a and b. If X is nonempty, neither a nor b is either colour at 182 and 364, since zero is a difference. Those two colours are distinct by doubling.

Fix $x\in X$. If $y-x$ is good, its colour cannot be a or b. It also cannot be either colour at 182 and 364. Only two colours remain. For either such colour c, the points in $(X-x)\cap C$ have all their lifted differences avoiding a, b and c. The [window argument](residues.md) gives at most four points. Hence at most eight neighbours have good difference from x.

Let H be the set of **nonzero** residues with no good colour. For every $x\in X$ we therefore have
$$|(X-x)\cap H|\ge |X|-9.$$

## Count the starts

Write $r_X(d)=|\{x\in X:x+d\in X\}|$ and let h be the number of deficient labels from 1 through 90. Opposite signs have the same status. The direction 91 adds at most one, so $|H|\le 2h+1$. Double counting gives

$$
|X|(|X|-9) \le \sum_{d\in H} r_X(d) \le (2h+1)\max_{d\in H} r_X(d).
$$

If $h\le8$ and $|X|\ge12$, the lower bound is at least 36. Having at most two starts in each direction would give at most 34. For 13, 14 and 15 points this argument forces a direction with at least 4, 5 and 6 starts respectively.

If all pairs of three starts gave intersecting edges, the starts would form a 3-cycle of translation by d. The group of order 182 has no nonzero element of order three. This proves the disjoint-edge claim.

## How to use the result

In a projected search start with the repeated deficient direction. Up to a unit the possible nonzero directions are $1,2,7,13,14,26,91$. For 91 branch on two full opposite pairs. Otherwise choose three starts, allowing a start to coincide with the end of another edge. Keep the sum-free constraints on both $\pm X$ and $\pm(X+s)$ in the original coordinates. Arbitrary translation of the drawing of the four points does not translate these two conditions.

For 12 chosen points, every point must have at least three neighbours at deficient differences. The remaining edges have two possible good colours. No pair of vertices can have a common neighbour in each of the two colours. Such an edge difference would lie in all four difference sets, which is impossible. This test also works across distinct pairs of the same difference. These conditions are necessary. They do not by themselves prove the bound of eleven.
