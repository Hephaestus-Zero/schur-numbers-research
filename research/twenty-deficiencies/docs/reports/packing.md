# Complementary pairs of colours

Use the [matched residues](residues.md) of any proper six-colouring of 1 through 546. Let $A,B,C,D$ be the good residues in four distinct colours. For any shifts $u,v$ in the cycle of order 182 put

$$X=A\cap(B-u),\qquad Y=C\cap(D-v).$$

Then $|X||Y|\le180$. Equality requires $u=v=91$. In particular,

* $|X|\ge12$ forces $|Y|\le14$.
* $|X|\ge15$ forces $|Y|\le11$.

These statements hold simultaneously for all choices of the shifts. The two pairs must have no colour in common. They supply restrictions on the open [eleven-point question](https://github.com/mysticflounder/schur-numbers-research/blob/a3abd5ab5819bc6da4421332e791270375c9168b/research/obstruction-closure-matrix/README.md#restrictions-across-rows). They leave open whether every relevant intersection has size at most eleven.

[The proof in Lean](../../lean/Residues/Packing.lean) contains `Packing.capacity`, `Packing.twelve` and `Packing.fifteen`. [The audit](../../lean/AuditPacking.lean) gives a single statement with the raw word condition and distinct colours. Run `./scripts/check_packing.sh --replay`. No external catalogue is assumed.

## An injective difference map

If a set of residues avoids four colours on all its lifted differences, it has at most one point. Two points would give six lifts with two colours on the edges, hence a monochromatic triangle. The proof of `two_left` in [Lifts.lean](../../lean/Residues/Lifts.lean) uses the six-vertex bound from [Window.lean](../../lean/Residues/Window.lean).

Now $X\cap(Y-t)$ has differences in all four difference sets. Thus for each $t$ it has at most one point. Equivalently all $|X||Y|$ differences $y-x$ are distinct. Disjointness excludes the four shifts

$$0,\quad u,\quad -v,\quad u-v.$$

If either shift is zero the product vanishes. Otherwise 0 and $u$ are distinct. To have product 180, both remaining shifts must lie in this two-element set. Thus $-v=u$ and $u-v=0$, forcing $u=v=91$.

At 91 each intersection is invariant under negation. Neither 0 nor 91 can be in it, so its size is even. This rules out the only possible pair of sizes with both $|X|\ge12$ and $|Y|\ge15$, namely 12 and 15. Swap the two pairs for the other implication.

## A useful local form

Suppose a subgroup $H$ of size at most 15 lies in both $A-A$ and $B-B$. Let $U$ be the points of $C$ in one coset of $H$, and $V$ the points of $D$ in any other or the same coset. Each has size at most four by the three-colour window bound. The same injection puts all $|U||V|$ differences into a single coset of $H$. Hence $|U||V|\le |H|$ and **$|U|+|V|\le7$**. See `Packing.seven`. The cosets can be chosen independently, so the maxima of the two sizes also sum to at most seven.

## A periodic union

There is a further consequence in [Packing.periodic](../../lean/Residues/Packing.lean). Take two subsets U and V in one such coset, with U in C and V in D. Suppose their union is closed under a nonzero translation by s. Then one of the two subsets has at most one point. The order of s is arbitrary.

If s is a difference in U, it cannot be a difference in V, since a shared nonzero difference would occur in all four colours. Closure now gives $V+s\subseteq U$, making every difference of V a difference of U. Hence V has at most one member. If s is absent from the differences of U, then $U+s\subseteq V$ and U has at most one member. The same proof works whenever two colours are excluded on all lifted differences inside each subset, even without a subgroup.
