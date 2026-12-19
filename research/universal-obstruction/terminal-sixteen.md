# Sixteen splits when the terminal colour occurs twice

**PROVEN (Lean), conditional on S(5) ≤ 160 and R₄(3) ≤ 60.**
Let w be a proper six-colouring of 1 through 546, including the
restriction on doubled summands. Suppose L = w(546) occurs only at x
and 546. Then at least 16 of the pairs (i, 546−i), for 1 ≤ i ≤ 272,
have different colours. The [seventeen-split proof](terminal-seventeen.md)
rules out equality under the same assumptions.

The [Lean proof](../../lean/ClassicalSchur/SparseTerminalSixteen.lean)
uses S(5) ≤ 160 only to get 6 ∣ x. Indeed, L must appear among the
first 161 multiples of each of 1, 2 and 3. All three progressions end
below 546, so each contains x. The theorem `sixteen_le_splits_of_six_dvd`
takes the divisibility hypothesis directly. In both statements
[R₄(3) ≤ 60](https://github.com/milostatarevic/r3333-upper-bound)
is an explicit input.

## Two selections of neighbours

For d ≠ L let D be its sites below 546. We show

    |D| + |D ∩ [1,6]| ≤ 118.

At a vertex t in [0,545] consider the signed offsets z such that t + z
is in [0,545] and |z| belongs to D. Any selection of these offsets with
no two at distance x has at most 59 members. To see this, colour each
edge by the colour of the absolute difference of its endpoints.
Properness excludes d, since one of the two absolute offsets and the
edge length sums to the other absolute offset, or the absolute offsets
sum to the edge length. The edge length cannot have colour L either.
Thus four colours suffice, and a monochromatic triangle would give a
monochromatic sum. This is the
[neighbour bound](../../lean/ClassicalSchur/SparseTerminalRuns.lean)
`independent_neighbours_card_le`.

Partition the integers into two sets A and B so that adding x exchanges
the sets, 540 through 545 belong to A, and −6 through −1 belong to B.

* If x has remainder 6 modulo 12, put z in A when its remainder modulo
  12 is less than 6.
* If 12 divides x, set a = 540 when z has remainder less than 6 modulo
  12 and a = 0 otherwise. Put z in A when ⌊(z−a)/x⌋ is even. Adding x
  preserves a and increases the quotient by one.

Use D ∩ A at t = 0. At t = 6 use D ∩ B together with −i for every
i ∈ D ∩ [1,6]. These selections are legal by the endpoint conditions.
They count each site once and the first six sites of colour d a second
time. Each selection has size at most 59, giving the displayed bound.

## The extra split at 3

Let c = w(546−x), which differs from L. Write C for its sites below
546 and P for the sites through 6 outside both c and L. Summing the
bound over the other four colours gives

    544 − |C| + |P| ≤ 4 · 118,    so    |C| ≥ 72 + |P|.

The [reserved split lemma](../../lean/ClassicalSchur/SparseTerminalRuns.lean)
`exists_reserved_splits` supplies at least |C| − 59 distinct split labels.
Each comes from a site u > x of colour c and has label min(u, 546−u).

Suppose there are at most 15 splits. Then |P| ≤ 2. At least two of
1, 2, 4 and 5 avoid c. If 2 has colour c, doubling excludes 1 and 4.
Otherwise 2 avoids c and 1 + 4 = 5 excludes at least one more. All four
sites precede x, so the two sites avoiding c exhaust P.

Consequently 3 has colour c. Since 3 + 3 = 6, site 6 must have colour L,
forcing x = 6. The count now gives |C| ≥ 74 and all 15 split labels are
reserved. But 540 and 3 both have colour c, so 543 does not. Thus 3 is
a split label. Its only possible reserved site above x is 543, a
contradiction.
