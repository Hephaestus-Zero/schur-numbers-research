# Seventeen splits when the terminal colour occurs twice

**PROVEN (Lean), conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** Let w be a
proper six-colouring of [1,546], with doubled summands allowed. Suppose
the only sites of colour L = w(546) are x and 546, with x < 546. Then
at least **17** pairs (i, 546−i), 1 ≤ i ≤ 272, have different colours.

The [direct theorem](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
`seventeen_le_splits_of_six_dvd` assumes 6 ∣ x and
[R₄(3) ≤ 60](https://github.com/milostatarevic/r3333-upper-bound).
The corollary `seventeen_le_splits` uses S(5) ≤ 160 only to
[derive 6 ∣ x](terminal-sixteen.md). The argument includes all possible earlier sites
x that divide 546 and needs no smaller Schur bounds.

## What equality at sixteen forces

Suppose at most sixteen pairs split. Let c = w(546−x), let C be the
sites of c below 546, and call the four colours outside {c,L} ordinary.
Write D for the sites of an ordinary colour d below 546, I(d) for their
number in [1,6], and p for the sum of the four I(d).

The [sixteen-split argument](terminal-sixteen.md) gives

    |D| + I(d) ≤ 118,      |C| ≥ 72 + p,      |U| ≥ |C| − 59.

Here the [reserved sites](../../lean/ClassicalSchur/SparseTerminalRuns.lean)
U ⊆ C are upper endpoints of disjoint step-x pairs. Each u ∈ U satisfies
u > x and u−x ∈ C ∖ U. They reserve distinct split labels min(u,546−u).

At least two sites in {1,2,4,5} are ordinary. At least one of 3 and 6 is
ordinary too, except when x = 6 and w(3) = c. In that exception, 540 and
3 have colour c, so 543 does not. Label 3 is a split whose c endpoint
lies below x and cannot be reserved. Write e = 1 in the exception and
e = 0 otherwise. Then

    16 ≥ |U| + e ≥ 13 + p + e ≥ 16.

[Equality](../../lean/ClassicalSchur/SparseTerminalSixteen.lean) gives
p = 3−e and |D| + I(d) = 118 for each ordinary colour. Every split has
a c endpoint in U or at the exceptional site 3.

## Choosing a colour with no pair summing to x

We want an ordinary d that avoids 273 and has no two sites adding to x,
including a site counted twice.

**When x = 6**, the sites 3 and 543 use at most one ordinary colour.
Choose d avoiding both and also 537 and 273. A pair 2,4 of colour d
would violate doubling. A pair 1,5 of colour d would use both ordinary
positions in {1,2,4,5}, forcing 2 and 4 both to have colour c. This
also violates doubling.

**When x > 6**, each ordinary colour satisfies a stronger
[signed-neighbour bound](../../lean/ClassicalSchur/SparseTerminalSigned.lean).
Let r(d) count the distinct residues modulo six among sites of d below x.
We claim

    |D| + r(d) ≤ 118.

Recall the [signed-neighbour estimate](terminal-sixteen.md#two-selections-of-neighbours).
At cut t the offsets z range from −t to 545−t and satisfy |z| ∈ D.
We may take both signs of a distance. A selection with no two offsets
at distance x has size at most 59. Properness excludes d from the edge
colours, and the distance condition excludes L. A larger selection
would give a monochromatic triangle in four colours.

Put q = ⌊546/x⌋. For each occupied residue choose a site j below x,
the largest if q is even and the smallest if q is odd. Partition D into
two parts A and B by alternating along each progression of step x.

* In a progression congruent to −j modulo x for a chosen j, put z in A
  when ⌊z/x⌋ is even. In particular x−j belongs to A if it has colour d.
* In each other progression put the site in (546−x,546) in A if present.
  There is at most one such site in that progression.

Every h ∈ D above 546−x belongs to A. To see the only possible conflict,
suppose h ≡ −j modulo x and ⌊h/x⌋ is odd. Then h+j is an even multiple
of x, hence divisible by 12 and different from 546. The reflection
k = 546−h lies in D since k < x cannot be a reserved c site. Also
k ≡ j modulo six. The quotient ⌊h/x⌋ is either q−1 or q. For even q
we get h+j < 546 and k > j. For odd q we get h+j > 546 and k < j.
Both contradict the choice of j.

Use A at cut 0, and B together with all the chosen −j at cut x−1.
No two selected offsets in either cut differ by x. Each selection has
size at most 59, proving the claim. Hence r(d) ≤ I(d).

If at least two ordinary colours have I(d) = 0, choose one avoiding 273.
It has no sites below x. Otherwise the four counts, summing to three,
are 1,1,1,0. Choose an ordinary colour avoiding 273, 3 and 6. If it
occurs below x, all its sites there lie in the residue of a single
position in {1,2,4,5}. Twice this residue is nonzero modulo six,
so no pair can sum to x.

## The midpoint contradiction

For this d put t = 5 when x = 6 and t = 6 otherwise. Exactly I(d) sites
of D lie in [1,t]. Split D into E up to 545−t and H above 545−t.
Each site of H reflects to a low site of D, since no reflected site
can be reserved and d avoids 543 in the exceptional case.

Starting at the bottom of each step-x run in E, mark every other site.
Write M₀ for these marks. Each mark accounts for at most two sites.
The marks together with the negatives of the I(d) low sites form a
valid selection at cut t because no two d sites sum to x. Therefore

    118 − 2I(d) ≤ |E| ≤ 2|M₀| ≤ 118 − 2I(d).

Every mark of M₀ has a successor one step higher in E. Adding all of H
gives a set M of 59 marks with no two at distance x. Each site of D
is a mark or lies one step above a mark.

Every mark m reflects to a site of D. This already holds in H. For
m ∈ M₀, a split would force u = 546−m into U. Its predecessor u−x
is in C ∖ U. The site m+x has colour d, so this gives another split
with c endpoint u−x outside U. When x = 6 the two possible exceptions
would require m = 543 or m = 537, both excluded.

Map each mark m above 273 to 546−m if that is marked, and to 546−m−x
otherwise. The image is a lower mark. A collision of different marks
would put them at distance x. Since 273 is absent, at least 30 of the
59 marks are below 273. At cut 272 take both signs of these lower marks.
No edge crosses between the two signs at distance x, even between −j
and j, since we excluded pairs summing to x including doubles. This
gives at least 60 signed neighbours, contradicting the bound of 59.

## Consequence for small split counts

**PROVEN (Lean), conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** With at
most 16 splits, [two distinct reflected pairs](../../lean/ClassicalSchur/SparseTerminalSeventeen.lean)
must contain sites of colour L below 546. One such site occurs by 161
by the five-colour bound. A second site must occur below 546 by the
seventeen-split theorem. These sites cannot sum to 546, so their labels
differ. This restriction leaves open the cases with at least three
occurrences of L including 546.
