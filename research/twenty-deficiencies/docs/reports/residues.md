# Twenty deficient labels at 546

Suppose a six-colouring `w` of 1 through 546 has no monochromatic sum. Equal summands count. Suppose also that **neither 182 nor 364 has the colour of 546**.

A site `x` is matched when `w(x) = w(546−x)`. For `1 ≤ d ≤ 90`, look at `d, d+182, d+364`. The label is good if two of these sites are matched in the same colour. Otherwise it is deficient.

**The computation excludes 71 good labels. Hence at least 20 of the 90 labels are deficient, with no restriction on the number of split pairs.** A deficiency counts a triple of sites. A split counts a single pair of unequal colours. A deficient triple may have no split at all.

The [upstream status matrix](https://github.com/mysticflounder/schur-numbers-research/blob/a3abd5ab5819bc6da4421332e791270375c9168b/research/obstruction-closure-matrix/README.md#restrictions-across-rows) records 18 under its finite premises and 19 through 16 splits. This argument starts from the raw colouring and uses no internal tables. The case where 182 or 364 has the final colour remains separate. The upper bound for S(6) is still open.

## What has been verified

[The Lean theorem](../../lean/Residues/Twenty.lean) reduces the statement to two explicit finite propositions. [The audit](../../lean/AuditResidues.lean) spells out the arithmetic condition and the list of labels. Lean also proves individual search rules, including the weighted loss bound. **The two exhaustive checks are external to Lean.** Their coverage arguments and implementations still require review.

| Premise | Checked by | Main idea |
| --- | --- | --- |
| [CoverCheck](../../lean/Residues/Outside.lean) | [Catalogue and covers](../../residues/catalogue.py) | Classify a large difference complement and cover what lies outside two translates |
| [BalancedCheck](../../lean/Residues/Twenty.lean) | [Pair and triple search](../../residues/balanced.cpp) | Place two maximal sets in relative position, then charge the excess intersections to omitted labels |

From the package root, use Lean 4.37.0, Python 3.10 or later, and GCC or Clang with C++20 and unsigned 128-bit integers. Python requires only the standard library.

```sh
./scripts/check_residues.sh --replay
python3 tests/test_residues.py
python3 residues/check.py --independent
```

The last command generates all data from scratch. Add `--keep PATH` for a fresh output directory. The optional second enumeration uses a different search tree. GCC and Clang gave the same final report in separate runs. They share the balanced-case code. [Expected counters](../../residues/expected.txt) and a sorted catalogue digest serve only as regression checks.

## 1. Select exactly 71 signs

Work in $G=\mathbb Z/182$. Write $D(X)=X-X$. A sign means the pair $\{d,-d\}$ with $1\le d\le90$. Leave 0 and 91 out even if 91 is good. If fewer than 20 signs are deficient, keep exactly 71 good signs. This gives **142** residues. [Signs.lean](../../lean/Residues/Signs.lean) proves the exact count.

The colours at 182, 364 and 546 are distinct by doubling and the hypotheses. For each of the remaining three colours take the selected residues with two matched lifts of that colour. Call the resulting sets $A,B,C$. They are disjoint and closed under negation. Write $a,b,c$ for their **sign counts**, sorted so $a\ge b\ge c$. Their residue counts are $2a,2b,2c$. Let $H$ be their complement, so $|H|=40$.

Every positive step through 546 whose residue lies in $D(A)$ avoids the colour of $A$. Translate two matched lifts of one endpoint by the step. One must land on a matched lift of the other endpoint. With no wrap this gives an ordinary difference. With wrap, the complement of the starting lift plus the landing lift equals the step. This works also at residue zero, proving that no repeated matched colour is central. In particular $A$ is sum-free. The same argument applies to $B,C$. See [Lifts.lean](../../lean/Residues/Lifts.lean).

## 2. Count common differences

Whenever $D(X)\subseteq D(A)\cap D(B)$, the following bounds hold.

$$
|X|\le21,\qquad |X|\cdot 2c\le728.
$$

If also $D(X)\subseteq D(C)$, then $|X|\le4$. These apply even when $X$ itself lies in none of the three sets.

For the first bound, 22 points give 66 lifts using only four colours on their differences. The elementary triangle bound gives at most $1+4\cdot16=65$ vertices. For the second, each $X\cap(C+t)$ has at most four points. Sum over the 182 shifts.

Here is why five points avoiding three colours are impossible. Lift them to 15 points on the circle of length 546. Repeat them in increasing order as $x_{i+15}=x_i+546$. In a window of 16 consecutive points, colour each edge by its length. All lengths, including 546, use only the three remaining colours. Each colour degree is at most five by the six-vertex two-colour triangle argument. All three degrees must therefore be five. Sliding the window one step forces the edge lost and the edge gained at a common vertex to agree in colour. With $F(i,k)=w(x_{i+k}-x_i)$ this gives

$$
F(i,k)=F(i+k,16-k)=F(i+16,k)=F(i+1,k).
$$

The last equality uses period 15. Thus the 15 forward edge colours come in seven equal pairs and one singleton. They cannot have three odd counts. [Window.lean](../../lean/Residues/Window.lean) and [Differences.lean](../../lean/Residues/Differences.lean) prove these bounds.

A class of at least 23 signs must contain an even member. Otherwise its 46 or more odd residues have every even difference by the pigeonhole principle. Among the 91 even residues, each other class then occupies at most 21. This would leave at least 49 residues in $H$.

## 3. The catalogue used in both branches

Enumerate inclusion-maximal symmetric sum-free subsets using only signs 1 through 90 and containing at least 21 signs. The all-odd row is handled separately. For a row containing an even member, let $g$ be the smallest gcd of an even member with 182. It is 2, 14 or 26. Some unit carries the chosen sign to $g$. Require that sign and allow no even sign of smaller gcd. Check maximality also against the excluded signs.

[The first generator](../../residues/parity.cpp) selects the even signs. With those fixed, the remaining constraints form an ordinary graph on the odd signs. Delete a sign whose double is selected. Two odd signs conflict if their sum or difference was selected. A maximal clique in the compatibility graph gives a maximal odd extension. Check whether another even sign can still be added. [The second generator](../../tests/check_residue_catalogue.cpp) interleaves signs, updating the forbidden pairs at each step. Both lists agree before reduction by units.

| Required sign | Maximal sets |
| --- | ---: |
| 2 | 331,991 |
| 14 | 21,951 |
| 26 | 0 |
| Total | 353,942 |

Every row is checked again for sum-freeness and maximality. To add a sign $d$, the only obstacles are $d\in D(X)$ and $2d\in X$. The group has no nonzero element of order three.

## 4. Small second class, $b\le22$

Put $Z=G\setminus D(A)$. It contains $A$. Let $q,r$ be the largest intersections of translates of $A$ with $C,B$ respectively. Section 2 gives $q\le\min(21,\lfloor364/b\rfloor)$ and the corresponding bound on $r$ with $c$. Since $2b,2c\le44$, we have $|A|\ge54$ and

$$
2(|A|-q-r)-40\ge4.
$$

For $s\in Z$, the translate $A-s$ avoids $A$, so at least $|A|-q-r$ points lie in $H$. For any $s,t\in Z$, at least four points lie in both translates. Thus $D(Z)\subseteq D(A)$, with equality since $A\subseteq Z$. In particular $Z$ is sum-free and every residue outside $Z$ has at least four directed representations in $D(Z)$. This is [the gap argument](../../lean/Residues/Mass.lean).

Deleting 91 from $Z$ destroys at most two representations of any difference. The remaining signs are therefore maximal in the catalogue domain. Test the two possibilities for 91. Seven normalized rows pass, giving five patterns up to a unit.

Write $B'=B\setminus Z$ and $C'=C\setminus Z$. Both sizes are at most 44 and their sum is at least $142-|Z|$. Hence their product is at least $44(98-|Z|)$. For each nonzero shift $s$ the intersection $B'\cap(C'+s)$ avoids both $Z$ and $Z+s$. Every translate of $Z$ meets it at most four times by Section 2. Cover the complement of $Z\cup(Z+s)$ by as few as possible of one, two or three translates. The code tries all lists in the small quotient and sums four times their lengths. The shift zero contributes zero by disjointness. This bounds $|B'||C'|$ from above.

| Modulus | Residues of Z | Size | Upper | Required |
| ---: | --- | ---: | ---: | ---: |
| 14 | 2, 3, 7, 11, 12 | 65 | 1,240 | 1,452 |
| 26 | 2, 3, 7, 8, 13, 18, 19, 23, 24 | 63 | 1,336 | 1,540 |
| 13 | 2, 3, 10, 11 | 56 | 1,724 | 1,848 |
| 26 | 2, 3, 9, 10, 16, 17, 23, 24 | 56 | 1,836 | 1,848 |
| 26 | 2, 3, 7, 11, 15, 19, 23, 24 | 56 | 1,836 | 1,848 |

Every upper bound is too small. [Outside.lean](../../lean/Residues/Outside.lean) proves the reduction to the cover lists.

## 5. Large second class, $b\ge23$

Extend $A,B$ separately to maximal sets $U,V$ of the catalogue. Each contains an even sign. We may normalize $U$ by a unit. The same unit acts on every class, so **all relative positions** of $V$ must be kept. There are 2,805 choices for $U$ up to units. The [enumerator](../../residues/balanced.cpp) visits 387,128,058 pairs after the size checks. In the remainder of this section lower-case $u,v$ count signs in the two supersets.

1. If the union has $s$ signs, require $s\ge a+b\ge48$ and $s+v\ge71$. Outside the union, at least $71-s$ signs of $C$ must be present. [A small extension search](../../residues/extension.hpp) checks that a sum-free set of that size is possible. It partitions candidates into groups of mutually incompatible signs. A choice large enough must use a sign beyond the first `need−1` groups.
2. Put $r=\min(21,\lfloor364/c\rfloor)$, with $r=21$ at zero. For every shift, a pair intersection can lose at most two points per deleted sign. In particular the peak of $U,V$ is at most $r+2(u-a+v-b)$. The quick bound uses $r+2c\le61$ for $0\le c\le23$.
3. [The pair search](../../residues/pair.hpp) weights the excess above $r$ at each nonzero shift. A deleted sign receives credit for all incident hits. Crediting both ends of a deleted hit is safe for an upper bound. The largest $u-a$ and $v-b$ credits on the two sides must cover the demand. The five weight choices are the excess, its square, the indicator of excess, the indicator of a highest peak, and the indicator of excess at least two.
4. Branch on a sign shared by $U,V$. At least one copy must be deleted. When they are disjoint but a shift exceeds $r$, delete an endpoint of some hit at that shift. Branch on the first endpoint removed, retaining earlier endpoints. **A node limit always passes the case on for further checking.** No interrupted branch counts as an exclusion.
5. A difference occurring more than $4(u-a)$ times in $U$ must occur in $A$. Use the analogous rule in $V$. On these common compulsory differences, any clique larger than $r$ suffices. The program builds cliques greedily from zero. Failure to find a large clique leaves the case open for later tests.
6. For moduli 14 and 26, cover the signs outside $U\cup V$ by cosets. If every internal difference is compulsory on both sides, $C$ can use at most four points of any one coset, or of any pair with all cross differences compulsory. A coset of size seven can contain at most **three** points of $C$. Four would make every internal difference a difference of $C$, contradicting the four-point bound on that entire coset.

Of the 4,939 rows left by the first four tests, cliques exclude 1,568, the two coset checks exclude 17 and 757, and 2,597 go to the third class. Each remaining row has $c\ge21$. The executable fails if a smaller row ever reaches this point.

## 6. Charge the missing signs once

Extend $C$ to a maximal $W$, allowing the all-odd set. Check all positions, the pairwise size requirements and the requirement that $U\cup V\cup W$ have at least 71 signs. Let $e$ be the number of signs in this union in excess of 71.

Let $X,Y,Z$ be the residues belonging to just $U$, just $V$ and just $W$. A sign in one of these sets has a unique possible class. **At most $e$ such signs in total can be missing.** First apply the pair bounds to each pair of unique parts with slack $2e$, and to the two new pairs of full supersets with their respective deletion allowances.

For each $(s,t)$ let $f$ count triples $(x,y,z)\in X\times Y\times Z$ with $x-y=s$ and $x-z=t$. At most four of those triples can survive. Write $h=\max(0,f-4)$. Demand $h^3$ units of loss at this shift. Credit each sign with $h^2$ for each triple using either of its two residues. Thus removing $h$ triples supplies at least $h^3$ credits. Sum over all shifts. If the $e$ largest sign credits fall short of the total demand, no valid assignment exists.

All 6,481 final tests fail this necessary inequality. [The code](../../residues/triples.hpp) uses integer arithmetic throughout. [Rules.lean](../../lean/Residues/Rules.lean) proves the general weighted inequality, the forced-difference rule and the seven-point argument. The remaining verification work includes both finite enumerations and the link from the C++ data structures to those mathematical statements.
