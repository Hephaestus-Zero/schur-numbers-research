# Where a large intersection could occur

Suppose a proper six-colouring of 1 through 546 has **at most eight deficient labels among 1 through 90**. Use the [matched-site definition](residues.md). Take all good residues in each colour, omitting 0 and 91. A slice means the part of a class in a coset of a fixed subgroup of the cycle of order 182.

The computation gives the following restrictions.

| Subgroup order | Hypothesis on the last colour | At most one colour can have a slice of size |
| ---: | --- | ---: |
| 13 | Any | 9 or more |
| 14 | Any | 9 or more |
| 14 | $w(364)=w(546)$ | 8 or more |

The two slices can be in **different** cosets. For instance, if nine points of $A\cap(B-u)$ lie in one coset, then $A$ and $B$ each have a slice of size at least nine. Thus an intersection of size twelve must be spread out. The [open question about eleven](https://github.com/mysticflounder/schur-numbers-research/blob/a3abd5ab5819bc6da4421332e791270375c9168b/research/obstruction-closure-matrix/README.md#restrictions-across-rows) also concerns intersections spread over several cosets. These checks do not settle it.

**Update.** The [calculation for the other endpoint](eight.md) gives the eight-point restriction at order 14 also when 182 has the final colour. If neither does, the [large deficiency bound](threshold.md) rules out the hypothesis. Thus the order-14 restriction at eight holds in all cases.

## Verification

[The first check](../../profiles/check.cpp) enumerates population vectors and computes the minimum sumset sizes of two subsets of each small subgroup directly. [The second](../../tests/check_profiles.py) assigns populations in reverse order, uses the divisor formula for the minimum sumset size and filters possible partners by their remaining hole budgets. Both regenerate the four-colour calculation. No input data files are needed. Run these commands from the package root with C++20 and Python 3.10 or later.

```sh
c++ -std=c++20 -O3 profiles/check.cpp -o "$TMPDIR/check-profiles"
"$TMPDIR/check-profiles"
python3 tests/check_profiles.py
./scripts/check_even.sh --replay
./scripts/check_packing.sh --replay
```

Set `TMPDIR` to an existing temporary directory before using these commands. The [even-step lemma](even.md) and [intersection bounds](packing.md) are proved in Lean. The quotient argument, the two finite checks and the connections to their implementations remain external.

## Why an isolated progression cannot give the bound

The four words below are proper on their own progressions. The middle column gives the colours at $n,2n,3n$, where $n$ is the subgroup order. The test script checks all sums in all four words.

| n | Endpoints | Word |
| ---: | --- | --- |
| 13 | 010 | `023120323022012110332011010210233211220` |
| 13 | 011 | `210303011202031232311323212020201030321` |
| 14 | 010 | `202300323313203101121211100120131232330320` |
| 14 | 011 | `123331210132102033020023300101331012133321` |

All differences between lifts of a coset are multiples of $182/n$. Hence even 13 or 14 fibres, examined only on these differences, allow four colours for both endpoint choices. These examples make no assertion that an entire word through 546 exists. To bound a large intersection one must use information from outside the progression.

## The population vectors

Let the subgroup $H$ have order $n$ and write $m=182/n$. There are $m$ slices, indexed modulo $m$. The two colours at 182 and 364 are distinct and excluded from every good class. Denote the other four classes by $A,B,C,D$, allowing empty ones. They occupy at least $2(90-8)=164$ residues. Each is symmetric and sum-free.

Assume $A,B$ have one large slice each, above half the order of $H$. Every element of $H$ is then a difference in both colours. This follows by intersecting each large slice with every translate of itself by $H$. Neither $A$ nor $B$ can meet $H$. In any two slices, one from $C$ and one from $D$, the sizes are at most four each and sum to at most seven by [the local packing bound](packing.md).

Write $a_i$ for the number of points of $A$ in slice $i$. We have $a_0=0$, $a_i=a_{-i}$ and even counts on self-opposite slices. For any three nonempty slices with signed indices adding to zero, the sumset of the first two must fit outside the third. Its minimum size can be computed in the subgroup, since translating a coset to $H$ only changes the sumset by a translation. The same rules apply independently to $B$.

When $m=14$, a further restriction applies. If $a_i+a_{i+s}>13$, every difference in slice $s$ is attained. If this happens for every even $s$ the entire even subgroup occurs in $A-A$, forcing [at least 17 deficient even labels](even.md). Reject this possibility. Only the quotient of order 14 uses this test.

For a pair of possible population vectors require $a_i+b_i\le n$. In a non-self-opposite slice at most $\min(n,a_i+b_i+7)$ points can be covered. At zero at most six can be covered. For the self-opposite slice of index 7 modulo 14 the bound is $\min(12,a_7+b_7+6)$ since 91 is omitted. At the nine-point threshold both subgroup orders fall short of 164.

| Order | Population vectors | Unordered pairs reaching the total-size test | Largest upper bound after that test |
| ---: | ---: | ---: | ---: |
| 13 | 23,304 | 130,463,261 | 162 |
| 14 | 9,714 | 17,494,305 | 162 |

The pair count only includes pairs passing $|A|+|B|+7m\ge164$. Equal profiles violate a slice capacity at a peak. The second check also tests a relaxed budget of 20 holes. Both orders then have a surviving pair of vectors. This is a positive control for the test, with no assertion that a word realizes the vectors.

## Eight points when 364 has the final colour

Now $n=14$, $m=13$. Suppose two colours have slices of size at least eight. The progression $13,26,\ldots,546$ avoids both colours, since its steps lie in $H$. Name the colours at 182 and 364 respectively 0 and 1. The word on this progression has length 42 with prescribed entries 0, 1, 1 at sites 14, 28, 42. The two remaining colours are 2 and 3.

[Enumerating all such words](../../profiles/four_colours.hpp) with repeated summands gives 24,310 labelled words. For colour 2, block a difference $\pm j\bmod14$ if site $j$ of the short word has colour 2. Within a slice of $C$ none of these differences can occur, by the lift argument. Obtain the same restriction on $D$ from colour 3. The sum of the two maximum sizes is at most **six** in every word. In the zero slice the good labels can be counted directly at the six sign pairs, giving at most **four** covered points.

The new limits leave 30 unordered pairs among 6,052,629 pairs tested. Every one has total upper bound 164. Equality would have to hold in each slice. In each pair the program finds an index $i$ with $a_i=b_i=4$ and indices $j,k$ with

$$a_j=4,\quad a_{i+j}\ge8,\qquad b_k=4,\quad b_{i+k}\ge8.$$

Two four-subsets of the cycle of order 14 whose sumset has size at most six are both invariant under addition of 7. The direct test translates each subset to contain zero and checks every such pair. There are twelve ordered pairs meeting the size bound. Consequently the parts of $A$ and $B$ in slice $i$ are invariant under addition of 91. Their complement consists of three opposite pairs.

To attain 164, $C,D$ must fill these six points with at most four points in each colour. The [periodic union lemma](packing.md) in Lean rules this out. Here is also a direct argument for this particular order. If two pairs are split between $C$ and $D$, the difference between their $C$ endpoints is also the difference between their $D$ endpoints. If at most one pair is split, both colours must have a whole pair or else one colour has at most one point. Two whole pairs of different colours repeat the difference 91. In both cases a nonzero difference belongs to $H$ and to the difference sets of all four colours. Two residues at that difference give six lifts avoiding four colours, a contradiction by `two_left` in [Lifts.lean](../../lean/Residues/Lifts.lean). This eliminates the final 30 pairs.
