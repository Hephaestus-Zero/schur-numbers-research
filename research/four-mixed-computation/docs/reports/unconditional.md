# Excluding exactly four mixed pairs without a bound on S(5)

**Computational result for review.** Let w colour 1 through 546 with six colours. Forbid monochromatic sums x + y = z, including x = y. Call a label d mixed if w(d) differs from w(546 − d), for 1 ≤ d ≤ 272. The [formal four-pair lower bound](four.md) and the following computation imply **at least five mixed pairs**. The computation uses no numerical Schur or Ramsey hypothesis.

This is a mixed proof. Lean verifies several word and graph lemmas. C++ and Python handle the finite enumeration and the general graph bounds. No end-to-end Lean theorem verifies this calculation. It leaves the case of five or more mixed pairs open. The [replay instructions](../../search/README.md) give the full computation and additional checks.

## 1. A word gives a small set of possible triangle steps

Suppose there are exactly four mixed labels. One is q = 182 since 182 + 182 = 364. Put L = w(546). At each distance select the low endpoint unless it has colour L, in which case select the high endpoint. Both cannot be L. The midpoint 273 is matched and differs from L. Use these colours on the unsigned differences of the cycle of length 546. Write [t] for the smaller nonnegative residue of t and −t. A **mark** is a mixed label, and its selected **site** retains the sign from the word.

The [off-centre theorem](off-centre.md) gives two marks away from q with a common selected colour, called red. The first digit of a mode counts red marks away from q. The second says whether q is red. There are four modes.

The **core** of a colour consists of the unsigned steps occurring in at least one triangle of that colour. Let P be the set of selected sites of marks of that colour. Every monochromatic triangle has type

$$
 \{[p],[r],[p+r]\},\qquad p,r\in P,
$$

with multiplicities retained. To see this, let the three clockwise gaps sum to 546. If all three sites have the triangle colour, none of their complements can have it. If one lacks the colour, its complement has it, so at least one of the other two lacks it too. In both cases two occurrences point the same way. This proof also works with any other selection avoiding L.

Start with the folded sites of P. Adjoin any subset of their folded pair sums, including doubles. Reject the choice if it creates even one triangle type outside the list above. Equivalently, sorted labels a ≤ b ≤ c form a triangle when a + b = c or a + b + c = 546. Strip steps in no such triangle. This enumerates the exact cores because the union of the true core with the marked labels is one of the choices. An isolated mark can disappear from the final core. Its selected site was still used to test the word.

## 2. The red enumeration

[cores.cpp](../../search/cores.cpp) uses the following tests.

* In mode 20 the ten entries ±p, ±r, ±2p, ±(p+r), ±2r must have a repetition. See [the two coincidence lemmas](alternatives.md). The code may omit q from the pool when q is nonred. In that situation the shortcut can only discard fewer cases.
* With at least three red marks the red link at zero must be nonbipartite by [the heavy-colour theorem](heavy.md). Removing isolated vertices preserves this property.
* If every mark is red and some omitted endpoint differs from L, switch that mark to its omitted endpoint. It now selects a different colour. Switching q gives mode 30, switching another mark gives mode 21. The remaining three red marks keep their greedy choices. The heavy-colour theorem allows this change, and the other colour is now marked only once. Thus mode 31 only needs the case of four omitted sites all coloured L.
* Before stripping isolates, take both signs of the retained steps except the omitted sites −P. Each of these positions has to be red in the original word. Test ordinary sum-freeness there. The omitted sites below 273 are all coloured L since the red choices remain greedy. Test sum-freeness on them, or on all omitted red sites in the remaining mode 31. Pair sums reaching 546 cannot equal another position in either tested set.

Normalise a red q to the directed site 182 by reflection if needed. Act on the remaining directed sites by the 72 units fixing 182. There are 271 possible unsigned labels away from q and the midpoint. The orbit sizes sum to $4\binom{271}{2}=146340$ or $8\binom{271}{3}=26243640$. The code checks these totals with orbit-stabilizer. **Order in the original word matters.** The word tests try all 144 inverse placements under units. Only after these tests is a core identified with its unit images.

| Mode | Directed representatives | Red cores | Graph inputs | Directly excluded |
| --- | ---: | ---: | ---: | ---: |
| 20 | 2,334 | 107 | 141,192 | 141,192 |
| 21 | 2,334 | 248 | 65,200 | 65,200 |
| 30 | 370,392 | 47,959 | 47,959 | 47,958 |
| 31 | 370,392 | 906,884 | Separate test | See section 4 |

## 3. The other colours and the order-seven exception

[supports.py](../../search/supports.py) keeps every relative position of the other cores. A colour with no mark is triangle-free. A lone q forces the core {182}. A lone noncentral mark z permits the empty core or {z,[2z]} if it creates only the allowed type. In mode 20 the two other marks can instead share a colour. Try q and every directed z together and repeat the pair-sum construction. The simultaneous inclusion of 91, 182 and 273 in this colour contradicts [the midpoint lemma](../../lean/ClassicalSchur/GreedyEndpoint546.lean). All selections are greedy in this joined case. The three labels are invariant under multiplication by a unit, after folding. Reject overlapping cores.

For each graph input the solver knows which steps occur in monochromatic triangles. At a vertex of a clique with allowed colours A, removing a vertex cover of the link in colour i from the i-neighbours leaves a clique omitting i. This gives a recurrence on subsets of A. Two-colour clique witnesses constrain the same ordinary differences across several palettes. The solver branches on a smaller pair bound or an assignment of a necessary witness at the current bound. A failed branch must be excluded too. See [the full cyclic argument](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/cyclic.md) for the pair, triple, walk and degree rules. The graph algorithm is independent of the earlier calculation that generated its inputs. This version adds [the coset lemma](locality.md) for three-colour palettes with a triangle-free colour. It computes the subgroup generated by the two other cores and applies the bound for each eligible choice.

Of 254,351 inputs, exactly one remains open as a graph. In mode 30 the red core is {78,156,234} and the other nonempty core is {182}. The six signed red steps form the nonzero part of the subgroup of order seven. Unit multiplication preserves it. Thus the **original word** selects red greedily at all three labels. [Endpoints.no_seven](seven.md) rules this out, even after changing the choice at q.

As a separate check, the omitted sites among those six steps must be 468, 156 and 312 by sum-freeness. Since 156 has colour L, 312 does not. Switching 234 to 312 leaves the red core {78,156}. The other nonempty core is {182}, {52,182,234} or {130,182,234}. The checker requires direct exclusions of all three graph inputs in mode 20. It makes no use of the greedy coincidence lemmas on the switched selection.

## 4. How to check almost a million one-colour cores

In mode 31 the four other colours are triangle-free. For each red core R, [tens.cpp](../../search/tens.cpp) checks that its signed link has a vertex cover of size at most eight and no four-clique. The latter excludes a red five-clique. At size eight a cover automatically contains a step not divisible by 91 since there are only five nonzero multiples of 91 on the cycle.

Consider ten vertices using only red and one other colour, called blue. The blue neighbours of any vertex form a red clique, so every vertex has at least five red neighbours. Every red edge belongs to a red triangle in these ten vertices. Otherwise four other red neighbours of one endpoint are blue to the other, making them pairwise red. Together with the first endpoint they give a red five-clique. Consequently **the red edges of any such ten-set are precisely the edges with steps in R**. The same holds for eleven vertices, with minimum red degree six.

Translate one vertex to zero and try its five to nine red neighbours among the signed core steps up to reflection. If h blue neighbours remain to be added they must be pairwise red, each red to at least 6 − h of the chosen red neighbours. Every noncore difference is forced blue. Its entire signed difference set must be sum-free on the cycle. Test each surviving ten-set for every possible eleventh vertex before discarding redundant lists of forced blue steps.

* Of 906,884 cores, 793,489 allow a red four-clique. Only 1,249 pass the necessary ten-set test. None passes the eleven-set test.
* Two different blue partners must use disjoint sets of compulsory blue steps. Except for four cores, two such sets are impossible. After renaming, the four pair bounds are therefore 10, 9, 9, 9.
* Each of the four exceptions has red core {7,21,28,49,56,154,182} with any subset of {189,231} added. Only two nonempty minimal blue lists occur. They are {14,35,42,63} and {70,77,84,98,105,126,133}. Thus the pair bounds are 10, 10, 9, 9. Both signs of 7, 28, 49 and 182 cover the red link in each case.

[The walk theorem](lazy.md) excludes both rows of bounds. For the exceptional cover, adding a loop at every vertex is essential to the short estimate used here. At least 512 three-step walks would have to end on a set that can receive at most 505. This completes the four modes.

## 5. What has been checked

The [replay](../../search/README.md) produced byte-identical core lists, graph inputs, verdicts and exceptional records under GCC and Clang. [Direct pair enumeration](../../tests/check_pair_cores.py) recovered 107 and 248 cores. [Direct triple enumeration](../../tests/check_triple_cores.cpp) considered 26,243,640 and 52,487,280 placements, including both choices for q in mode 31. It recovered all 47,959 and 906,884 cores.

[The second ten-set program](../../tests/check_tens.cpp) uses a different anchor. A ten-set must have a red four-clique. Otherwise any vertex has at most three blue neighbours and hence at least six red neighbours. Among six vertices some triangle is monochromatic by the elementary two-colour argument, and it must be red. Together with the vertex this gives a red four-clique. Normalise such a clique by its cyclic gaps. Its four vertices have at least eight red incidences with the remaining six, so some exterior vertex has at least two red edges to it. After choosing that vertex, each remaining point is red to at least one of the first five since its blue degree is at most four. This search enumerated 1,041,133 anchors and matched the ten-, eleven- and double-witness conclusions, including the four records, also under address and undefined-behaviour sanitizers.

The two compilers run the same general palette solver. An independent certification of that algorithm or a Lean proof of its necessary bounds and coverage remains worthwhile. The published hashes detect changes to the replay. They do not prove correctness.
