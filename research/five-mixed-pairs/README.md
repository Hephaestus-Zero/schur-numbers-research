# At least five mixed pairs at 546 assuming the five-colour Schur bound

## Claim and assumptions

Assume every five-colouring of 1 through 161 has a monochromatic sum, allowing equal summands. Suppose a six-colouring through 546 has no such sum. The [previous reduction](lean/Conditional/Outside18.lean) gives two facts when exactly four complementary pairs have different colours.

* Their labels form one of the 18 lists in `CyclicSchur.Four.listed`.
* At each label other than 182 in that list, the low site has the colour of 546.

The [Lean proof](lean/Conditional/Five.lean) rules out all 18 cases. Together with the [unconditional lower bound of four](../four-mixed-pairs/) this gives at least **five mixed pairs**. The only numerical input is the upper bound from [Heule’s Schur Number Five](https://arxiv.org/abs/1711.08076). It is an explicit hypothesis in the final theorem. The proof uses no external Ramsey bound or graph-exclusion hypothesis. Cases with five or more mixed pairs remain outside the theorem. The upper bound for Schur number six remains open here.

The new observation is that a row check can treat the two colours **independently**. Each colour has a small family of possible upper bounds on its set of distances. Union one set from each family, allowing overlaps. Even with those extra edges the resulting clique bounds suffice.

## Check the Lean proof

From this directory with Lean 4.37.0, run

```sh
./check.sh
./check.sh --replay
```

The first command stages a fresh temporary project with the Lean standard library, the modules used by the four-pair proof, and the additional files in this directory. It checks the two theorem statements and audits eight declarations. The [explicit version](lean/AuditFive.lean) gives the unabridged five-colour assumption, six-colour sum constraint and filter on the 272 labels. Their axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The optional replay runs `leanchecker`, `leanchecker-paranoid` and Nanoda on the exported proof dependencies.

The main proof has three parts.

1. [Outside18](lean/Conditional/Outside18.lean) gives the earlier reduction and the three forced low sites. [Picture](lean/Conditional/Picture.lean), [Choices](lean/Conditional/Choices.lean) and [Filter](lean/Conditional/Filter.lean) convert any surviving projection into one of the distributions tested below.
2. [Coverage](lean/Conditional/Coverage.lean) checks maps of those distributions to the [catalogue](lean/Conditional/Shapes.lean). [Cases](lean/Conditional/Cases.lean) checks every orientation. Each multiplication and colour permutation is verified in Lean.
3. [Count](lean/Conditional/Count.lean) bounds each catalogue entry using [two-colour row limits](lean/Conditional/Row.lean). The 85 limits require 7,807 pairs of extensions. All of the generated checks use kernel reduction. No Python execution is needed to verify the proof.

## Reproduce the computation

From this directory, using Python 3.10 or newer, run

```sh
python3 scripts/check_rows.py
python3 scripts/check_rows.py --all
python3 tests/test_rows.py
python3 scripts/generate_pairs.py --check
python3 scripts/generate_shapes.py --check
python3 scripts/generate_coverage.py --check
```

[The checker](scripts/check_rows.py) needs no precomputed clique numbers, mark lists or SAT solver. The [tests](tests/test_rows.py) compare small graphs and example families to exhaustive searches. They also check the input lists against the Lean reduction. The [generator](scripts/generate_pairs.py) supplies upper bounds for checking in Lean. The two other generators reproduce the numerical estimates and the maps from surviving assignments to the catalogue. They are useful for extending or auditing the search.

## 1. Twenty-four choices of omitted endpoints

Write `L` for the colour of 546. At every complementary pair choose one site of a different colour from `L`. Give an edge of the cyclic group of order 546 the chosen colour at its unsigned distance. This produces a five-colouring. At the three forced low sites choose the high endpoint. At 182 choose the low endpoint unless it has colour `L`. Let `H` be the four omitted endpoints of the unequal pairs.

If 182 is omitted, all four members of `H` have colour `L`. Twelve of the 18 choices then contain a sum in `H`. If 364 is omitted we only use the fact that the other three low sites are terminal. In particular, we never assume that 364 has colour `L`. There are 24 choices altogether.

A monochromatic triangle has positive gaps `a,b,c` with `a+b+c=546`. If two gaps lie outside `H`, their word colours agree with the projected colour. Their sum is the complement of the third gap and must lie in `H`. Since a pair cannot have both sites in `H`, the third gap lies outside `H` as well. Applying the same argument to all pairs shows that **either at least two gaps lie in `H`, or all three complements do**.

## 2. Which distances occur in monochromatic triangles?

Partition the four labels according to their projected colours. All 15 partitions are tried. The labels of a single colour form a block. Other colours initially have empty blocks.

For a given block any additional distance in a monochromatic triangle is the folded sum of two omitted endpoints of that block whose sum is below 546. This follows from the gap argument. If all three complements are omitted then every label already belongs to the block.

For each block enumerate subsets of its additional candidates. Remove an assignment when two different colours are required at one distance. For each colour, take both signs of its distances and delete the omitted endpoints. The remaining sites have the word colour of the block, so this set must be sum-free. Finally require every chosen additional label to occur in a triangle of the block. The unsigned distances of a triangle are exactly the sorted triples `x ≤ y ≤ z` satisfying `x+y=z` or `x+y+z=546`. Repetitions are allowed. Discarding the labels incident to no triangle gives the exact **core** for each colour.

The Python enumeration gives 4,496 records before the multiplier tests. In Lean, the 8,328 initial choices include redundant assignments. It is enough to retain any superset of the actual core having the assigned colour. The proof therefore does not need to establish that the core is minimal, or that these intermediate counts are exact.

## 3. Unit multipliers

For any unit `u` modulo 546, colour the numbers 1 through 161 by the projected colours at steps `u,2u,…,161u`. The five-colour hypothesis gives a monochromatic sum. In its triangle, multiplying the distances by the inverse of `u` and folding gives `x,y,x+y` with `x+y ≤ 161`.

The six multipliers `1,131,269,139,23,263` leave 162 records, the same records as all 72 units up to sign. Their cores have 51 forms after permuting colours and multiplying the projected distances by units. Multiplication by a unit is only used on the cyclic graph. It need not respect the order of the original sites.

The optional run reverses the order of the two tests. Counting alone eliminates 4,280 records. The remaining 216 are eliminated by `17,23,29,121`. Trying every subset of one, two or three of the 72 units proves minimality **for this fixed list of 216 records and this test**. This does not assert a minimum for other proofs or different tests.

## 4. Counting cliques

For every palette count how many points can have all their pairwise edges coloured in that palette. All distances in the following argument are directed unless specified otherwise.

For one colour let `F` be both signs of its core. The link of zero has edges `x,y` when all three nonzero steps `x,y,y−x` have this colour. Every endpoint of a link edge lies in `F`. Its full edge set can therefore be computed just from `F`. A one-colour clique of at least three points is contained, after translation, in zero together with the link vertices. Its size is bounded by the clique number of the cyclic graph with step set `F`. We always allow at least two.

Choose a vertex cover `D` of the link. Deleting the translates of `D` from the neighbours of a vertex in this colour leaves a clique on the remaining colours. As in [the four-pair proof](../four-mixed-pairs/), the upper bound for a palette is one plus the sum of the smaller bounds and the sizes of their deleted sets. At equality every vertex has all the specified neighbours. Summing the vertices modulo 546 gives `n·d=0` for every cover step `d` at clique size `n`. If this fails the bound drops by one.

When the link is bipartite and the other colour is triangle-free, the two parts contribute at most two neighbours each. The triangle-free colour contributes at most three. This gives a two-colour bound of eight. These rules alone eliminate 12 of the 162 records, including those whose active distances are multiples of seven with row order 78. The largest bound among the 12 is 542.

## 5. A clique meeting different rows

For the other 150 records the spacing `g` is 13 or 26. Every active distance is divisible by `g`. The cosets modulo `g` are rows of size 42 or 21. A monochromatic triangle belongs to one row.

Consider a two-colour clique with red and blue bounds `a,b ≥ 2`. If it meets different rows then its size is at most

```text
max(5, 2a, 2b, 1+a+b).
```

Indeed, six vertices force a monochromatic triangle. Say it is red and lies in row `R`. Every point outside `R` sends at least two blue edges to this triangle. Any two such points share a blue neighbour, so their own edge is red.

* Three or more outside points give a red triangle outside. The same argument shows that the points of `R` are mutually red, giving the bound `2a`.
* If there are just two outside points `u,v`, they are red-adjacent. At most one point inside sends red to `u`. Two such points would both send blue to `v`, so the edge between them could have neither colour. All other points of `R` send blue to `u` and form a red clique. The resulting bound `3+a` is at most `1+a+b`.
* If there is just one outside point, its red neighbours form a blue clique and its blue neighbours form a red clique.

The case of a blue triangle is symmetric. See [Cut.lean](lean/Conditional/Cut.lean).

## 6. A clique inside a single row

Fix one colour with signed core `F`. Start with its required distances and consider each unsigned row distance absent from every core. To add `x`, insert both `x` and `−x`. If `2x` is already present or two current steps differ by `x`, the addition would create a new monochromatic triangle. Its ordinary label `x` cannot occur in such a triangle. The only order-three label is 182 and it is already reserved.

Retain inclusion-maximal extensions. Every actual set of steps of this colour in a row is contained in one of them. Maximality saves work. In Lean it suffices to verify that the supplied families cover all possible extensions. See [Masks.lean](lean/Conditional/Masks.lean).

For colours `i,j` take any two extensions, one for each, and unite their steps. The union may contain a step admitted independently by both colours. This causes no difficulty. An actual clique on the two colours still lies in the graph with this union of allowed steps. Translate one vertex to zero and check the maximum clique among its neighbours by including or omitting each vertex in turn. The [clique checker](lean/Conditional/MaxClique.lean) and the [row theorem](lean/Conditional/Row.lean) make this implication explicit.

The largest bound on the full group among these 150 records is 544. A projected colouring of all 546 points would violate that bound. The computation is conditional on the five-colour Schur input even though the row and clique lemmas themselves require no external numerical bound.
