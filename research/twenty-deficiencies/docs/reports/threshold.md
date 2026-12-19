# Fewer good labels at 546

Suppose a six-colouring of 1 through 546 avoids monochromatic sums, including equal summands. Assume **neither 182 nor 364 has the colour of 546**. A site is matched if it has the same colour as its complement to 546. A label $d$ from 1 through 90 is good when at least two of $d,d+182,d+364$ are matched in one common colour. All other labels are deficient.

**The search excludes 69 good labels. This forces at least 22 deficiencies for any number of split pairs.** Deficiencies count triples of sites. They need not be split pairs. The other case for the colour at 546 and the upper bound for S(6) remain open.

## Status and replay

[Threshold.lean](../../lean/Residues/Threshold.lean) proves the reductions for $T=70$ and $T=69$. [The audit](../../lean/AuditThreshold.lean) states the hypotheses directly on the word. There are two finite premises, `LargeCover` and `Balanced T`. **The exhaustive checks of these premises are external to Lean.** Lean also checks the general [intersection argument](tight.md) and [local search rules](../../lean/Residues/Rules.lean).

From the package root use Lean 4.37.0, Python 3.10 or later and a C++20 compiler supporting unsigned 128-bit integers. The optional Lean replay uses leanchecker, leanchecker-paranoid, leanexport and Nanoda.

```sh
./scripts/check_threshold.sh --replay
./scripts/check_tight.sh --replay
python3 tests/test_threshold.py
python3 tests/test_residues.py
python3 threshold/check.py --signs 69 --independent --jobs 6
```

The last command regenerates everything. Allow several hours on a workstation. For the shorter previous run use `--signs 70`. Use `--keep PATH` with a new directory to retain the two catalogues and each worker's report. With fewer resources use `--jobs 1`. The workers partition the list of first sets by index modulo the worker count. The second enumeration checks the catalogue only. Both runs share the mathematical reduction and the balanced search. Neither file hashes nor counters supply any exclusions.

## 1. Select just enough signs

Use [the lift and window arguments](residues.md) unchanged. Keep precisely $T$ good signs, omitting 0 and 91 even if the latter is good. The matched colours produce three pairwise disjoint symmetric sum-free subsets $A,B,C$ of the group of order 182. Write $a\ge b\ge c$ for their **sign counts**. Then $a+b+c=T$, the corresponding residue counts are $2a,2b,2c$, and the unused set $H$ has at most 44 residues. Excluding this selection forces $91-T$ deficient labels.

Write $D(A)=A-A$. If $D(X)$ is contained in both $D(A)$ and $D(B)$, then $|X|\le21$ and $2c|X|\le728$. If also $D(X)\subseteq D(C)$, then $|X|\le4$. When $X=A\cap(B-s)$ we have the sharper product bound of 720 at $s=91$ and 719 elsewhere. The [proof](tight.md) uses both empty translates and an equality case that forces period $2s$.

The first class has at least 23 signs and must have an even one. If it were all odd, $D(A)$ would contain all even residues. Each of the two remaining classes could then cover at most 21 even residues. That leaves at least 49 unused. **The second class may be all odd.**

## 2. A small second class

Suppose $b\le20$. Then $|A|\ge58$. For $Z=G\setminus D(A)$ and $s\in Z$, the translate $A-s$ misses $A$. The [two missing translates](tight.md) calculation forces at least 24 points of $A-s$ into $H$, except at the involution where it forces 22. Two distinct shifts cannot both be the involution. The translates for any two distinct shifts in $Z$ overlap in at least $24+22-44=2$ points. Hence $D(Z)\subseteq D(A)$. Since $A\subseteq Z$, equality holds and $Z$ is sum-free.

For any $d\in D(A)$, take two witnesses in $A$. Both avoid 91. Applying the same argument to these shifts gives at least $24+24-44=4$ representations of $d$ as a difference in $A$, hence in $Z$. This also holds directly for $d=0$. Removing 91 destroys at most two representations of any nonzero difference. Every permitted sign outside $Z$ is therefore still excluded from a sum-free extension. So $Z$ with 91 removed is maximal among the permitted signs.

[The cover check](../../threshold/check.py) finds two possibilities up to units, testing both choices for 91. Put $B'=B\setminus Z$ and $C'=C\setminus Z$. The two sizes sum to at least $138-|Z|$ and neither exceeds 40. Thus $|B'||C'|\ge40(98-|Z|)$. The [coset covers](residues.md) give smaller upper bounds.

| Modulus | Residues of Z | Size | Upper bound | Required |
| ---: | --- | ---: | ---: | ---: |
| 14 | 2, 3, 7, 11, 12 | 65 | 1,240 | 1,320 |
| 26 | 2, 3, 7, 8, 13, 18, 19, 23, 24 | 63 | 1,336 | 1,400 |

## 3. The balanced search

Suppose $b\ge21$. [The catalogue](../../residues/parity.cpp) now includes maximal sets with 20 signs. Its three even roots give 904,262, 88,593 and 233,977 raw rows. [A second search](../../tests/check_residue_catalogue.cpp) agrees on all 1,226,832 rows before removing unit copies. There are 6,542,961 different positions of the 20-sign sets. The all-odd set is included separately.

Extend $A,B$ to maximal sets $U,V$ independently. Normalize $U$ only. The numbers of first sets are 2,805 at 70 and 5,768 at 69. Use all relative positions of $V$. From here on sizes of supersets count signs.

[The pair search](../../threshold/check.cpp) requires $s=|U\cup V|\ge a+b\ge\lceil 2T/3\rceil$, $s+|V|\ge T$ and a sum-free set of at least $T-s$ signs outside the union. Use the [earlier deletion bounds, weights and branching](residues.md). A search limit passes an undecided pair to the next test. For $c>0$ the cap on the peak of $A,B$ is now
$\min(21,\lfloor359/c\rfloor)$ away from 91 and $\min(21,\lfloor360/c\rfloor)$ at 91. For $c=0$ use 21. Subtract the difference of these caps from the entry for 91 before applying the uniform tests. Each deletion changes the shifted count by the same amount as the true count.

A clique on compulsory common differences is an arbitrary $X$. **It still uses the bound 728.** The checks modulo 14 and 26 also apply without change. For the next tests on actual pair intersections the code can safely relax 719 to 720 or 728.

## 4. Do not lose the interior of the third class

When $c\ge20$, test every possible maximal superset $W$ of $C$ in the catalogue, including the all-odd set. When $c<20$, [the extension search](../../threshold/outside.hpp) imposes two lower bounds at once. A full $W$ must have size at least $c$ and at least $q=T-s$ of its signs must be outside $U\cup V$. Enumerate even subsets, then maximal compatible odd cliques subject to both bounds. Check that no even sign could still be added.

A cheaper preliminary test uses a superset $W_0$ of just the exterior part of $C$. It runs on the exterior signs only. It must allow **two** kinds of loss.

* At most $s-a-b=c-q$ signs of the union are assigned to neither $A$ nor $B$. This includes any signs of $C$ inside the union.
* At most $|W_0|-q$ signs can be absent from $C$ in $W_0$.

For the unique parts $U\setminus V,V\setminus U,W_0$ add these two allowances before using the weighted triple test. For a full superset $U$ paired with $W_0$ use $|U|-a$ and $|W_0|-q$. Do the same with $V$. Even one passing exterior choice triggers the **full search over all 90 signs**. A failure to extend using exterior signs alone would not suffice to exclude a full third class.

## 5. Resolve shared signs

[The final check](../../threshold/complete.hpp) first checks individual, pair and union sizes. Let $e=|U\cup V\cup W|-T$. The signs occurring in just one of the three masks have a unique possible owner. At most $e$ of these unique signs can be absent. Use pair bounds and then the [weighted loss argument](residues.md) on their residues. For each pair of shifts with $f$ triple hits let $h=\max(0,f-4)$. The demand is $h^3$. Give every incident sign $h^2$ per hit. The largest $e$ credits must cover the total demand.

If the tests still pass, take one shared sign. Try each of its possible owners in turn, removing the sign from the other masks. An unused sign is allowed in every branch. Every step decreases the number of shared signs. At a disjoint leaf also check for a five-point clique of differences forced in all three sets. Test each pair with its actual deletion allowances. These last tests only run when every preceding test passes. A surviving case with disjoint masks **stops the replay with a failure**. It cannot count as an exclusion.

## Replay at 69

The [69-sign counters](../../threshold/expected-69.json) cover all 5,768 first orbits, 1,872,426,446 ordered pairs before union tests and 40,296,036 size choices. Of 1,518,640 cases reaching compulsory differences, cliques remove 370,232, the order-14 test removes 365 and the order-26 test removes 43,628. The remaining 1,104,415 third-class checks consist of 1,092,762 listed cases and 11,653 small cases. Of the latter, 1,752 need the full extension test. The search reports 24,926 ambiguous triples, 494,339 branch points, maximum depth 14 and zero unresolved leaves.

The original run used first indices 0 through 4 modulo 6 and split the remaining part into 5 and 11 modulo 12. These seven sets partition the 5,768 indices. Parts 2 and 4 used an OpenMP dispatcher that split the second catalogue into blocks and scheduled the same third-class calls separately. The packaged driver uses equal moduli throughout and no OpenMP. Compare the aggregate counters, taking the maximum of the depths. The two catalogue enumerators agree on the inputs. The balanced search at 69 has one full computational verification. A second pass through the first stage recorded all 1,104,415 inputs to the third-class test in order. It reproduced the aggregate counts through the split into listed and small cases. A separate replay of the last five first-set indices matched the corresponding records byte for byte. This check stops before the third-class search.

## Replay at 70

The [counters](../../threshold/expected-70.json) record 876,063,543 pairs before union tests. There are 11,410,319 size choices, of which 125,191 reach the compulsory difference tests. Cliques exclude 64,360, followed by 670 and 5,363 exclusions modulo 14 and 26. This leaves 54,678 rows with a listed third set and 120 below the catalogue threshold. Of those 120, twenty need a full extension search. Twenty-four triples require branching on shared signs. There are 699 branch points, with maximum depth eleven. No unresolved triple remains.

An additional check at the exploratory stage used weaker pair bounds. It visited all 25,776,626 maximal extensions of 76 small cases. The recorded replay uses the sharper bound and has different counters.

[The controls](../../tests/threshold_controls.cpp) compare 6,000 small pair decisions to direct enumeration with a separate allowance at 91. They test 100 exterior subsets and 24 full searches, including cases where interior signs are indispensable. These small tests guard against losing a case. They do not certify the full enumeration.
