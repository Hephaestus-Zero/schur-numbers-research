# Two eight-point slices of order 14 are impossible

Consider any proper six-colouring through 546 with at most eight deficient labels among 1 through 90. Omit 0 and 91 from the good classes. **At most one colour has eight or more points in any coset of the subgroup of order 14.** In particular, an intersection of two translated classes of different colours has at most seven points in each such coset.

The [earlier computation](profiles.md) handles the case in which 364 has the final colour. The [result with at least 22 deficiencies](threshold.md) already rules out the case in which neither 182 nor 364 has the final colour. Here we treat the remaining case in which 182 has the final colour. The two large slices may be in different cosets. Nothing here excludes a twelve-point intersection spread across several cosets.

**Status.** The lift, intersection, periodicity and even-step lemmas are Lean results. The reduction below, the enumeration of words and populations, and the encoding are external to Lean. All 29 final CNFs have independently checked DRAT proofs. A joint analysis with Gemini 4 Neon identified the 452-word boundary case. The calculation here resolves it by using the actual residues inside each population vector.

## Reproduction

Use Python 3.10 or later, Kissat and drat-trim on PATH. The scripts use only the Python standard library.

```sh
python3 tests/check_profiles.py
python3 tests/check_eight.py
python3 profiles/eight.py --jobs 4
```

Use `--keep NEW_DIRECTORY` on the final command to retain all CNFs, solver outputs and proofs. The controls check 120 explicit models of the local constraints. They deliberately leave out the global prohibitions. The [proof driver](../../profiles/eight.py) rejects a timeout, missing proof, incomplete population partition or failed DRAT check. There is no time limit in the driver. The two complete runs produced identical input files.

## Restrict the progression

Let $H$ consist of the fourteen multiples of 13 modulo 182. Write $A,B$ for two proposed large classes and $C,D$ for the other possible good classes. A slice of size eight has every difference in $H$ since $8+8>14$. Consequently $H$ is in both $A-A$ and $B-B$. The [lift argument](residues.md) excludes the colours of $A,B$ from the entire progression $13,26,\ldots,546$. It also implies that $A,B$ are empty in the zero coset. A nonzero difference in $H$ cannot belong to both $C-C$ and $D-D$. In each coset the three-class bound caps each of $C,D$ at four.

On the progression use colours 0 and 1 for the colours at 182 and 364. The entries at 14, 28 and 42 are then 0, 1 and 0. Use 2 and 3 for the colours of $C,D$. [The word enumerator](../../tests/check_profiles.py) checks all sum constraints including equal summands. For each word, a position of colour 2 forbids its residue up to sign modulo 14 as a difference within every slice of $C$. Obtain the restrictions for $D$ in the same way. The word also determines the good labels in the zero coset, including whether 91 is good. Differences from its good $C$ labels are forbidden to $D$, and conversely.

Let $z$ count the covered points in the zero coset with 0 and 91 omitted. Let $q$ bound the sum of a $C$-slice size and a $D$-slice size, with the slices chosen independently. The product of their sizes is at most 14 by the translate argument in [Packing](packing.md), so $q\le7$. To test whether seven remains possible, try a four-set and a three-set in both orders. Translate each to contain zero and require disjoint differences respecting the forbidden lists.

| Restriction | Words | Next test |
| --- | ---: | --- |
| $q\le6$, always $z\le4$ | 51,994 | The existing periodicity proof |
| $q=7$, $z=0$ | 680 | At most 162 covered points |
| $q=7$, $z\ge2$ | 452 | The 29 proofs below |

The first line uses precisely the two numerical premises of the [periodic argument](profiles.md). The checker regenerates all 60 ordered population pairs there. For the second, no pair of populations can cover the required 164 points. For the last, the 452 words give 28 signatures after exchanging the last two colours.

## Cover the 28 signatures

Index $H$ by $0,\ldots,13$ in units of 13. A sign in a blocked list means that neither orientation is allowed as a difference. A centre set refers to the actual good points in the zero coset, before omitting 91. The generator checks the inclusion in a family separately for each word.

| Family | Blocked in $C$ | Blocked in $D$ | Centre choices | Maximum $z$ |
| --- | --- | --- | --- | ---: |
| 0 | 1, 3, 6 | 2, 4, 5, 7 | $C$ has $\pm6$ and optionally $\pm1$. $D$ has 7 and optionally $\pm4$. | 6 |
| 1 | 1, 2, 4, 7 | 3, 4, 5, 6 | $C$ may contain $\pm4$ and 7 independently. $D$ may contain $\pm6$. Require at least one noncentral pair. | 4 |

The centre entries in this table allow extra combinations. Dropping additional blocked differences can only enlarge the search.

## Normalize the two large slices

Use the quotient modulo 13. Multiply by a unit that is 1 modulo 14 and normalizes the first large slice to residue 1 modulo 13. The Chinese remainder theorem gives this unit since the quotient is prime. This operation fixes $H$ pointwise. It is a symmetry of the residue constraints after the progression has been analysed. There is no assumption that the original word is invariant.

The second large slice has index $r$ up to sign. It cannot equal 1 by disjointness. Exchanging $A,B$ and normalizing again identifies $r$ with its inverse up to sign. This gives the three representatives 2, 3 and 5. Use the [population inequalities](profiles.md) with $q=7$ and the indicated maximum $z$. The surviving counts are

| Family | $r=2$ | $r=3$ | $r=5$ |
| --- | ---: | ---: | ---: |
| 0 | 6,439 | 199 | 375 |
| 1 | 1,275 | 0 | 25 |

The 6,439 pairs in the first entry use 161 first populations. For faster proof checking the script partitions these into ten blocks and fifteen singletons. The other four nonempty entries each give one formula. A multiset comparison checks all 8,313 pairs are present with their original multiplicities.

## Check the actual labels

For each of the 90 signs use exactly one of $A,B,C,D$ and an uncovered state. At most eight are uncovered. An auxiliary flag records a forced difference in a class whenever two of its signs have that sum or difference up to sign, including a sign added to itself. The clauses enforce sum-freeness, forbid a simultaneous nonzero difference of four classes and use [the even-step bound](even.md). For each $1\le j\le90$ the five points $0,j,2j,3j,4j$ are distinct. Hence the four steps $j,2j,3j,4j$ cannot all occur in three common difference sets.

Apply the blocked lists and choose a centre mask. When it includes 91, forbid difference 91 in that class and add the difference of 91 with each of its other members. Impose the two large slices and the four-point caps. Exact unary counters record each of the six paired nonzero slice populations in $A,B$. Each selected population forces its counts and must have a compatible partner. Thus every hypothetical word induces a satisfying assignment in at least one of the cases. The checked exclusions finish the argument.
