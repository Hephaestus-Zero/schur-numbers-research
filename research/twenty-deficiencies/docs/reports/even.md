# Seventeen even deficiencies if a colour misses the even steps

Let $w$ be a six-colouring of 1 through 546 with no monochromatic sum, including equal summands. Use [the matched-site definition](residues.md). Suppose **any one colour is absent from all 273 positive even steps**.

**At least 17 of the 45 labels $2,4,\ldots,90$ are deficient.** The conclusion also holds if all even residues occur as differences of good residues of a single colour. This argument works for both choices of the terminal colour relative to 182 and 364. It uses no input about the five-colour Schur number.

[The Lean proof](../../lean/Residues/Even.lean) gives `Even.from_word` and `Even.from_differences`. [The audit](../../lean/AuditEven.lean) restates the result for a word and the explicit list of even labels. Run `./scripts/check_even.sh --replay` from the package root.

## Proof

Write $E$ for the subgroup of 91 even residues modulo 182. If all of $E$ belongs to the difference set of one good colour, [the lift argument](residues.md) excludes that colour on every even step. Call the absent colour $a$. The colours at 182 and 364 are different by doubling. Both are present on even steps. Good even labels can therefore use at most three colours, since their repeated matches cannot have either of those two colours or $a$. Write $B,C,D$ for the three sets of good even residues in descending order of sizes $b,c,d$. All three sizes are even because the classes are symmetric and contain neither 0 nor 91.

A translate of one class intersects a second class at most four times. Indeed, the differences of the intersection avoid those two colours and $a$, so the fifteen-point window argument applies. Only shifts in $E$ can contribute. Summing over all shifts gives

$$bc\le 4\cdot91=364.$$

For $s\in B$, the translate $B-s$ is disjoint from $B$ and meets $C,D$ in at most four points each. This gives

$$2b+c+d\le91+4+4=99.$$

The same inequality is immediate if $B$ is empty. Suppose $b+c+d\ge58$. Then $20\le b\le41$ and $c\ge(58-b)/2$. Using that $c$ is even, the six possible ranges for $b$ now contradict $bc\le364$.

| Range of b | Minimum c | Lower bound on bc |
| ---: | ---: | ---: |
| 20–21 | 20 | 400 |
| 22–25 | 18 | 396 |
| 26–29 | 16 | 416 |
| 30–33 | 14 | 420 |
| 34–37 | 12 | 408 |
| 38–41 | 10 | 380 |

At most 57 of the 91 even residues are good. The remaining 34 or more include 0 and at most two residues per deficient even label. This forces at least 17 such labels.

## Consequence for a dense search

With eight or fewer deficient labels every colour must occur on some even step. For each good class $A$, at least one even residue is absent from $A-A$. In particular no class contains 46 odd residues. Two subsets of size 46 in the same parity class always meet after an even translation.
