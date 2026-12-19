# A repeated noncentral difference without assuming a large intersection

Consider any proper six-colouring through 546. Write $A,B,C,D$ for the four [good classes](residues.md) left after excluding the colours at 182 and 364. Keep 91 if it is good. Write $H$ for the nonzero residues missing from these classes, and let
$r_P(d)=|\{x\in P:x+d\in P\}|$.

**If at most eight labels from 1 through 90 are deficient, some deficient $d$ in this very range has at least 67 starts summed over the classes and at least 23 starts in one class.** When 91 is good, these numbers increase to **73** and **25**. This does not assume an intersection of size twelve.

The argument combines an identity suggested during a joint analysis with Gemini 4 Neon, a Lean proof of the identity and a finite graph calculation. The estimates on six through twelve vertices and the final integer minimization are external to Lean.

## A sum over all shifts

For classes $A,B$ of distinct colours put $X_u=A\cap(B-u)$ and $M(X)=\sum_{d\in H}r_X(d)$. Then

$$
\sum_u M(X_u)=\sum_{d\in H}r_A(d)r_B(d).
$$

For a fixed $d$, choose a start in $A$ and one in $B$. Their displacement gives exactly one shift and one start in $X_u$. This proof works with any chosen set of directions. For all directions, including zero, the same sum is $\sum_u |X_u|^2$. [Energy.sum and Energy.second](../../lean/Residues/Energy.lean) prove both identities.

The [path count](paths.md) gives $4M(X)\ge 3|X|^2-19|X|$. Summing, using $\sum_u|X_u|=|A||B|$ and removing the contribution of zero yields a second test. For $G$ the union of the four good classes,

$$
3\sum_{d\in G} r_A(d)r_B(d)\le
\sum_{d\in H} r_A(d)r_B(d)+16|A||B|.
$$

This is [Energy.tradeoff](../../lean/Residues/Energy.lean) and has no density hypothesis. It tests the actual difference counts and so retains information lost in estimates based on class sizes alone.

## Two linear bounds from small graphs

The following are the exact minimum numbers of blank **unordered** edges under the three [graph conditions](edges.md). Each blank contributes two to $M$.

| Vertices | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum blanks | 3 | 6 | 8 | 12 | 15 | 22 | 30 |

For each proposed upper bound of $k$ blanks choose a vertex of maximum coloured degree $d$. Then $d\ge\lceil 2(\binom{n}{2}-k)/n\rceil$ and $d\le\min(n-1,8)$. After exchanging colours, its red degree is between $\lceil d/2\rceil$ and $\min(d,4)$. Enumerate all these cases. The [generator](../../profiles/energy.py) uses the same pair variables and block permutations as the twelve-point test. Every exclusion requires a DRAT proof. At each displayed minimum the program also checks an explicit graph, ignoring the auxiliary variables. No graph is asserted to come from a word.

For $n=13,14$, averaging over twelve vertices gives at least 36 and 42 blanks. For $n\ge15$ use $4M\ge n(3n-19)$. Checking these ranges gives, for every $n=|X|$,

$$
M(X)\ge 7n-40,\qquad 2M(X)\ge 27n-210.
$$

Only the 181 nonzero shifts are needed, since the classes are disjoint. The sum of the directed counts is even. Thus for $p=|A||B|$, a lower bound on $\sum_{d\in H}r_A(d)r_B(d)$ is the smallest even integer at least
$\max(0,7p-7240,(27p-38010)/2)$. Call this $L(p)$.

## Extract a single direction

Sum $L(|P||Q|)$ over the six unordered pairs of classes. Each class has size at most 91 by sum-freeness. If 91 is missing, the sizes are all even and sum to at least 164. Otherwise exactly one is odd and they sum to at least 165. For lower bounds we can reduce the total in steps of two to its minimum, preserving these parities. The objective is nondecreasing in each size. Enumerating the resulting integer quadruples gives the following minima.

| Status of 91 | Minimum | Attaining sizes |
| --- | ---: | --- |
| Missing | 27,120 | 38, 42, 42, 42 or 40, 40, 40, 44 |
| Good | 27,960 | 40, 40, 40, 45 |

For a nonzero $d$, at least one of the four $r_P(d)$ vanishes by the four-class difference prohibition. Put $R(d)=\sum_P r_P(d)$ and $E(d)=\sum_{P<Q} r_P(d)r_Q(d)$, using any order of the classes. Thus $3E(d)\le R(d)^2$. Averaging over at most 17 or 16 directions yields $E(d)\ge1596$ or $1748$, respectively. These imply $R(d)\ge70$ or $73$, with at least 24 or 25 starts in one class.

**Remove 91 even when it is missing.** For a class $P$ with $r_P(91)=0$, the sets $P,P-91,\{0,91\}$ are disjoint. No start in their union contributes to $R(91)$. If $a$ is the smallest class size, then $E(91)\le\lfloor(180-2a)^2/3\rfloor$. Subtract this upper bound *before* minimizing. The modified objective is still nondecreasing in all four sizes. Its minimum is 23,515. At most 16 noncentral directions remain, so one has $E(d)\ge1470$, $R(d)\ge67$ and at least 23 starts in one class. Reversing the direction preserves all these counts.

## Replay

```sh
./scripts/check_energy.sh --replay
python3 profiles/energy.py
python3 profiles/energy.py --solver cadical
```

Use Lean 4.37.0 and Python 3.10 or later. The Python verification needs Kissat or CaDiCaL and drat-trim on PATH. The script requests complete positive witnesses with `--modelalllits` on versions of CaDiCaL offering that option. Use `--keep NEW_DIRECTORY` to retain all graphs and certificates. All eleven axiom checks passed. Both Lean replays succeeded and Nanoda checked 2,923 declarations. The graph calculation checked 19 negative instances per solver and both solvers gave the same sharp bounds.
