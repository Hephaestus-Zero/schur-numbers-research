# Counting Schur colourings near a given partition

Given one Schur partition, how many others can we obtain by changing
only a few sites? The answer measures how much freedom there is near that example. It also gives
a lower bound on the total number of partitions at the same length,
even when listing all the neighbours would be impractical.

The method works for any number of colours $k$ and interval $[1,n]$.
Fix a proper partition $[w]$ into $k$ nonempty sum-free classes. Sum
over all proper partitions $[v]$ of the same interval into $k$ nonempty
classes, including the reference itself.

```math
P_w(x) = \sum_{[v]} x^{d([w],[v])}.
```

Here $d$ is the fewest sites that differ after aligning the colour names.
The coefficient of $x^r$ counts partitions at exactly that distance.
Summing through degree $R$ counts the whole radius-$R$ ball. For any
$k$, the calculation uses the same rule at each site. Keeping its colour
has weight 1 and each of the other $k-1$ colours has weight $x$.
The Schur constraints determine which choices can occur together.
The [distance argument below](#what-distance-means) explains when
counting labelled choices gives the desired partition counts directly.

For example, how many proper six-colour partitions of $[1,545]$ differ
from [this reference](product.txt) in at most two positions? The first three
terms give the answer.

```math
P_w(x) = 1 + 99x + 4826x^2 + \cdots
```

There are **4,926** partitions in the ball, including the reference.
A partition counts once however many orders of edits produce it.
Only the final colouring has to be proper.

This note derives the polynomial, explains when we may ignore colour
names, and gives a [runnable counter](local_count.py). The numerical
results are computational checks. The general counting arguments below
are mathematical proofs in prose.

The [radius-22 counts](#two-disjoint-balls-through-radius-22) use a
separate computation. The [catalogue comparison](#counting-across-many-references)
explains how to combine recorded neighbourhoods without double-counting.

## What distance means

A proper Schur colouring of $[1,n]$ has no monochromatic sum $a+b=c$
in the interval, including doubles such as $2+2=4$. A partition forgets
the names of the colours. For two words using the same $k$ colours put

```math
d([w],[v])=\min_{\pi\in S_k}\#\{i:w_i\ne\pi(v_i)\}.
```

A global swap of two colour names costs zero. Positions stay fixed.
In particular the count does not identify words under dilation or reversal.

**PROVEN.** If the smallest class of $w$ has size $s$ and $R<s$, counting
labelled words within Hamming distance $R$ of $w$ counts each nearby
partition exactly once, at its minimum distance.

*Proof.* Every class of $w$ retains at least one site, so every word in
the ball uses all $k$ colours. Suppose both $v$ and $\pi(v)$ lie in the
ball for some nonidentity permutation. The words $w$ and $\pi^{-1}(w)$
are then each within $R$ of $v$. Yet the permutation moves at least two
classes of $w$, so their distance is at least $2s>2R$. This contradicts
the triangle inequality. Existence of a representative for each partition
in the ball follows from the definition of the minimum. ∎

The program enforces this sufficient radius condition. At larger radii a
labelled count can overcount partitions. Dividing by $k!$ does not fix
the problem because different orbits can meet the ball in different sizes.

## Independent lists give a product

Give each site $i$ a list $L_i$ of allowed colours containing $w_i$.
If every choice from the lists is proper, the labelled Hamming polynomial for this
family is

$$
F_w(x)=\prod_{i=1}^n \bigl(1+(|L_i|-1)x\bigr).
$$

**PROVEN.** The constant term of each factor chooses the old colour.
Each alternative contributes one copy of $x$. Multiplication chooses
one colour per site and adds the exponents, so a choice with $d$ changes
contributes exactly once to the coefficient of $x^d$. ∎

Through degree $R<s$, these are also the counts of distinct partitions
with a representative in the family at that distance. Higher coefficients
still count labelled choices and need separate justification for use with
unlabelled partitions.

The [independent-site family](../independent-site-family/) has 455
singleton, 88 binary and two ternary lists. Taking the least colour at
each site gives [product.txt](product.txt). Within this family,

$$
F_w(x)=(1+x)^{88}(1+2x)^2.
$$

For two changes, the possibilities are two binary sites, one of each
kind, or both ternary sites. They contribute
$\binom{88}{2}+88\cdot 4+4=4184$. The full sphere has 4,826 partitions.
The difference of **642** comes from choices outside these lists.

## Why a list of legal single edits is insufficient

Consider the proper three-colouring `121313223` of [1,9]. Each class has
size three, so radius two is within the proven range.

* Changing site 1 to 3 and changing site 7 to 3 each work alone. Together
  they make $1+6=7$ monochromatic.
* Changing site 4 to 1 fails because $1+3=4$ becomes monochromatic.
  Changing site 1 to 3 as well gives the proper word `321113223`.

There are five legal single edits and fifteen proper two-site changes.
The [test suite](test_local.py) checks $1+5x+15x^2$ through degree two
by enumerating all three-colour words of length nine, identifying colour
permutations, and minimizing distance directly.

## The full neighbourhood polynomial

Start with all colours available at every site. For each sum and each
colour $c$, forbid the event that all **distinct** sites of the sum take
$c$. A double gives a two-site constraint. Track the cost of an assignment
to site $i$ with weight 1 for $w_i$ and $x$ for every other colour.

We only need degrees zero through $R$. All costs are nonnegative, so
terms of higher degree can be dropped after each operation. The code uses
integer coefficient arrays. It makes no floating-point approximations.

### 1. Eliminate changes that cannot fit in the radius

Suppose we want to give site $i$ a new colour $c$. In every sum through
$i$ whose other sites already have colour $c$, at least one of those
other sites must also change. Call those other sites a blocker. For a
double the blocker may be a singleton.

**PROVEN.** Finding $R$ pairwise disjoint blockers for this change
requires at least $R+1$ changed sites including $i$. The option can
therefore be deleted. A greedy scan suffices. Missing a larger disjoint
collection only leaves extra work for the next step. ∎

### 2. Propagate forced choices

Discard a forbidden event as soon as any participant excludes its colour.
Remove participants already forced to that colour from the event. If one
participant remains, delete that colour from its list. If no participants
remain, the event is unavoidable and the branch contributes zero. Repeat
until the lists stop changing.

### 3. Multiply independent components and add alternatives

Connect sites appearing together in a remaining forbidden event. Distinct
connected components can be solved separately. For an isolated site the
factor is the sum of its remaining colour weights. For instance, if the
original colour is excluded and two alternatives remain, the factor is $2x$.

Within a component, choose a site and branch once for each remaining
colour. Fix its list to that singleton and propagate again. The code
charges the site's weight when it leaves the constraint graph, so it
is charged exactly once.

**PROVEN.** Components have disjoint sites and no constraint spans two
components. Their choices combine freely and their costs add, so their
polynomials multiply. Branches for distinct colours at one site are
disjoint and exhaustive, so their polynomials add. Every branch fixes a
previously undecided site. Induction on the number of undecided sites,
with the isolated-site factors as the base case, proves the resulting
coefficients are exact through degree $R$. ∎

The radius bound controls correctness under colour renaming. It does
not guarantee fast computation. Large connected components can still
require exponentially many branches.

## Reproduce the 545-site examples through radius ten

**EMPIRICALLY VERIFIED.** The first two references have smallest class
size 62. The first word in the second catalogue has smallest class size
64. The table reports the full neighbourhood counts. The last column includes
the reference and every distance from one through ten.

| Reference | Exactly 1 | Exactly 2 | Exactly 3 | At most 10 |
|---|---:|---:|---:|---:|
| [First catalogue word](catalogue.txt) | 92 | 4,173 | 124,423 | 7,196,949,549,086 |
| [Least colour in each list](product.txt) | 99 | 4,826 | 154,500 | 14,536,429,105,821 |
| [First word in the second catalogue](../all-545-words-2.txt) | 87 | 3,735 | 105,503 | 4,348,716,436,829 |

The first reference is the first data line at [revision 3896add](https://github.com/mysticflounder/schur-numbers-research/tree/3896add28082a3916ad1acd1c7db01abc3c26e85) of
[all-545-words.txt](../all-545-words.txt). The second uses
[box.txt](../independent-site-family/box.txt). The two original words are included
here to keep the examples reproducible if the source files change.

From this directory, using Python 3.10 or later with no third-party packages,
run

```sh
uv run --no-project python local_count.py catalogue.txt 10
uv run --no-project python local_count.py product.txt 10
uv run --no-project python test_local.py
```

Compare with [catalogue.csv](catalogue.csv) and [product.csv](product.csv).
For the third row, take the first data line of the second catalogue at
[revision 5aaf76e](https://github.com/mysticflounder/schur-numbers-research/blob/5aaf76e61dc674eca6d8048b78fa81ecf0692b6a/research/all-545-words-2.txt)
and call the same counter from this directory.

```sh
uv run --no-project python - <<'PYTHON'
from pathlib import Path
from local_count import count

lines = Path("../all-545-words-2.txt").read_text().splitlines()
word = next(line for line in lines if line and not line.startswith("#"))
coeff = count(word, 10)
print(*coeff[1:4], sum(coeff))
PYTHON
```

For another reference, supply a file containing one word using all six
digits 1 through 6, with one digit per positive integer. The length is
inferred from the word. The Python function `count(word, radius)` also
accepts palettes of two to nine distinct positive single-digit labels.
The digit convention belongs to this implementation. The polynomial
and recurrence have no nine-colour limit.

## Two disjoint balls through radius 22

**EMPIRICALLY VERIFIED.** The two original references are 410 sites
apart after minimizing over all 720 colour permutations. Their balls
of radius 22 are disjoint by the triangle inequality, since 44 < 410.
This is a case where we can add two local counts directly.

| Reference | Exactly 22 changes | At most 22 changes |
|---|---:|---:|
| [Catalogue](catalogue.txt) | 498,048,595,082,204,874,974 | 729,772,972,627,050,626,618 |
| [Product](product.txt) | 2,722,866,680,060,390,004,151 | 3,837,799,940,547,831,398,716 |

Together the two balls contain **4,567,572,913,174,882,025,334**
distinct partitions. The counts include proper simultaneous changes
even when no ordering of the individual edits stays proper.

### How the larger counts were obtained

**EMPIRICALLY VERIFIED.** A separate check identified 447 fixed sites
for the catalogue reference and 422 for the product reference.
For each set it ruled out every proper colouring that disagrees on
anywhere from one to 22 of those sites, allowing arbitrary changes everywhere
else. The check grouped disagreements by their original colours and
used disjoint blockers and forced assignments to eliminate possibilities.
A site frozen under single edits alone would not justify this step.

Any word in the ball has at most 22 disagreements on the fixed sites,
so it must have zero there. This lets us start the polynomial calculation
with singleton lists at those sites. Both runs matched every coefficient
in the original CSV files through degree ten. The fixed-site checks and
the restricted runs are separate research computations. The files here
reproduce the radius-ten table and do not include those checks.

## Counting across many references

**EMPIRICALLY VERIFIED.** At [revision 5aaf76e](https://github.com/mysticflounder/schur-numbers-research/tree/5aaf76e61dc674eca6d8048b78fa81ecf0692b6a/research),
the [first catalogue](../all-545-words.txt) and
[second catalogue](../all-545-words-2.txt) contain 147,001 and 2,174
distinct canonical words respectively, with no overlap. The separate
[neighbourhood journal](../neighborhood-545/) records 3,206,516 distinct
words from an incomplete search around 778 seeds. Comparing full
canonical words gives the following counts.

| Collection | Words | Also in the journal |
|---|---:|---:|
| First catalogue | 147,001 | 401 |
| Second catalogue | 2,174 | 4 |
| Both catalogues | 149,175 | 405 |

The union contains **3,355,286 recorded partitions** because
149,175 + 3,206,516 − 405 = 3,355,286. The journal excluded the original
10,611-word seed catalogue. The 405 matches are with the later, expanded
catalogues. The linked journal note gives its checksum and sample data.
The full journal is required to reproduce the overlap count.

The polynomial counts every proper partition in a ball around one
reference. The journal records only the neighbours visited during a
search. Neither its union with the catalogues nor the two balls above
enumerates all partitions of [1,545]. A local count alone gives no
assurance of an extension to the next integer.
