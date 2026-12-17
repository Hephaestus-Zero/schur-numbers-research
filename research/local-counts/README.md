# Counting Schur colourings near a given partition

How many proper six-colour partitions of [1,545] can we reach by changing
at most two sites of a given partition? For [one example](product.txt)
the answer is **4,926**, including the original partition. The first
three terms of its counting polynomial explain the answer.

$$
P_w(x) = 1 + 99x + 4826x^2 + \cdots
$$

The exponent counts changed sites. The coefficient counts partitions at
**exactly** that distance. Adding the coefficients through degree two
gives the size of the radius-two ball. A nearby partition counts once,
however many orders of edits produce it. Only the final colouring has to
be proper.

This note derives the polynomial, explains when we may ignore colour
names, and gives a [runnable counter](local_count.py). The numerical
results are computational checks. The general counting arguments below
are mathematical proofs in prose.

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

## Reproduce the 545-site examples

**EMPIRICALLY VERIFIED.** Both references have smallest class size 62.
The table reports the full neighbourhood counts. The last column includes
the reference and every distance from one through ten.

| Reference | Exactly 1 | Exactly 2 | Exactly 3 | At most 10 |
|---|---:|---:|---:|---:|
| [First catalogue word](catalogue.txt) | 92 | 4,173 | 124,423 | 7,196,949,549,086 |
| [Least colour in each list](product.txt) | 99 | 4,826 | 154,500 | 14,536,429,105,821 |

The first reference is the first data line at [revision 3896add](https://github.com/mysticflounder/schur-numbers-research/tree/3896add28082a3916ad1acd1c7db01abc3c26e85) of
[all-545-words.txt](../all-545-words.txt). The second uses
[box.txt](../independent-site-family/box.txt). The two words are included
here to keep the examples reproducible if the source files change.

From this directory, using Python 3.10 or later with no third-party packages,
run

```sh
uv run --no-project python local_count.py catalogue.txt 10
uv run --no-project python local_count.py product.txt 10
uv run --no-project python test_local.py
```

Compare with [catalogue.csv](catalogue.csv) and [product.csv](product.csv).
For another reference, supply a file containing one word using all six
digits 1 through 6, with one digit per positive integer. The length is
inferred from the word. The Python function `count(word, radius)` also
supports smaller palettes of positive single-digit labels.

These counts measure local freedom around a specified reference. Two
balls may overlap, so their sizes cannot simply be added. A large ball
also gives no assurance of an extension to the next integer.
