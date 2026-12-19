# At most ten at the shift by 91

Let $A$ and $B$ be [good residue classes](residues.md) of different colours for a proper six-colouring through 546. Suppose at most eight of the labels $1,\ldots,90$ are deficient. Then

$$
|A\cap(B-91)|\le 10.
$$

This covers the unique nonzero shift of order two in the group of order 182. There is no restriction on the number of mixed pairs or on the colours at 182 and 364 relative to the last colour. The [general question about eleven](https://github.com/mysticflounder/schur-numbers-research/blob/a3abd5ab5819bc6da4421332e791270375c9168b/research/obstruction-closure-matrix/README.md#restrictions-across-rows) includes all other shifts and remains open.

**Status.** [Involution.ten](../../lean/Residues/Involution.lean) proves the reduction from the word, with a single finite premise named `Exclusion`. [The audit](../../lean/AuditInvolution.lean) expands that premise. The finite verification is an exhaustive Python and C++20 computation outside Lean. It uses the [26-edge path bound](paths.md), so it is independent of the [stronger SAT bound](edges.md).

## Why six signs suffice

The colours at 182 and 364 differ and cannot occur on good labels. Write $A,B,C,D$ for the other four classes. Empty classes are allowed. The classes are disjoint, symmetric under negation, sum-free and omit zero. Write $\Delta(S)$ for all nonzero differences of elements of $S$.

* No nonzero difference belongs to all four difference sets. Otherwise a two-point set would avoid all four colours on its lifted differences.
* If all differences of a set belong to the difference sets of the same three classes, that set has at most four points.

These are the two lift bounds in [Lifts.lean](../../lean/Residues/Lifts.lean). We may drop 91 from the classes. All other nonzero residues come in pairs of opposite signs labelled 1 to 90. At most eight signs are uncovered, since the symmetric uncovered residue set has size at most 17.

Put $Y=A\cap(B-91)$. This set is symmetric because $91=-91$. It contains neither 0 nor 91. If it has more than ten points, it contains six opposite pairs. Select those twelve points as $X$. No two differ by 91, since that would put a point in both $A$ and $B$. Thus the projection $P$ of $X$ modulo 91 still has twelve points. For $x,y,z\in X$ an equality $x+y=z$ is impossible in $A$. An equality $x+y=z+91$ is impossible in $B$, since $(x+91)+(y+91)=x+y$. Thus $P$ is sum-free.

## Normalize the projection, then lift

A sum-free subset of a finite group has size at most half its order, by translating by one of its own elements. If $P$ contained no unit modulo 91, it would lie in the union of the subgroups of orders 13 and 7. Each intersection is sum-free, giving at most $6+3<12$ points. Multiply by a unit so that $P$ contains 1. This is a symmetry of the residue problem. Every unit modulo 91 lifts to a unique odd unit modulo 182, fixing 91.

[The generator](../../profiles/involution.py) builds six increasing signs from 1 to 45 starting with 1. On inserting $i$, forbid $2i$, $46i$ and all $i\pm j$ for previous signs $j$, up to sign modulo 91. Here 46 is the inverse of 2. These rules reject exactly the new sums, including repeated summands. Among unit images still containing 1, retain the smallest sign mask. It suffices to invert each unit present in the support, since negation does not change a sign mask.

Each projected sign $i$ lifts to the pair $\pm i$ or the pair $\pm(i+91)$. Exchanging $A$ and $B$ translates $X$ by 91 and reverses all lift choices. Fix the first lift and try all 32 remaining choices. This gives 166,009 rooted supports, 34,582 normalized supports and 1,106,624 lifts.

## Colour the differences, then extend to every remaining sign

For each sign $i$ occurring as a difference in $X$, let $w_i$ count unordered pairs of that difference. Each pair $\pm x$ contributes once to sign $2x$. Two opposite pairs $\pm x,\pm y$ contribute twice to $x+y$ and twice to $x-y$. There is no edge of sign 91. At least 26 edges must be deficient. The eight largest weights must therefore sum to at least 26. Exactly 554,204 lifts meet this necessary condition.

[The C++ search](../../profiles/involution.cpp) initially puts $X$ in $A$ and $X+91$ in $B$. Each difference label of $X$ is then either deficient or in $C$ or $D$. Assign these labels in decreasing weight order. Reject when even the largest weights still available for holes cannot cover the outstanding demand. Exchange $C,D$ so the first coloured difference is in $C$. Track the red and blue degrees at one vertex from each opposite pair. A degree exceeds four only if the corresponding neighbourhood violates the three-class bound. The sum of degree products over the six representatives is at most 66 by the ordered path argument, since opposite vertices have equal degrees.

At every step require sum-freeness and reject a difference present in all four classes. In any triple intersection $F$ of difference sets, reject the six signs $u,v,2u,2v,u+v,u-v$ together for distinct $u,v$ in 1 through 90. They give the forbidden five points $0,\pm u,\pm v$. Repeated signs in this list do not affect the argument.

Every surviving assignment is extended over **all** remaining labels. For a proposed class $S$, let $F$ be the common differences of the other three. A sign $i$ cannot be added to $S$ if

* $i\in\Delta(S)$ or $2i\in S$, by sum-freeness, or
* $2i\in F$ or $i\in S+F$, by the four-class prohibition.

The second test uses symmetry, since the new differences include both $i-s$ and $i+s$. A label with no remaining colour must spend one hole. Choose a label with the fewest remaining colours, trying each such colour and also a hole when available. A surviving branch would fail the verification. The initial limit returns the **whole lift** for unrestricted replay. All 68 returned lifts were excluded in that replay.

## Reproduction

Use Lean 4.37.0, Python 3.10 or later and a C++20 compiler with unsigned 128-bit integers. Run from the package root with an existing scratch directory in `TMPDIR`.

```sh
./scripts/check_involution.sh --replay
python3 tests/check_involution.py
c++ -std=c++20 -O2 tests/involution_controls.cpp -o "$TMPDIR/involution-controls"
"$TMPDIR/involution-controls"
python3 profiles/involution.py --jobs 6
```

Use `--keep NEW_DIRECTORY` on the last command to keep all inputs, residual cases and diagnostic logs. No SAT solver is needed. The six axiom checks and both Lean replays passed. Nanoda checked 3,057 declarations. The independent support test checks every five-element extension of the root and 29,920 individual weight calculations. The C++ controls include 36,000 comparisons of the domain test with direct residue arithmetic.

The search counters including repeated work on the 68 retries are 75,733,667,310 partial assignments, 36,519,070 visits to complete difference assignments passing the path test, and 810,998,150 calls to the extension search. The counts are reproducibility checks. No precomputed exclusion table is read.
