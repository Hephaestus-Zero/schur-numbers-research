# Four splits without the five-colour Schur bound

**EMPIRICALLY VERIFIED, conditional on the cyclic graph checks below.**
In a proper six-colouring through 546, at least four of the 272 pairs
{a,546−a} with 1 ≤ a ≤ 272 must have different colours. The calculation
uses no external Schur or Ramsey bounds. This removes the five-colour
Schur premise for the cases with at most three splits. The separate
[calculation through five splits](../five-splits-546/) still uses that
premise. The upper bound S(6) ≤ 545 remains open.

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 161 and the graph and
coverage checks.** A separate [162-site extension](threshold.md) weakens
the numerical input for the full six-split calculation from S(5) ≤ 160
to S(5) ≤ 161. It does not exclude the cases with six or more splits.

The new steps are an endpoint rule and a direct enumeration of triangle
labels. The finite exclusions use two unmodified graph checkers from
[Eşer's package at 164eb8b5](https://github.com/Hephaestus-Zero/schur-numbers-research/tree/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546).
There is also a [pen-and-paper proof for at most two splits](two.md).
The [Lean status](lean-status.md) records the formalized lemmas, the
unconditional lower bound of three mixed pairs, and the remaining graph
obligations.

## The endpoint lemma

Let M = 3q for a positive integer q. Write d(z) for the smaller of the
nonnegative residues of z and −z modulo M. A proper colouring of 1,…,M
forbids a monochromatic sum, including equal summands. Write L for the
colour of M. A label a with 1 ≤ a ≤ ⌊M/2⌋ is *split* when the colours at
a and M−a differ, and *matched* otherwise. At each label **choose a if
its colour differs from L**, and choose M−a otherwise. This always avoids
L since a + (M−a) = M. Write A for the chosen colour at q.

**PROVEN (pen-and-paper).** If m ≠ q is a label and all labels in

    O(m) = {m, d(m+q), d(m−q)}

have chosen colour A, then m is split.

Suppose m is matched, so both m and M−m have colour A. Let p ∈ {q,2q}
be chosen at q. If p + t < M for either t ∈ {m,M−m}, neither endpoint of
the label d(p+t) can have colour A. The sums forbidding them are
p + t and p + (M−p−t) = M−t. But d(p+t) belongs to O(m) since p ≡ ±q
and t ≡ ±m. Thus p ≥ M−m, forcing p = 2q and m > q since m ≠ q.

Put x = m−q and y = 2q−m. These are positive labels below q in O(m).
Neither x nor y can have colour A, since x + (M−m) = y + m = p.
Our choice of endpoints now forces x, y and q all to have colour L.
This contradicts x + y = q, including the case x = y at the midpoint.

The set O(m) consists of the unsigned labels of a coset of the subgroup
{0,q,2q}. Each of its members gives the same set by translation or
negation. Therefore every member would have to be split. Multiplication
by any unit modulo M permutes these sets and fixes the unsigned label q.
This allows the test on normalised graph cases. The endpoint rule itself
is applied only in the original word.

## From a word to graph cases

**PROVEN (pen-and-paper).** At M = 546, the projection colours the edges
of the complete graph on ℤ/546 with at most five colours, using the chosen
colour of d(v−u) for edge uv. Label 182 must split by 182 + 182 = 364.
Every monochromatic triangle has at least two split edges, counted with
multiplicity. Indeed, let r,s,t be its three cyclic gaps. If r and s are
matched, all four sites r,M−r,s,M−s have the triangle colour. Either t or
M−t also has this colour, contradicting r + t = M−s or r + s = M−t.
This is the [two-split argument](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/proof.md#1-a-cyclic-graph-with-five-colours).

Assume at most three splits. Enlarge the support to three labels if
necessary. The two-occurrences condition persists. For a colour i its
*core* consists of the unsigned labels of all edges in monochromatic
i-triangles. The graph checkers need these exact cores, with empty colours
allowed. Here is why [cores.py](cores.py) covers them.

1. Take one support per orbit under multiplication by units modulo 546,
   folding signs. Partition that support by the chosen colours. Colour
   names can be permuted. A colour absent from it has empty core.
2. For a block P, let T(P) contain all nonzero d(a±b) for a,b in P,
   allowing a = b. Every core label outside the support lies in T(P)
   because a triangle containing it has both remaining labels in P.
   Try every subset E of these possible outside labels.
3. Reject T(E) intersecting P ∪ E. Such an intersection would give a
   monochromatic triangle with at most one support occurrence. The core
   for this block must be E ∪ (P ∩ T(P ∪ E)). Indeed each label of P in
   a monochromatic triangle is a third label formed from the other two,
   and any such nonzero third label in P makes a triangle of this colour.
4. Keep pairwise disjoint cores, discard empty blocks and identify tuples
   under colour permutations and unit multiplication. These operations
   preserve the graph problem. The endpoint test below needs no fixed
   correspondence to an original support representative.

## Finite checks

**EMPIRICALLY VERIFIED.** The 36,585 three-label supports containing 182
give 659 support orbits. [audit.py](audit.py) independently generates
the possible exact sets of monochromatic triangle types, including the
compulsory (182,182,182) type. It combines types sharing a label, tries
all partitions of the resulting components into colours and checks the
induced triangle types for equality with the proposed set. It agrees
with the direct enumeration on all 57,819 distinct core tuples over
these support representatives, before reducing the cores themselves
under units.

After that reduction both implementations of the
[cyclic graph checks](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/cyclic.md)
receive the same 42,998 cases. The first reads both signs of every core
label. The second reads unsigned labels. Both exclude exactly 42,910
cases and leave the same 88. Stage numbers refer to each implementation's
own output.

| Checker | Stage 1 | Stage 2 | Stage 3 | Open |
|---|---:|---:|---:|---:|
| five/cyclic.cpp | 40,063 | 0 | 2,847 | 88 |
| tests/cyclic_check.cpp | 40,064 | 214 | 2,632 | 88 |

Every row in [exceptions.csv](exceptions.csv) records a remaining case
and an O(m) entirely in the core of the colour of 182. In 82 cases the
set is {91,273}, containing the necessarily matched midpoint. In six
cases the set contains three distinct labels outside 182. At least one
is matched, because 182 already accounts for one of at most three splits.
Thus all 88 contradict the endpoint lemma for **every** possible support
giving that core. The example support in the CSV is only for orientation.

This conclusion relies on the graph arguments and their executable
implementations. Neither the enumeration nor the graph checks have been
certified in Lean here.

## Replay

Use Python 3.10 or newer and a C++20 compiler. Set `PACKAGE` to
`research/schur-546` from the
[pinned source archive](https://codeload.github.com/Hephaestus-Zero/schur-numbers-research/tar.gz/164eb8b51208766d977239b4d5362db397e995bb).
The archive used here had SHA-256
`35429e1ffb9a0480798889e7ee83c9df28c9d8e26174582ab531cdb487bd755f`.
The driver checks the eight source files against [SHA256SUMS](SHA256SUMS)
and compiles both programs with `-std=c++20 -march=native -O3`. Run
from the repository root with an executable temporary directory.

```sh
dir=research/five-split-strengthening
uv run --no-project --offline python -B "$dir/audit.py"
uv run --no-project --offline python -B "$dir/replay.py" "$PACKAGE" --jobs 4
```

The default replay compares the generated witnesses to the CSV. Use
`--out PATH` to write a fresh copy instead. Use `--dump-folded PATH` to
save all 42,998 unsigned checker inputs.

An independent [C++ check](direct-check.cpp) visits every support without
first taking orbit representatives. **EMPIRICALLY VERIFIED.** Its
4,800,363 support, partition and core choices produce exactly the
2,791,516 distinct core tuples obtained by expanding the 42,998 input
rows by units. It also recovers the count of 82 two-label and six
three-label coset witnesses among those rows. It checks the input
coverage and coset counts separately from the graph exclusions.

```sh
mkdir -p scratch
uv run --no-project --offline python -B "$dir/replay.py" "$PACKAGE" --dump-folded scratch/folded.txt
c++ -std=c++20 -O3 "$dir/direct-check.cpp" -o scratch/direct-check
scratch/direct-check < scratch/folded.txt
```

## The numerical input for five splits

The [162-site test](threshold.md) examines a separate strengthening of
the upper limit on the five-colour Schur number needed for the full
five-split calculation. It is independent of the four-split lower bound
above.
