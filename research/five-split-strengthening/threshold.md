# Relaxing the numerical input for the six-split calculation

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 161 and the graph and
coverage checks in Eşer's [pinned package](https://github.com/Hephaestus-Zero/schur-numbers-research/tree/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546)
and below.** Any proper six-colouring through 546 must have at least
six splits. This weakens the numerical input by one. It does not increase
the conclusion of the five-split calculation or settle S(6).

## Which part of the proof changes

For a word through 546, choose any endpoint of each complementary pair
whose colour differs from the terminal colour L. This gives the cyclic
graph in the [projection argument](README.md#from-a-word-to-graph-cases).
In this calculation the lower endpoint has no priority.

Write T for its exact set of monochromatic triangle types, where a type
is the sorted triple of unsigned edge labels. A multiplier u passes
the k-site test if T contains the type

    sorted(d(au), d(bu), d((a+b)u))     for some 1 ≤ a ≤ b, a+b ≤ k.

The original [multiplier test](https://github.com/Hephaestus-Zero/schur-numbers-research/blob/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546/docs/proof.md#1-a-cyclic-graph-with-five-colours)
uses S(5) ≤ 160 to make every multiplier of additive order greater
than 161 pass the 161-site test for every endpoint choice. This is
where the external numerical input enters.

**PROVEN (pen-and-paper), conditional on S(5) ≤ 161.** Every such
multiplier passes the 162-site test for every endpoint choice. Indeed
its order divides 546, so if greater than 161 it is at least 182.
The colours at differences ju for 1 ≤ j ≤ 162 form a five-colour word.
A monochromatic sum gives a monochromatic triangle on the three distinct
vertices 0, au, (a+b)u. Up to sign there are 180 multipliers, of orders
182, 273 and 546.

## Eliminating the additional possibilities

**EMPIRICALLY VERIFIED, conditional on the graph checks below.**
For a proper word with at most five splits, if all eligible choices pass
all 162-site tests then all eligible choices pass all 161-site tests.
Thus the original calculation can proceed with its original lists.

Suppose some eligible choice fails an old test. Enlarge the split support
to five labels, retaining 182. The original choice gives a selection on
this support, since at a padded matched pair both endpoints have the same
nonterminal colour. Every monochromatic triangle still has two support
occurrences. For each pair of support labels a,b, try d(a±b) as a third
label, including repeated a = b and excluding zero. A type requires
the selected site of each support label and both sites of each outside
label to have the triangle colour. Those sites must be sum-free.

1. Modify the pinned filter's cutoff from 161 to 162 and its summand
   bound from 80 to 81. Over all 219,790,485 supports the two-occurrence
   test leaves 569,571. After the individual type tests for the chosen
   sites, 95,939 selections on 31,915 supports remain.
2. If flipping one selection bit fails these necessary tests, the opposite
   endpoint at that coordinate must have colour L. Otherwise the flipped
   selection is eligible and would pass. Require these forced sites,
   together with 546, to be sum-free. This deduction also applies to a
   padded coordinate, where both choices must be eligible.
3. For each remaining selection, enumerate every candidate exact type set
   meeting all 162-site tests but failing at least one 161-site test.
   The new multiplier lists add precisely pairs a+b = 162. If none of
   the candidate types gains any multiplier, the selection can be skipped.
   The enumeration uses the pinned functions `potential` and `exact`.
   Types sharing a label force common colours, so the merged sites must
   be sum-free. Types forced by such mergers cannot be omitted.
4. The 4,334 additional occurrences give 386 type sets after unit
   normalisation. The pinned `partitions` function allows separate
   components to share colours and checks the resulting type sets for
   equality. This gives 504 colour partitions for the full cyclic graph
   checkers.

Both graph checkers exclude all 504 partitions. Stage numbers refer to
each implementation's own output.

| Checker | Stage 1 | Stage 2 | Stage 3 | Stage 4 | Stage 5 | Open |
|---|---:|---:|---:|---:|---:|---:|
| five/cyclic.cpp | 110 | 77 | 260 | 20 | 37 | 0 |
| tests/cyclic_check.cpp | 200 | 8 | 239 | 22 | 35 | 0 |

The argument uses the original word coordinates for endpoint choices.
Only projected graph cases are identified under unit multiplication.
It does not assume the entire 162-site list of type sets was excluded by
the earlier calculation.

## Replay

Use the package, compiler and working directory in the [replay instructions](README.md#replay).
The extra input files are checked against [threshold.sha256](threshold.sha256).
Only a temporary copy of the filter source receives the two changes.
An [independent replay](audit-threshold.md) checks the enlarged
multiplier lists, terminal constraints and generation of graph cases.

```sh
uv run --no-project --offline python -B research/five-split-strengthening/threshold.py "$PACKAGE" --jobs 4
```
