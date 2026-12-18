# Five splits at 546

**Computational result for review, assuming [S(5) ≤ 160](https://arxiv.org/abs/1711.08076).**
The [full calculation](https://github.com/Hephaestus-Zero/schur-numbers-research/tree/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546)
gives a lower bound of six splits for any proper six-colouring through
546. The upper bound on S(6) remains open.

The five-split search starts from all supports containing 182. Testing
endpoint choices separately leaves 7,871 supports and 43,255 terminal
vectors. The search excludes this whole family. A separate consistency
check recovers the [matrix counts](../obstruction-closure-matrix/README.md#five-split-coverage)
of 42,774 joint vectors and 18,214 maximal ones. The linked calculation
includes two implementations and partial Lean checks. The full search
still needs independent review.

## The last three-site vector in the matrix

Suppose the splits are 78, 104, 143, 182 and 195, and the colour of 546
occurs at 78, 195 and 546. The graph below would need 545 neighbours
at each vertex, but the degree bounds allow only 543. Run the finite
checks from the repository root with Python 3 and its standard library.

```sh
python3 -I research/five-splits-546/check_example.py
```

### Four forced triangles

For each complementary pair choose an endpoint whose colour differs from
that of 546. At the five splits choose 468, 104, 143, 182 and 351 in order.
Colour the edges of the complete graph on the residues modulo 546 by the
chosen colours of their unsigned differences. This uses at most five colours.

By the [reflection lemma](../universal-obstruction/README.md#reflection-restrictions),
each monochromatic triangle has at least two split edges, counting repetitions.
Both differences are multiples of 13, so the triangle lies in one residue
class modulo 13, called a row. Divide row differences by 13 and take
unsigned labels modulo 42.

For each unit u below, apply S(5) ≤ 160 to the colours of the edges from
0 to ju for j = 1, …, 161. A monochromatic sum gives a triangle through 0.
Its indices are multiples of 13, so the two summands after division add to
at most 12. The script tests the resulting triangles for the split condition
and for sum-freeness of the sites forced to share a colour. These sites
include both endpoints of each matched label and the chosen endpoint of
each split label.

| u | Only possible triangle |
|---:|---|
| 55 | (6, 6, 12) |
| 5 | (12, 15, 15) |
| 11 | (5, 6, 11) |
| 17 | (2, 6, 8) |

Shared labels force one colour A on 2, 5, 6, 8, 11, 12 and 15.
Only 21 can be added to A in the row. Label 14 has another colour B.
The script checks that the only possible monochromatic triangles outside A
have type (14, 14, 14). These are the B-triples {x, x+182, x+364} modulo 546.

### Clique bounds

Write AB for the maximum size of a clique using only A and B. Call the
other colours C, D and E, interchangeable in all bounds. For both choices
of A, the script tries every set of row labels for B or C allowed by the
triangle restrictions. Within one row, A ≤ 4, AB ≤ 9 and AC ≤ 8.

These bounds hold globally. Every monochromatic clique of size at least
three lies in one row. A two-colour clique of size at least six contains
a monochromatic triangle, say of colour i in row R. Each outside vertex
sends at least two edges of the other colour j to it. Any two outside
vertices share a j-neighbour there, so their edge is i.

* With at least three outside vertices, repeat from their i-triangle.
  Both parts are i-cliques of size at most four.
* With one outside vertex, its two neighbourhoods are monochromatic in
  the opposite colours. Their sizes sum to at most 4 + 3.
* With two outside vertices p and q, no vertex in R sends i to both.
  At most one sends i to p and j to q, since two such vertices could be
  joined in neither colour. The rest send j to p and form an i-clique.

The triangle Ramsey recursion gives CD ≤ 5 and CDE ≤ 16.
A BC-clique of size at least six contains a B-triple. Every other vertex
sends at least two C-edges to it, so the rest form a B-clique.
Thus BC ≤ 6, with equality only for two complete B-triples.

### Counting neighbours

At any vertex, delete the eight possible A-neighbours at differences
±13d for d in {6, 8, 11, 15}. The remaining A-neighbours have no A-edge
between them by the two-split condition. For B it suffices to delete the
neighbour at difference +182. For C, D and E no deletion is needed.
Each degree is therefore bounded by the clique bound for the other colours
plus the deletion cost.

In a BCD-clique each degree is at most six. At size at least 18, every
vertex has degree six in C or D. Such a neighbourhood contains two complete
B-triples. Pick one complete B-triple P and a vertex in P with six
C-neighbours, swapping C and D if necessary. Translation by 182 preserves
each of its two neighbour triples, so all of P has the same six C-neighbours.
Each remaining vertex sends at least two D-edges to P. No two remaining
vertices can be joined in D, so at most six remain by the BC bound.
This gives at most 3 + 6 + 6 vertices, a contradiction. Hence BCD ≤ 17.

In each line containing A below, equality in the sum requires all eight
deleted neighbours at every vertex. Their differences generate a whole
row, so the size would be divisible by 42. This rules out equality.

| Colours | One plus the degree bounds | Upper bound |
|---|---|---:|
| ACD | 1 + (5 + 8) + 2 × 8 = 30 | 29 |
| ABC | 1 + (6 + 8) + (8 + 1) + 9 = 33 | 32 |
| BCDE | 1 + (16 + 1) + 3 × 17 = 69 | 69 |
| ACDE | 1 + (16 + 8) + 3 × 29 = 112 | 111 |
| ABCD | 1 + (17 + 8) + (29 + 1) + 2 × 32 = 120 | 119 |

The five degrees at zero are at most 77, 112, 119, 119 and 119.
Only the colour of difference 273 has odd degree, since every other
difference comes with its negative. At least three of the four odd bounds
must drop by one. The degrees sum to at most 543, but zero has 545 neighbours.
