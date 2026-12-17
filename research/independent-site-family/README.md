# An independent-site family of 545-colorings

## Latest counts

**PROVEN.** [ClassicalSchur.Stronger545.many_partitions](../../lean/ClassicalSchur/Stronger545.lean)
constructs a finite set of 11117 × 2⁸³ =
107,517,026,693,246,660,281,668,468,736 distinct partitions of [1, 545].
Every partition has a proper representative using all six colors. The proof
checks 256 pairwise-disjoint independent-site products in Lean. The
[product data and generator](stronger545/) are included here.

**EMPIRICALLY VERIFIED.** A separate exact computation counts
712,826,054,562,792,178,056,737,849,344 partitions that agree, up to color
renaming, with at least one of 23 pairwise-incompatible locked cores. This
count includes the earlier 3,072-product packing; it is not a count of all
545-colorings. The full count has not been checked in Lean. See the
[packing and locked-core checks](packing3072/) for their scope and artifacts.

These are lower bounds on the total number of proper six-class partitions.
The constructions may overlap, so their counts must not be added.

## Earlier Lean bound

**PROVEN.** [ClassicalSchur.Family545.many_partitions](../../lean/ClassicalSchur/Family545.lean)
constructs a finite set of 135 × 2⁸⁶ =
10,445,119,081,470,396,069,461,360,640 distinct partitions. The proof uses
60 disjoint products of independent choices, each with 9 × 2⁸⁴ partitions,
from eight parent products. The [parent lists](families.txt) and
[data generator](lean_data.py) reproduce its packed witness data.

## The original independent-site family

**EMPIRICALLY VERIFIED.** The lists in [box.txt](box.txt) specify a family of
9 × 2⁸⁸ = 2,785,365,088,392,105,618,523,029,504 distinct proper
six-colorings of [1, 545], even after identifying colorings that differ only
by a permutation of the color names.

There are 545 space-separated fields, one per position. Each field lists the
colors allowed at that position. Choose one allowed color at each position,
independently: 455 positions are fixed, 88 have two choices, and two have
three choices. The product of the list sizes is 2⁸⁸ × 3².

For every positive a ≤ b with a + b ≤ 545, the lists at a, b, and a + b
have empty intersection. Thus no choice can give all three positions the
same color, including when a = b. The first possible occurrences of colors
1 through 6 are at positions 1, 2, 3, 8, 9, and 17 respectively, and each
of those positions is fixed. Every choice is therefore in first-use canonical
form, and different choices remain different under color renaming.

## Verification

From the repository root, run:

```sh
python3 -B research/independent-site-family/check_box.py
```

The standalone checker uses only the Python standard library. It checks all
74,256 relevant sums, the fixed first occurrences, the list sizes, and their
product. It also prints counts of fixed complementary pairs in several ranges.

The family is a lower bound on the number of proper 545-colorings, not a
complete enumeration. It may overlap the words in
[all-545-words.txt](../all-545-words.txt), so their counts should not be added.
The certificate concerns length 545 and does not establish an upper bound on
the sixth Schur number.

The certificates, list data, and checkers come from Adam McKenna's `schur-numbers` project
and are available under the [Apache License 2.0](../../LICENSE-APACHE).
