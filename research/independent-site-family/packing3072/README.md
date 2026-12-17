# A packing and locked-core count for 545-colorings

**EMPIRICALLY VERIFIED.** The 3,072 independent-site products in
[products.txt](products.txt) contain
2,180,563 × 2⁷⁷ = 329,517,363,999,541,829,635,602,907,136
distinct partitions of [1, 545] into six nonempty sum-free classes, counting
partitions without regard to color names. This computation is separate from
the Lean-checked lower bound described in the [parent note](../README.md);
this complete certificate has not been checked in Lean.

Each row contains 545 hexadecimal bytes; each byte is a six-bit mask of
allowed colors at that position. [split.py](split.py) checks that every
selection from every row is proper, that each color has a singleton anchor,
and that the rows are pairwise disjoint as partitions. It builds a recursive
tree with 3,071 separation steps. The sum of the products of the site-list
sizes gives the stated count. [audit.py](audit.py) independently checks
ordinary sums and pairwise disjointness.

**EMPIRICALLY VERIFIED.** Extracting locked cores from those products gives
23 distinct cores, with 423 to 449 pinned sites each.
[locked-check.py](locked-check.py) counts their completions by exact integer
variable elimination, and checks that the cores cannot overlap after color
renaming. The recorded [output](locked-check.out) gives
712,826,054,562,792,178,056,737,849,344 distinct proper six-color partitions
agreeing with at least one of these cores. This count includes the packing
above: do not add the counts. It does not classify colorings outside the 23
cores. This computation has not been checked in Lean.

## Reproduce

Run with assertions enabled from the repository root:

```sh
python3 -B research/independent-site-family/packing3072/split.py
python3 -B research/independent-site-family/packing3072/audit.py research/independent-site-family/packing3072/products.txt
python3 -B research/independent-site-family/packing3072/locked-check.py
```

These checks use only the Python standard library. The independent pairwise
audit checks 4,717,056 row pairs, and the locked-core calculation uses sparse
tables; both can require substantial runtime and memory.

The certificate and scripts come from Adam McKenna's `schur-numbers` project
and are available under the [Apache License 2.0](../../../LICENSE-APACHE).
