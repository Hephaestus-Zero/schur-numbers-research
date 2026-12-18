# Independent coverage check for the 162-site test

Run from the repository root with the same pinned `PACKAGE`, Python and
C++20 compiler as in the [threshold replay](threshold.md#replay).

```sh
uv run --no-project --offline python -B research/five-split-strengthening/audit-threshold.py "$PACKAGE"
```

**EMPIRICALLY VERIFIED.** [The C++ audit](check-162.cpp) scans triples
0, yu, zu for 1 ≤ y < z ≤ 162 and all 360 eligible multipliers u. It
records the shorter lists separately using z ≤ 161. Over all 219,790,485
five-label supports it recovers the 569,571 that pass the pair test and
compares all nonempty selection masks with the modified filter. They
agree on 95,939 selections across 31,915 supports.

For each such support the audit enumerates the 243 possible terminal
placements. It keeps a placement when its terminal sites together with
546 are sum-free and **every** selection avoiding those sites passes
the individual mask. The 118,743 surviving placements contain 71,421
distinct support and selection pairs. The single-flip test keeps 71,453
pairs, including every one of the 71,421. These are necessary conditions.
A surviving placement need not come from a word.

For all 71,453 pairs the audit searches for exact type sets covering
the long lists and missing at least one short list. It checks forced
site components and omissions after choosing a full subset. All 4,334
additional occurrences belong to selections in surviving placements.
[The Python audit](audit-threshold.py) compares the 386 resulting
canonical type sets and all 504 colour partitions with the inputs to
the two graph programs, including multiplicities. Run the separate
[graph replay](threshold.md#replay) to check the exclusions.
