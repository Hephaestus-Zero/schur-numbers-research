# Recorded one- and two-site 545 neighborhoods

**EMPIRICALLY VERIFIED.** An incomplete search recorded **3,206,516 distinct canonical proper six-colorings of [1, 545]** obtained by changing one or two positions in the seeds listed here and then canonically renaming colors. This collection is a union of neighborhoods, not a single independent-site product. It does not enumerate every neighbor of the seeds or every 545-coloring.

An empirical audit of the archived records reconstructed each word from its seed and recorded edits, checked all monochromatic sums including doubles, and checked uniqueness and exclusion from the original 10,611-word input catalog. The archive has 60,087 radius-one records and 3,146,429 radius-two records. Its search processed catalog lines 6 through 783 and stopped partway through line 783.

The original search journal, `broad-partial.tsv.gz`, is not included here. Its SHA-256 is `4d4a911c8919d3326df640068d6f65453045fdd23bf72a0b2f4fd5a50c0d9840`. The input was the `all-545-words.txt` catalog in the source project at commit `2dfb713bc`; that catalog, including five comment lines, has SHA-256 `805c190bc9798e65641a0634ff1f4229c573b1161817115e8bf5cebdf2ced212`.

[seeds.tsv](seeds.tsv) contains the 778 original seeds, identified by their one-based line numbers in that catalog. [examples.tsv](examples.tsv) contains eight archived examples. In each example, `i:c` means change position `i` to color `c` in the seed's original palette; after applying all edits, rename the colors in order of first use. The examples illustrate the partial search and do not enumerate its output.

The SHA-256 of `seeds.tsv` is `88119e41d7ae2c445e8e09f77f781b8fca7df2d34d05a5994c6d5048376b4e96`; that of `examples.tsv` is `a58f02eddde0ea3f79d2d8d9a98e29f801d31db0e25b7c1b4b5596fd26f99ca0`.

From the repository root, run:

```sh
python3 -B research/neighborhood-545/check_examples.py
```

The checker verifies all included seeds and reconstructs and verifies every included example. It does not replay or verify the full archive.

The seeds and examples come from Adam McKenna's schur-numbers project and are available under [Apache 2.0](../../LICENSE-APACHE).
