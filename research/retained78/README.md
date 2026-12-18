# Retained 78-cycle grids

**EMPIRICALLY VERIFIED.** The supplied 1,404 rows in the main repository's
`docs/audits/s6-early-witness-2026-12-17/large-retained78.txt` use 570 distinct
colour-kind and mask pairs: 4 C, 90 e, and 476 d. The original reserve search
can be rerun just on those pairs:

```sh
AUDIT=/Users/adam/projects/math-projects/schur-numbers/docs/audits/s6-early-witness-2026-12-17
clang++ -std=c++17 -O3 -I "$AUDIT" research/retained78/witnesses.cpp -o research/retained78/witnesses
research/retained78/witnesses "$AUDIT/large-retained78.txt" > research/retained78/witnesses.dat
uv run --offline --no-project python research/retained78/check.py
uv run --offline --no-project python research/retained78/generate_lean.py
uv run --offline --no-project python research/retained78/generate_witness_lean.py
uv run --offline --no-project python research/retained78/generate_links_lean.py
rm research/retained78/witnesses
```

The adapter uses the main repository's `costs78.cpp` and `grid78.cpp` to
compute a candidate reserve size, then writes a concrete independent-set
witness for each mask. The separate Python replay constructs all 728 forbidden
triples afresh, checks every witness and computes the numerical bounds. It
obtains 1,392 rows with score 1,250 and refined bound 1,245, and 12 with score
1,254 and refined bound 1,247.

The generated `ClassicalSchur.Retained78Witnesses` also checks the proposed
reserve sets with direct finite predicates for allowed sites, size, forbidden
distances, and forbidden triangles. `ClassicalSchur.Retained78Arithmetic`
checks the retained rows' numerical hypotheses in Lean. The generated
`ClassicalSchur.Retained78Links` checks each row's arithmetic record against
the five corresponding checked witness records, including the budget formula
29 − ⌊t/2⌋. Each t is a lower bound on an available reserve; the budget is an
upper bound on the clean-set size only under the separate premise 2j+t≤59.
The check does not establish coverage of the other partitions or a single
theorem deriving a contradiction from an actual colouring. The semantic
bridges from a colouring to the grid, reserve, and budget hypotheses remain
open.
