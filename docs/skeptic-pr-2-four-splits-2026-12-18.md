# Math skeptic audit of PR #2

Audit date 2026-12-18. PR #2 was open and unmerged at head `9fa788f62e8f6c2bb4edd9da010309ff030e4a19`. The hosted Lean job ended with a SIGTERM and had no green result at that head. The pinned proof modules built in isolation through the project wrapper using the `ClassicalSchur.ObstructionClosure546AxiomAudit` target. Each of the four new exports uses only `propext`, `Classical.choice`, and `Quot.sound`. [PR #2](https://github.com/mysticflounder/schur-numbers-research/pull/2), [Hosted Lean job](https://github.com/mysticflounder/schur-numbers-research/actions/runs/50385463085), [Axiom queries](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/ObstructionClosure546AxiomAudit.lean#L12-L15).

**Verdict. CERTIFIED** for the four exports at the pinned head. Each is **PROVEN** in Lean conditional on `NoFive`, the assumption that every five-colouring of [1,161] has a monochromatic Schur triple. Each also takes a proper six-colouring of [1,546]. The two reflection theorems explicitly require exactly four splits. A split is a label s in [1,272] for which s and 546−s have different colours. The support reduction starts from the 21-support theorem and reuses orientation certificates from `lookupRamsey`. The degree witnesses replace the 307-vertex marks, so the new exports have no `RamseyFive307` premise. [NoFive](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/MixedPairCore.lean#L16-L19), [Support reduction](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546NoFive.lean#L334-L374).

| Export | Conclusion under the stated hypotheses | Pinned source |
| --- | --- | --- |
| `Reflection546.four_pair_support18_of_noFive` | The split labels are exactly {182, a, b, d} with (a, b, d) among the 18 listed triples. | [Reflection546NoFive.lean](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546NoFive.lean#L350-L356) |
| `Reflection546.four_pair_low_endpoint18_of_noFive` | Every split label other than 182 has the colour of 546. | [Reflection546Force.lean](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546Force.lean#L117-L123) |
| `ObstructionClosure546.no_outside18_of_noFive` | The row for exactly four splits outside the 18 listed supports is excluded. | [ObstructionClosureProducers546.lean](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/ObstructionClosureProducers546.lean#L34-L40) |
| `ObstructionClosure546.remaining_rows_of_noFive` | The colouring belongs to one of the five listed four-split groups, the exactly-five row, or the six-to-272 row. | [ObstructionClosureProducers546.lean](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/ObstructionClosureProducers546.lean#L60-L64) |

## Orientation checks

**EMPIRICALLY VERIFIED** across the 48 orientations of the three removed supports. Each orientation chooses one endpoint of each of the four split pairs. For 40 choices a multiplier in {1, 5, 11} allows no sum-free image of a Schur triple through 161. The checker includes triples with equal summands. Two more choices, (182, 468, 390, 195) and (364, 468, 390, 195), give forced sets {390, 468} and {234, 312, 390} under multipliers 1 and 5. These sets share 390 and their union contains 234 + 234 = 468. The remaining six choices yield the unique sum-free images below for their listed multipliers. [Orientation data](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546FifthData.lean#L39-L42), [Degree witnesses](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546NoFive.lean#L223-L232).

| Selected sites | Multiplier | Forced pair | Unique sum-free image | Permitted ordered gaps |
| --- | ---: | --- | --- | ---: |
| 182, 507, 78, 234 | 5 | 234, 507 | 195, 234, 351, 507 | 19 |
| 364, 507, 78, 234 | 5 | 234, 507 | 195, 234, 351, 507 | 25 |
| 182, 468, 156, 195 | 11 | 195, 468 | 117, 195, 429, 468 | 19 |
| 364, 468, 156, 195 | 11 | 195, 468 | 117, 195, 429, 468 | 25 |
| 182, 429, 156, 234 | 11 | 234, 429 | 234, 429 | 19 |
| 364, 429, 156, 234 | 11 | 234, 429 | 234, 429 | 25 |

For each degree witness, the independent checker enumerates all 148,240 positive ordered gap triples summing to 546. Direct sum-free testing on the available sites and the Lean hole criterion admit the same triples. Each permitted triple contains a distance of the forced colour or has gaps (182, 182, 182). At each vertex, one of its two incident offsets is in the eight deletion offsets. No permitted triple lies in any marked translate and each vertex belongs to at least 12 of the 21 translates. The checker uses the six witness rows from the pinned source and runs from the repository root with the command below. [Independent checker](../research/universal-obstruction/checks/pr2_four_splits.py).

```sh
uv run --offline --no-project python research/universal-obstruction/checks/pr2_four_splits.py
```

## Degree count

**PROVEN** by the neighbourhood argument, also checked by the Lean theorem `Degree.impossible`. In a neighbourhood of one colour, delete a set meeting every monochromatic triangle of that colour at the centre. The remaining neighbours use one fewer colour on their mutual edges. For q ordinary colours the vertex bound satisfies C₀ = 1 and C_q = 1 + q C_(q−1), giving C₄ = 65. With one exceptional colour that allows one deletion per vertex, the bound satisfies E₁ = 3 and E_q = 2 + C_(q−1) + (q−1)E_(q−1) for q ≥ 2, giving E₄ = 81. [Neighbourhood recursion](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546Degree.lean#L115-L166).

The forced colour contributes at most 8 + 81 neighbours. For each of the other four colours, after any deletion, the neighbours in each of the 21 triangle-free translates number at most 65. Each neighbour lies in at least 12 translates, so each of those four degrees is at most ⌊21 × 65 / 12⌋ plus its deletion count. At most one of the four counts is 1. Thus the total degree is at most 8 + 81 + 1 + 4 × 113 = **542 neighbours**. Lean's `degree_sum` adds the centre to the sum of the degree bounds, giving **543 vertices**. A complete graph on 546 vertices requires 545 neighbours at every centre. [Degree bound](https://github.com/mysticflounder/schur-numbers-research/blob/9fa788f62e8f6c2bb4edd9da010309ff030e4a19/lean/ClassicalSchur/Reflection546Degree.lean#L155-L185).
