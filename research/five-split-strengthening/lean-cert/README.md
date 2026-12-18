# Lean certificates for the three-split calculation

The final consumer is `ThreeSplit.four_le_of_residual_exclusions` in
[ThreeSplitResidual.lean](../../../lean/ClassicalSchur/ThreeSplitResidual.lean).
It takes no external Schur or Ramsey bound.

## Remaining graph problem

**CONJECTURED.** `ThreeSplit.ResidualExclusions` is the remaining premise.

```lean
∀ S ∈ supports, ∀ (d : Nat → Fin 5) (C : Fin 5 → List Nat),
  Covers d S → Row S d C → Exact d C → Oriented S d C → needsThree C = true →
    ContainsException C (d 182)
```

Labels run from 1 through 273. A triangle has three labels x,y,z, allowing
repetition, with one the sum of the other two or x+y+z = 546. For each
support S = [182,a,b] with 1 ≤ a < b ≤ 272 and a,b different from 182,
consider any colouring d of the labels and lists C indexed by its five colours.

* `Covers` requires two support occurrences in every monochromatic triangle.
* `Row` checks that the lists are pairwise disjoint and each occurs among
  the candidate cores for its block of same-colour support labels.
* `Exact` requires that x belong to Cᵢ precisely when it occurs in some
  monochromatic triangle of colour i.
* `Oriented` requires one subset H of S for which all orientation and
  ordinary sum checks pass. Label y is read at 546−y if y ∈ H and at y
  otherwise. For every core label x outside S and every triangle x,y,z
  with y,z in its support block, their selected endpoints p,q must satisfy
  p+q > 546 and x = min(p+q−546,1092−p−q). H must be sum-free. For each
  colour the selected sites of its block together with both sites of every
  outside core label must also be sum-free.
* `needsThree` tests that for each k from 1 through 272 other than 182,
  some monochromatic triangle has two labels outside {182,k}, counted with
  multiplicity. This filter uses the `TwoException.no_two` graph theorem.
* `ContainsException` asks for a row of [exceptions.csv](../exceptions.csv)
  and a unit modulo 546 mapping its block containing 182 into C at colour
  d(182), folding signs. Inclusion suffices. Excluding every realization
  passing the filters would also imply this conclusion.

The statement quantifies over the original coordinates. The Python
enumeration reduces supports and cores under multiplication by units.
**The symmetry reduction and remaining graph exclusions have not been
verified in Lean.** In particular, test `Oriented` on original support
coordinates, since multiplication by a unit changes which sums are ordinary.

## Verification and replay

The [Lean modules](../../../lean/ClassicalSchur/) separate the steps.

| Module | Role |
| --- | --- |
| `ThreeSplitCore` | Two-occurrence condition and enumeration of exact colour cores |
| `ThreeSplitCoverage` | All three-label supports, padding, projection and disjointness |
| `ThreeSplitData` | Generated CSV data, omitting the unused example support |
| `ThreeSplitOrbit` | Pull a coset witness back along a unit |
| `ThreeSplitCertificate` | Kernel checks for the 88 witnesses and conditional graph consumer |
| `ThreeSplitOrientation` | Additional orientation and sum tests |
| `ThreeSplitResidual` | Two-label graph exclusion and reduced conditional consumer |

Run from the repository root.

```sh
uv run --no-project --offline python research/five-split-strengthening/lean-cert/generate.py \
  > lean/ClassicalSchur/ThreeSplitData.lean
uv run --no-project --offline python -B research/five-split-strengthening/lean-cert/oriented.py
cd lean
/Users/adam/.local/share/uv/python/cpython-3.13.13-macos-aarch64-none/bin/python3.13 \
  /Users/adam/.codex/plugins/cache/lean-usage/lean-usage/0.1.76/bin/lake-build \
  ClassicalSchur.ThreeSplitResidual
```

**EMPIRICALLY VERIFIED.** The executable enumeration uses all folded unit
images of each support representative and all eight endpoint choices. It
accepts a core orbit when at least one occurrence passes.

| Checks retained | Core orbits | From the 88 exceptions |
| --- | ---: | ---: |
| Original enumeration | 42,998 | 88 |
| Some pair for each outside label | 39,794 | 88 |
| Every triangle pair for each outside label | 39,730 | 88 |
| Every pair and terminal sum check | 39,642 | 0 |
| Every pair and colour-block sum checks | 39,730 | 88 |
| Every pair and both sum checks | 39,641 | 0 |
| Both sum checks, every pair and two-label graph test | 39,585 | 0 |

These counts concern candidate core orbits. They give no realizations of
the remaining graphs. The Lean statements do not assume the counts.
