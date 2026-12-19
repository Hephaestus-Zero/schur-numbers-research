# Math Skeptic audit of early fixed-site changes

**Targets** [Prefix bounds](../research/edit-bound-545/prefix.md),
[Lean checker](../lean/ClassicalSchur/EarlyPinsCheck545.lean),
[joint theorem](../lean/ClassicalSchur/EarlyPins545.lean) and
[closure matrix](../research/obstruction-closure-matrix/README.md).

**Date** 2026-12-19 Pacific

**Verdict** CERTIFIED for the claims below.

**Claims audited** Eight confirmed. The general upper bound remains open.

## Claim ledger

| Claim | Verdict | Evidence and scope |
|---|---|---|
| Every tracked pattern disagrees with a proper target at a fixed site by 100 | **PROVEN in Lean** | [`misses_prefix`](../lean/ClassicalSchur/EarlyPins100.lean) rules out matching the fixed prefix after any target permutation. The site may depend on that permutation. |
| The next four lower bounds are 2 by 178, 3 by 210, 4 by 255 and 5 by 272 | **PROVEN in Lean** | [`edits2` through `edits5`](../lean/ClassicalSchur/EarlyPinsPacks545.lean) each assume agreement with the fixed pins through the corresponding cutoff. No source properness is required. |
| All six bounds, including 60 by 545, hold together | **PROVEN in Lean** | `InPatterns.prefix_changes` fixes the source alignment before either the target or its permutation is chosen. These counts overlap. |
| Any suffix replacement preserving 1–272 leaves at least five disagreements with a proper target | **PROVEN in Lean** | `InPatterns.suffix_distance` counts disagreements within 1–272. Up to 274 sites may be replaced in a word of length 546. |
| Product 2517's 140 pins exclude a proper 546-word | **PROVEN in Lean** | [`no_agreeing_coloring`](../lean/ClassicalSchur/Product2517Certificate.lean) uses the six branches at 286, including the five-colour witness on branch 2. |
| A single split at 286 with pattern 23's actual pins through 158 leaves a branch open under propagation | **EMPIRICALLY VERIFIED** | The [independent replay](../research/edit-bound-545/replay_prefix.py) checks the full product pin list and finds positions 81 and 138 free in pattern 23. Colour 2 at 286 survives. |
| The 100-site trees and sparse supports reproduce | **EMPIRICALLY VERIFIED** | [Generation](../research/edit-bound-545/early_pins.py) is byte-exact. The separate queue replay covers all 23 trees and 493 supports. |
| No new assumption enters the top-level theorem | **EMPIRICALLY VERIFIED** | A fresh kernel dependency scan finds the same eight named inputs, and the 13 new axiom reports contain only standard axioms. |

## Adversarial checks

**PROVEN in Lean.** Site i uses list index i − 1. The check of the
last permitted site uses i − 1 < L. Digit 6 gives no source pin.
The checker excludes colours using positive sum or difference witnesses
through 546, including repeated summands. The only two ways to close
a branch are a contradiction or an already proved refutation for the
exact same mask. A split has six children and the target selects one.
No terminal colour is assumed.

**EMPIRICALLY VERIFIED.** Independent decoding checked the 32 subtree
boundaries, 3,928 splits, 19,663 leaves and 92,066 inference rows.
The separate domain-based replay branches on the remaining possible
colours, so it visits 6,658 leaves. The 100-site roots use between 73 and
89 pins. Each of the 493 sparse supports conflicts through 546. For each
pattern a proper 545-site completion was checked directly against every
Schur sum. Its colours survive propagation from every tested prefix root
and sparse support through 545.

The replay rejected 15 damaged inputs with Python assertions disabled.
These included a missing subtree, an unused pivot, a repeated support,
a missing pattern, a free site, site zero and a changed threshold.
An earlier product control checked only positions. The final control
compares all 140 position-colour pairs with the singleton entries in
row 2517 of the [product list](../research/independent-site-family/packing3072/products.txt).
It rejected five pin-list mutations, including a colour in range but
different from the product.

## Strength and limits

**PROVEN in Lean.** Every refuted support must meet the changed fixed
sites. The count bounds the number of supports hit by a single change.
In the last packing, nine supports of maximum load two force at least
five different sites. Overlaps between the four packings and the
[global edit proof](../lean/ClassicalSchur/LockedDistance545.lean)
prevent adding the bounds. Each early statement was strengthened during
review to drop agreement on all later sites. The argument also covers
arbitrary suffixes, so mirroring is just one application.

**EMPIRICALLY VERIFIED.** Propagation without branching leaves pattern
23 open through cutoff 171 and rejects every pattern at 172. A surviving
branch is no evidence of a proper 546-word. The smaller cutoff of 100
uses branching. This work makes no claim that 100 is the earliest
cutoff or that the 23 patterns cover all possible prefixes.

## Dependency review

**EMPIRICALLY VERIFIED.** The [project audit](../lean/comparator/six/Audit.lean)
covered 12,143 declaration entries, including 8,843 theorems, across 258
project modules. The [edit-bound axiom reports](../lean/ClassicalSchur/EditBound545AxiomAudit.lean)
for the new declarations use only `propext`, `Classical.choice` and
`Quot.sound`. The top-level [blueprint](live-blueprint.md) still reaches
the five-colour bound, the cited Ramsey input and six row exclusions.
The new results are registered separately because no proof currently
reduces those inputs to the 23 patterns.
