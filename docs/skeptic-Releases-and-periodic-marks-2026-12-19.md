# Math Skeptic audit of releases and periodic marks

**Targets** The Lean changes in `bedefd4` and `ae8ac2a` and the
[mask 2345 replay](../research/edit-bound-545/release_2345.py).

**Date** 2026-12-19 Pacific

**Verdict** CERTIFIED for the claims in the ledger.

**Claims audited** 11 confirmed. No changes to the eight open blueprint inputs.

## Summary

**PROVEN in Lean.** For a proper source completing pattern 4 with
source colours 0 and 1 mapped to pattern colours 2 and 0, mask 2345 has
at most three inclusion-maximal transfer sets. One source attains three.
The existential test across these sources uses domains 0, 3, 5. At the
count threshold each source has a single test from a different list,
domains 0, 1, 2. No residual colouring problem is decided here.

**PROVEN in Lean, conditional on S(5) ≤ 160.** Both `sevenPair`
supports are excluded. The general marked-set bound gives 315 sites
in every translate. The earlier [audit](skeptic-SevenIsolatedColumns-2026-12-18.md)
records the original proof at `0f961d0`.

## Claim ledger

Locations refer to the two commits above. Each supported label agrees
with the corresponding statement in the proof or replay.

| ID | Location | Claim | Supported label | Verdict |
|---|---|---|---|---|
| 1 | [Release](../lean/ClassicalSchur/Release.lean#L478) | Every new arrival at an old site in a frozen colour is individually legal. | PROVEN in Lean | OK |
| 2 | [Release](../lean/ClassicalSchur/Release.lean#L516) | A unique crossing can be imposed with a released endpoint. Its site belongs to each maximal transfer. | PROVEN in Lean | OK |
| 3 | [ReleaseCounts545](../lean/ClassicalSchur/ReleaseCounts545.lean#L416) | On a proper tracked source the forced crossing and one chosen released endpoint suffice. | PROVEN in Lean | OK |
| 4 | [Release2345](../lean/ClassicalSchur/Release2345.lean#L334) | With the stated alignment, six admissibility checks cover repairs in both directions. | PROVEN in Lean | OK |
| 5 | [Release2345](../lean/ClassicalSchur/Release2345.lean#L360) | At most 185 frozen plus distinct candidate sites forces equality and simultaneous transfer. | PROVEN in Lean | OK |
| 6 | [Release2345](../lean/ClassicalSchur/Release2345.lean#L496) and [witness](../lean/ClassicalSchur/ReleaseExample545.lean#L103) | At most three distinct maximal transfer sets occur, and one completion attains three. | PROVEN in Lean | OK |
| 7 | [ReleaseExample545](../lean/ClassicalSchur/ReleaseExample545.lean#L113) | Existence of a repair for some aligned completion reduces in both directions to the disjunction of domains 0, 3, 5. | PROVEN in Lean | OK |
| 8 | [Replay](../research/edit-bound-545/release_2345.py) | Three synthetic words with identical mask counts and identical 2345 crossings give different 361-site residuals. | EMPIRICALLY VERIFIED | OK |
| 9 | [SevenIsolatedColumns](../lean/ClassicalSchur/SevenIsolatedColumns.lean#L116) | Classification and the mark exclusion at translation zero suffice for the designated-colour graph under properness. | PROVEN in Lean | OK |
| 10 | [Period count](../lean/ClassicalSchur/SevenIsolatedColumns.lean#L247) | Every translate has 21 sites per distinct valid residue. One bound of 331 gives 315 in every translate. | PROVEN in Lean | OK |
| 11 | [Supports](../lean/ClassicalSchur/SevenIsolatedColumns.lean#L348) | Either support would require 336 marked sites. | PROVEN in Lean, conditional on S(5) ≤ 160 | OK |

## Findings

### Crossings and endpoint colours

**PROVEN in Lean.** A repair keeps the whole original class of each
frozen colour. If exactly one old site x can enter the class of d,
a proper repair with a released endpoint can assign d to x without
changing anything else. A maximal transfer omitting x would admit
an enlargement. The argument gives no uniqueness of assignments
on that set.

**PROVEN by direct check.** For the one-site word `0` and release {0}, the extension
`01` shows why an endpoint of colour d cannot be allowed in this update.

For 0134 the particular use at site 395 requires a unique crossing to 5.
A crossing at 395 alone suffices for one part of the alignment argument,
but says nothing about possible additions to 5 elsewhere.

### Counts and the two sets of three tests

**PROVEN in Lean.** A feasible transfer leaves the fixed pins unchanged.
Reapply the omission argument to the transferred word. Its chosen
cover contains the original frozen sites and the transfer. It also
respects the original colours on the frozen sites. This supplies the
containment needed to pass from a list of examples to all maximal
transfers. The chains concern inclusion of sets. Their three maximal
covers have different sizes.

The reverse implication in claim 7 uses a common proper witness with
sites 98 and 448 changed to 3. It does not turn a solution into a repair
of an arbitrary specified source. The theorem for a specified source
retains admissibility. Also, the 375-site hypothesis is absent from
claim 7.

**EMPIRICALLY VERIFIED.** The synthetic witness releases 377 sites.
Another control has 16 directed options at 15 distinct sites, since
341 admits both destinations. Counting pairs instead of sites would
discard a case to which the distinct-site theorem applies. At 186
frozen plus distinct candidate sites a different word has two candidates
98 and 281 requiring colour 0, blocked together by the fixed 183.

The replay checks six domains against the omission lists in Lean.
It compares CNF satisfaction with direct colouring checks on 9,476
small Boolean assignments, including doubles. The CNF encoding has
no role in the kernel proofs. The small tests give no answer about
the six larger instances.

### Periodic marks

**PROVEN in Lean.** The edge within a column has selected colour
`edge c 26`, which is available under properness. Identifying this
colour with `c 182` would require the original central-colour condition.
The general graph keeps the selected colour. The support-specific
proofs still derive the central-colour information they use.
Translation zero suffices to build the graph. The metric is translation
invariant, so this observation alone does not establish a strict change
in mathematical strength.

The residue count uses the distinct entries of the period in 0 through
25. Duplicates and out-of-range entries make no contribution. For each
residue there are three positions in the length-78 cycle and seven
possible remainders modulo 7. The bijection works at every translate.
The graph bound of 331 from [`Graph.five_331`](../lean/ClassicalSchur/IsolatedTriples.lean#L439)
therefore permits at most 15 residues. Each listed period has 16.

## Scope and label checks

The negative review tested different quantifiers over sources, endpoint
colours, the size of maximal sets, and directed versus distinct counts.
The positive review checked the converse on the common witness and the
315-site bound on all translates. No additional label changes or
ambiguous uses of “maximal” remain in the claims above. The count-free
argument still assumes the specified two-colour alignment. No coverage
of untracked words follows.

## Lean sorry graph

The [source audit](../lean/ClassicalSchur/SourceChanges545AxiomAudit.lean)
and [project audit](../lean/comparator/six/Audit.lean) accept only
`propext`, `Classical.choice` and `Quot.sound` for the declarations
checked here. The project audit scanned 11,524 declarations, including
8,602 theorems, across 254 modules at `ae8ac2a`. The [live blueprint](live-blueprint.md)
still reaches eight open inputs through `sorryAx`. The listed results
supply no proof of the unconditional upper bound.

## Remaining tests

To exclude repairs throughout the aligned family it suffices to exclude
four-colourings of D₀, D₃ and D₅. Deciding these tests would settle only
the indicated release question. No further check is required for the
eleven ledger entries.
