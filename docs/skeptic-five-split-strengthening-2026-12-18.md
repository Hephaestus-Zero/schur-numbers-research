# Math Skeptic Audit: five-split strengthening

**Target**: [strengthening notes](../research/five-split-strengthening/README.md), [two-exception proof](../research/five-split-strengthening/two.md), and [162-site extension](../research/five-split-strengthening/threshold.md).
**Date**: 2026-12-18
**Verdict**: NEEDS WORK. The principal deductions were independently reviewed and the finite computations replayed, but this review has not yet checked every deduction implemented by the graph searches. This is an audit boundary, not a claimed counterexample or a requirement to formalize a correctly labeled computational claim.
**Claims audited**: 7 (6 confirmed at the stated label, 0 downgraded, 0 upgraded, 0 restated, 1 clarification; no strengthening candidates outstanding in this audit).

## Summary

The endpoint lemma and the two-exception graph argument passed independent pen-and-paper audits. The three-exception search was independently enumerated, and both graph programs were replayed. Their 88 open graph cases have a pattern ruled out by the endpoint lemma. The empirical classification and its assumptions are retained; no end-to-end kernel proof is claimed.

## Claim ledger

| ID | Location | Claim | Stated label | Supported label | Verdict |
|---|---|---|---|---|---|
| C1 | [README:31](../research/five-split-strengthening/README.md#the-endpoint-lemma) | The greedy endpoint pattern forces the specified label to be split. | PROVEN, pen-and-paper | PROVEN, including the midpoint and repeated-summand cases. | OK |
| C2 | [README:57](../research/five-split-strengthening/README.md#from-a-word-to-graph-cases) | The word projection has the two-exception-occurrence property for each monochromatic triangle. | PROVEN, pen-and-paper | PROVEN, including doubled summands. | OK |
| C3 | [README:91](../research/five-split-strengthening/README.md#finite-checks) | The support and core catalogue has the stated counts. | EMPIRICALLY VERIFIED | EMPIRICALLY VERIFIED by independent enumeration of all 36,585 supports and expansion under all 144 units. | OK |
| C4 | [README:101](../research/five-split-strengthening/README.md#finite-checks) | Both graph checkers exclude 42,910 cases and retain the same 88. | EMPIRICALLY VERIFIED | EMPIRICALLY VERIFIED by replay of both pinned checkers. | OK |
| C5 | [README:113](../research/five-split-strengthening/README.md#finite-checks) | Each of the 88 retained cores is incompatible with the greedy endpoint lemma. | Implicit proof and finite check | PROVEN, conditional on the checked finite classification; the witness and unit transport were independently checked. | OK |
| C6 | [two.md:3](../research/five-split-strengthening/two.md) | The cyclic graph restriction with at most two exceptional labels is impossible without numerical input. | PROVEN, pen-and-paper | PROVEN after correcting the intermediate AC-clique bound. | CLARIFY: the correction is already in the target. |
| C7 | [threshold.md:3](../research/five-split-strengthening/threshold.md) | S(5) ≤ 161 suffices for the six-split result. | EMPIRICALLY VERIFIED, conditional on the graph and coverage checks | EMPIRICALLY VERIFIED: an independent enumeration checked the endpoint-choice quantifiers and both graph checkers excluded all 504 new partitions. | OK |

## Finding F1: Equality is needed for the AC-clique bound

- **Pass**: negative.
- **Location**: [two.md:55](../research/five-split-strengthening/two.md).
- **Quote**: “Equality would force all four exceptional neighbours at each vertex”.
- **Stated label**: PROVEN, pen-and-paper.
- **Evidence present**: the displayed palette recursion and the order-six subgroup argument.
- **Supported label**: PROVEN, pen-and-paper.
- **Verdict**: CLARIFY; fixed in the target during review.
- **Reason**: The raw recurrence gives 13, not 12. If a 13-vertex clique reached that bound, every vertex would retain all four exceptional neighbours, so its size would be divisible by six. The target now includes this step.
- **Path forward**: Keep the equality and divisibility argument when formalizing the proof.

## Scope and independent checks

The independent enumeration visited 4,800,363 support, partition and core choices and checked the expanded case catalogue. The two graph implementations independently returned 42,910 exclusions and the same 88 open cases. A separate audit checked all 144 unit images of each open case and the endpoint lemma, including the midpoint. Those implementations share mathematical bounds and are not a kernel proof of their full search.

For the 162-site extension, an independent scan reproduced the 31,915 supports and 95,939 selections. A separate enumeration checked all 3⁵ terminal states and recovered the 504 additional graph partitions. Both graph checkers excluded all of them. The extension still depends on the pinned calculation's coverage and graph deductions; it does not establish the six-split result in Lean.

The proof of the at-most-two-exception statement also holds for cyclic five-coloured graphs under the stated triangle condition, without assuming that the graph comes from a word. This is stronger than the word-specific consequence; neither result is presented as closing the five-split branch.

## Required before CERTIFIED

Complete the claim-by-claim audit of the graph-search implementations and their shared numerical bounds, and check their composition with the catalogue and endpoint lemma. A Lean or other small-certificate replay would be an optional way to reduce the computational trust boundary.
