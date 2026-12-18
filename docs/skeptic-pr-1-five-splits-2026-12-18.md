# Math Skeptic Audit: public research repository PR #1

**Target**: [PR #1](https://github.com/mysticflounder/schur-numbers-research/pull/1), head `22dc15802c5d5f1163fea51bb0bbca75ec0810ff`; [linked computation](https://github.com/Hephaestus-Zero/schur-numbers-research/tree/164eb8b51208766d977239b4d5362db397e995bb/research/schur-546) at `164eb8b51208766d977239b4d5362db397e995bb`.
**Date**: 2026-12-18
**Verdict**: NEEDS WORK — independent numerical replays passed, but the full mathematical argument has not been exhaustively audited end to end. This verdict does not assert that the claim is false, or that the PR misrepresents its status.
**Claims audited**: 5 (4 confirmed on the stated computational basis, 0 downgraded, 0 upgraded, 0 restated, 1 clarification, 0 strengthen candidates).

## Summary

The PR explicitly identifies the general result as a computational claim for review and says the full search still needs independent review. Its worked example passed an independent reconstruction. A separate implementation reproduced the five-split input enumeration and matched its outputs to the recorded exclusions. Alternate graph replays and the smaller-split checks passed. The alternate implementations share mathematical deductions and mark data, and this review did not exhaustively audit all of those deductions. That limit concerns the scope of this audit, not a demonstrated defect in the PR.

## Claim ledger

| ID | Location | Claim | Stated label | Supported label in this audit | Verdict |
|---|---|---|---|---|---|
| C1 | [README:18–20](https://github.com/mysticflounder/schur-numbers-research/blob/22dc15802c5d5f1163fea51bb0bbca75ec0810ff/research/five-splits-546/README.md#L18-L20) | The chosen example is excluded by the degree bound. | Implicit proof with finite checks | EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the precise terminal-vector hypothesis. | Confirmed with clarification below. |
| C2 | [README:67–119](https://github.com/mysticflounder/schur-numbers-research/blob/22dc15802c5d5f1163fea51bb0bbca75ec0810ff/research/five-splits-546/README.md#L67-L119) | The finite row maxima and subsequent degree calculation produce at most 543 neighbours. | Implicit proof with finite checks | EMPIRICALLY VERIFIED by independent enumeration and review of the stated argument. | Confirmed. |
| C3 | [README:8–14](https://github.com/mysticflounder/schur-numbers-research/blob/22dc15802c5d5f1163fea51bb0bbca75ec0810ff/research/five-splits-546/README.md#L8-L14) | The full five-split family is excluded. | Computational result for review | EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the mathematical reductions, by independent enumeration and alternate graph replays. | Numerically confirmed; full proof audit remains open. |
| C4 | [README:3–6](https://github.com/mysticflounder/schur-numbers-research/blob/22dc15802c5d5f1163fea51bb0bbca75ec0810ff/research/five-splits-546/README.md#L3-L6) | There are at least six splits. | Computational result for review | EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the mathematical reductions, by the replays including the smaller-split cases. | Numerically confirmed; full proof audit remains open. |
| C5 | [README:18–30](https://github.com/mysticflounder/schur-numbers-research/blob/22dc15802c5d5f1163fea51bb0bbca75ec0810ff/research/five-splits-546/README.md#L18-L30) | The five chosen endpoints avoid the terminal colour. | Implicit deduction | EMPIRICALLY VERIFIED for the stated three-site vector; the sentence in isolation leaves the vector size implicit. | CLARIFY. |

## Findings

### F1: State the exact terminal vector in the worked example

- **Pass**: negative.
- **Location**: [README:18–19](https://github.com/mysticflounder/schur-numbers-research/blob/22dc15802c5d5f1163fea51bb0bbca75ec0810ff/research/five-splits-546/README.md#L18-L19).
- **Quote**: “Suppose the splits are 78, 104, 143, 182 and 195, and the colour of 546 occurs at 78, 195 and 546.”
- **Stated label**: implicit mathematical hypothesis.
- **Evidence present**: the section heading and linked matrix identify the example as a three-site terminal vector.
- **Actual label**: EMPIRICALLY VERIFIED with that exact terminal-vector hypothesis.
- **Verdict**: CLARIFY, nonblocking.
- **Reason**: The later selection uses 104, 143 and 182 as endpoints of nonterminal colour. The sentence alone does not rule out additional terminal-colour occurrences; the surrounding context supplies the missing specificity.
- **Path forward**: Say that the colour of 546 occurs *exactly* at 78, 195 and 546, or separately establish that the selected endpoints avoid it.

## Evidence and boundaries

- Running the submitted Python checker reproduced the four forced triangles and row maxima. A separate enumeration confirmed the only optional A-label is 21, the sole triangle type outside A is `(14,14,14)`, and the A, AB, AC row maxima are `(3,9,8)` without 21 and `(4,9,8)` with 21.
- An independent search scanned all 219,790,485 five-element supports containing 182 and recovered the 7,871 supports and 43,255 terminal placements in the recorded map, with no set difference. A separate exact-type enumeration matched the excluded keys for every mapped placement.
- Alternate graph replays passed the 0–4-split cases, all 6,399 excluded aligned and 583 mixed records, and all 840 full-group partitions. The three resulting CSVs were byte-identical to the archived records. These are EMPIRICALLY VERIFIED computations, conditional on the reductions and shared mark data.
- The linked package includes partial Lean checks, including mark records and conditional endpoint selections. This audit did not establish a Lean proof of the complete search, graph exclusions, or their composition. No Lean source is added by this PR.
- No positive-pass upgrade is warranted from the evidence reviewed: the PR already identifies the wider claim as requiring independent review and does not claim to settle the S(6) upper bound.

## Required before CERTIFIED

Complete the claim-by-claim independent audit of the shared mathematical reductions and mark data, and reconcile it with the pinned artifacts. Clarify the exact terminal-vector hypothesis in the worked example.
