<!-- GENERATED FILE — DO NOT EDIT -->

> **Generated artifact — do not edit.**
> Captured `proof-blueprint spine` output: a point-in-time dump of the
> kernel-mined spine, not authored prose. Hand edits cannot change proof state —
> this file is not an `anchor` input and no gate reads it. For live truth, run
> `proof-blueprint spine`; to refresh the snapshot, re-run the generator
> (`lake-build` rewrites it after every successful build).

spine rooted at: ClassicalSchur.schurNumber_six
(this is a [publish] target_symbol — the claim being gated)
approved axioms: core
open: 9/900 node(s)
spine source: 13170 line(s) of lean across 900 decl(s)

open obligations (7):
  💧 ClassicalSchur.BlueprintS6.noFive  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_exactlyFive  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_initial13  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_otherSignatures  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_signature905  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_sixTo272  [sorry]
  💧 ClassicalSchur.BlueprintS6.ramseyFour60  [sorry]
  ❌ Total sorryAx == 7

(open branches only — closed subtrees collapsed; --full for everything)
└── ClassicalSchur.schurNumber_six  ⚓ 01a28745 (YOU) — Checking the remaining row exclusions, NoFive and the cited Ramsey input.
    ├── ClassicalSchur.BlueprintS6.noFive  [💧]
    │   ├── sorryAx  [💧 sorry]
    │   └── ✓ 1 closed dep(s)
    ├── ClassicalSchur.BlueprintS6.ramseyFour60  [💧]
    │   ├── sorryAx  [💧 sorry]
    │   └── ✓ 1 closed dep(s)
    ├── ClassicalSchur.BlueprintS6.remainingRows
    │   ├── ClassicalSchur.BlueprintS6.no_initial13  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 6 closed dep(s)
    │   ├── ClassicalSchur.BlueprintS6.no_signature905  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 6 closed dep(s)
    │   ├── ClassicalSchur.BlueprintS6.no_otherSignatures  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 6 closed dep(s)
    │   ├── ClassicalSchur.BlueprintS6.no_exactlyFive  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 5 closed dep(s)
    │   ├── ClassicalSchur.BlueprintS6.no_sixTo272  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 5 closed dep(s)
    │   └── ✓ 10 closed dep(s)
    └── ✓ 2 closed dep(s)

❌ NOT kernel-complete — spine of `ClassicalSchur.schurNumber_six` has:
  - reaches sorry via 7 symbol(s)
  - unapproved axiom on spine: sorryAx (Total sorryAx == 7)

unimported files (2 file(s), 33 symbol(s), 7 sorry — never reached by any lake import chain) — --full to list

comparator packages exempt from the off-spine checks: 25 declaration(s), 11 sorry, in 2 file(s) (the challenge and solution modules of comparator/six/config.json)

name collisions: 11 fully-qualified name(s) declared in ≥2 files
⚠  off-spine / identical-copy collisions (11):
  ⚠ SchurSixClaims.BlueprintS6.exists_schurColoring545  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.ObstructionClosure546.unique_row  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.noFive_iff_schurNumber_le  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_lower  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_bounds  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_five_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_obligations  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_rows_noFive  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
  ⚠ SchurSixClaims.schurNumber_six_of_seven_rows  (2 distinct bodies across 2 files)
       comparator/six/SchurSixChallenge.lean
       comparator/six/SchurSixSolution.lean
