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
open: 10/638 node(s)
spine source: 9750 line(s) of lean across 638 decl(s)

open obligations (8):
  💧 ClassicalSchur.BlueprintS6.noFive  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_exactlyFive  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_initial13  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_otherSignatures  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_sevenLast  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_signature905  [sorry]
  💧 ClassicalSchur.BlueprintS6.no_sixTo272  [sorry]
  💧 ClassicalSchur.BlueprintS6.ramseyFour60  [sorry]
  ❌ Total sorryAx == 8

(open branches only — closed subtrees collapsed; --full for everything)
└── ClassicalSchur.schurNumber_six  ⚓ 01a28745 (YOU) — Remaining work: six row exclusions and the NoFive and cited Ramsey inputs; finite search coverage and colouring bridges remain open.
    ├── ClassicalSchur.BlueprintS6.no_proper546
    │   ├── ClassicalSchur.BlueprintS6.no_initial13  [💧]
    │   │   ├── sorryAx  [💧 sorry]
    │   │   └── ✓ 6 closed dep(s)
    │   ├── ClassicalSchur.BlueprintS6.no_sevenLast  [💧]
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
    │   └── ✓ 20 closed dep(s)
    ├── ClassicalSchur.BlueprintS6.noFive  [💧]
    │   ├── sorryAx  [💧 sorry]
    │   └── ✓ 1 closed dep(s)
    ├── ClassicalSchur.BlueprintS6.ramseyFour60  [💧]
    │   ├── sorryAx  [💧 sorry]
    │   └── ✓ 1 closed dep(s)
    └── ✓ 5 closed dep(s)

❌ NOT kernel-complete — spine of `ClassicalSchur.schurNumber_six` has:
  - reaches sorry via 8 symbol(s)
  - unapproved axiom on spine: sorryAx (Total sorryAx == 8)

unimported files (34 file(s), 233 symbol(s), 8 sorry — never reached by any lake import chain) — --full to list

name collisions: 1 fully-qualified name(s) declared in ≥2 files
⚠  off-spine / identical-copy collisions (1):
  ⚠ ClassicalSchur.Locked545.check  (2 distinct bodies across 2 files)
       ClassicalSchur/LockedCovers545.lean
       ClassicalSchur/LockedEdit545.lean
