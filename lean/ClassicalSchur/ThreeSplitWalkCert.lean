/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitWalk

/-!
# Kernel check for the exceptional relation 182 + 2a + b = 0

Only the value of `a` is needed. The cases 91 and 455 would give
`b = 182` and `b = 0`, respectively.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

private def check (a : Nat) : Bool :=
  let b := (1092 - 182 - (2*a % 546)) % 546
  !decide (extra b) || Walk.search [182,a,b] 12 [0]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem verified : reps.all check = true := by
  simp only [reps, List.all_cons, List.all_nil, Bool.and_eq_true_iff, and_true]
  repeat' first | apply And.intro | decide +kernel

theorem walk_checked {a b : Nat} (ha : a ∈ reps) (hb : extra b)
    (rel : (182 + 2*a + b) % 546 = 0) :
    Walk.search [182,a,b] 12 [0] = true := by
  have h := List.all_eq_true.mp verified a ha
  have := hb.1.2
  have e : (1092 - 182 - (2*a % 546)) % 546 = b := by omega
  simpa only [check,e,hb,decide_true,Bool.not_true,Bool.false_or] using h

end ClassicalSchur.ThreeSplit.Cycle
