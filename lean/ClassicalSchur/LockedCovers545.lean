/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedData545

/-! Five tests from `research/edit-bound-545/covers.out`.
An index x denotes the complementary pair (x, 546 − x). -/

namespace ClassicalSchur.Locked545

def tests : List (List Nat) :=
  [[13, 39, 65, 117, 143, 169, 195, 221, 247],
   [39, 42, 84, 117, 126, 168, 195, 210, 252],
   [13, 65, 104, 117, 143, 169, 221, 247, 260],
   [13, 26, 39, 65, 143, 169, 208, 221, 247],
   [13, 52, 65, 130, 143, 169, 195, 221, 247]]

theorem tests_size : tests.length = 5 ∧ tests.Nodup ∧
    ∀ t ∈ tests, t.length = 9 ∧ t.Nodup ∧ ∀ x ∈ t, 1 ≤ x ∧ x ≤ 273 := by
  decide +kernel

private def check (K t : List Nat) : Bool :=
  (List.range 6).all fun c => t.any fun x =>
    K[x-1]? == some c && K[545-x]? == some c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : (cores.all fun K => tests.all (check K)) = true := by
  decide +kernel

theorem fixed_pairs {K t : List Nat} (hK : K ∈ cores) (ht : t ∈ tests) (c : Fin 6) :
    ∃ x ∈ t, K[x-1]? = some c.val ∧ K[545-x]? = some c.val := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked K hK) t ht
  unfold check at h
  simpa only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using
    List.all_eq_true.mp h c.val (List.mem_range.mpr c.isLt)

/-- Every completion has a pair of each colour, even without properness. -/
theorem covers {K t : List Nat} {w : Nat → Fin 6}
    (hK : K ∈ cores) (ht : t ∈ tests) (hw : Completes K w) (c : Fin 6) :
    ∃ x ∈ t, w x = c ∧ w (546-x) = c := by
  obtain ⟨x, hx, h₁, h₂⟩ := fixed_pairs hK ht c
  obtain ⟨lo, hi⟩ := (tests_size.2.2 t ht).2.2 x hx
  refine ⟨x, hx, Fin.ext (hw x c.val lo (by omega) h₁ c.isLt), ?_⟩
  apply Fin.ext
  apply hw (546-x) c.val (by omega) (by omega) _ c.isLt
  rwa [show 546-x-1 = 545-x by omega]

end ClassicalSchur.Locked545
