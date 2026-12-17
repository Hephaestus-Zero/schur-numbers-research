/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.IndependentSites

/-!
# Counting selections from six colour masks

Each mask records which positions allow the corresponding colour.
The product can be computed from the six bits at each position.
-/

namespace ClassicalSchur.IndependentSites

open scoped BigOperators

/-- The allowed colours at a position, as recorded by the six masks. -/
def maskLists (m : Fin 6 → ℕ) (i : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun c => (m c).testBit i = true

private def countMaskBits (m : Fin 6 → ℕ) (i : ℕ) : ℕ :=
  ((m 0).testBit i).toNat + ((m 1).testBit i).toNat + ((m 2).testBit i).toNat +
    ((m 3).testBit i).toNat + ((m 4).testBit i).toNat + ((m 5).testBit i).toNat

/-- The product of the six-mask counts at positions `1` through `n`. -/
def maskVolume (m : Fin 6 → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => maskVolume m n * countMaskBits m (n + 1)

private theorem maskLists_card (m : Fin 6 → ℕ) (i : ℕ) :
    (maskLists m i).card = countMaskBits m i := by
  have toNat (b : Bool) : (if b = true then (1 : ℕ) else 0) = b.toNat := by
    cases b <;> rfl
  simp only [maskLists, Finset.card_filter, toNat, Fin.sum_univ_six, countMaskBits]

/-- The computable volume counts the product of the list cardinalities. -/
theorem maskVolume_eq (m : Fin 6 → ℕ) (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (maskLists m i).card) = maskVolume m n := by
  induction n with
  | zero =>
      rw [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty, maskVolume]
  | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), ih, maskLists_card, maskVolume]

end ClassicalSchur.IndependentSites
