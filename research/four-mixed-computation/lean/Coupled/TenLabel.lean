/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.TenRelations

/-! # Translate a short relation back to the original labels -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit ThreeSplit.Cycle Growth GreedyEndpoint ObstructionClosure546

variable {x y a b : Nat} {w : Nat → Fin 6}

theorem selected_sign (w : Nat → Fin 6) (x : Nat) :
    chosen w x = x ∨ chosen w x = 546-x := by
  unfold chosen MixedPairCore.selected
  split <;> simp

private theorem fold_chosen (hx : Pick x) : fold (chosen w x) = x := by
  have h := selected_sign w x
  unfold Pick at hx
  unfold fold MixedPairCore.rep
  omega

private theorem fold_twice (hx : Pick x) : fold (shift (chosen w x) (chosen w x)) = fold (2*x) := by
  have h := selected_sign w x
  unfold Pick at hx
  unfold fold shift MixedPairCore.rep
  rcases h with h|h <;> rw [h] <;> omega

private theorem fold_thrice (hx : Pick x) :
    fold (opposite (triple (chosen w x))) = fold (triple x) := by
  have h := selected_sign w x
  unfold Pick at hx
  unfold fold triple opposite MixedPairCore.rep
  rcases h with h|h <;> rw [h] <;> by_cases g : x < 182 <;> omega

private theorem twins_fold (h : Eight.twins a b) (hb : b < 546) : fold a = fold b := by
  unfold Eight.twins opposite at h
  unfold fold MixedPairCore.rep
  omega

theorem relation (hx : Pick x) (hy : Pick y) (ne : x ≠ y)
    (bad : ¬(offsets (chosen w x) (chosen w y)).Nodup) : Related x y := by
  have a := selected_sign w x
  have b := selected_sign w y
  have i := hx
  have j := hy
  unfold Pick at i j
  have s := short (by unfold extra pos; omega) (by unfold extra pos; omega)
    (by omega) (by omega) bad
  rcases s with h|h|h|h|h|h
  · left
    exact (fold_chosen hy (w := w)).symm.trans
      ((twins_fold h (Nat.mod_lt _ (by decide))).trans (fold_twice hx))
  · right; left
    exact (fold_chosen hx (w := w)).symm.trans
      ((twins_fold h (Nat.mod_lt _ (by decide))).trans (fold_twice hy))
  · right; right; left
    exact (fold_chosen hy (w := w)).symm.trans ((congrArg fold h).trans (fold_thrice hx))
  · right; right; right; left
    exact (fold_chosen hx (w := w)).symm.trans ((congrArg fold h).trans (fold_thrice hy))
  · right; right; right; right; unfold shift at h; omega
  · right; right; right; right; unfold shift at h; omega

end ClassicalSchur.Coupled.Ten
