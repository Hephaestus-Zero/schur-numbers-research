/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Growth

/-! # Only colours still available can affect a clique bound -/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit.Cycle

variable {r s : Book} {A : List Colour}

private theorem count_eq (a : ∀ i ∈ A, r i = s i)
    {d e : Colour → Nat} (h : ∀ i ∈ A, d i = e i) :
    count r A d = count s A e := by
  have same (n : Nat) : sharp r A d n = sharp s A e n := by
    unfold sharp
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor <;> intro t i m
    · rw [← a _ m,← h _ m]; exact t _ m
    · rw [a _ m,h _ m]; exact t _ m
  unfold count
  dsimp only
  rw [List.map_congr_left h,same]

theorem capacity_eq (k : Nat) (a : ∀ i ∈ A, r i = s i) :
    capacity r k A = capacity s k A := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    have d (i : Colour) (h : i ∈ A) :
        (r i).charge A + capacity r k (A.erase i) =
        (s i).charge A + capacity s k (A.erase i) := by
      rw [a _ h,ih (fun j m => a j (List.mem_of_mem_erase m))]
    have h := count_eq a (d := fun i => (r i).charge A + capacity r k (A.erase i))
      (e := fun i => (s i).charge A + capacity s k (A.erase i)) d
    match A with
    | [] => rfl
    | [i] => exact congrArg Spec.mono (a i (by simp))
    | [i,j] =>
      rw [capacity,capacity]
      dsimp only
      rw [h]
      unfold trim
      rw [a i (by simp),a j (by simp)]
    | _::_::_::_ => exact h

end ClassicalSchur.Coupled.Growth
