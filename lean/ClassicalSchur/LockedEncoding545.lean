/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedData545
import ClassicalSchur.Midpoint

/-! The low octal digit records site one. Checking the length prevents a
missing digit above the last site from being read as a fixed zero. -/

namespace ClassicalSchur.Locked545

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem cores_valid :
    cores.all (fun K => K.length == 545 && K.all (· < 8)) = true := by
  decide +kernel

private theorem packed_digit {K : List ℕ} (hd : ∀ x ∈ K, x < 8)
    {n : ℕ} (hn : n < K.length) :
    K[n]? = some ((pack K >>> (3 * n)) % 8) := by
  induction K generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    have hx := hd x (by simp)
    cases n with
    | zero =>
      rw [List.getElem?_cons_zero, pack, Nat.mul_zero, Nat.shiftRight_zero]
      congr 1
      omega
    | succ n =>
      have hs : (x + 8 * pack xs) >>> 3 = pack xs := by
        rw [Nat.shiftRight_eq_div_pow]
        change (x + 8 * pack xs) / 8 = pack xs
        omega
      rw [List.getElem?_cons_succ, pack, Nat.mul_succ, Nat.add_comm (3 * n),
        Nat.shiftRight_add, hs]
      exact ih (fun y hy => hd y (by simp [hy])) (by simpa using hn)

/-- The length check in `cores_valid` makes digit extraction exact throughout 1..545. -/
theorem packed_fixed_digit {K : List ℕ} (hk : K ∈ cores) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 545) :
    K[i - 1]? = some ((pack K >>> (3 * (i - 1))) % 8) := by
  have hv := List.all_eq_true.mp cores_valid K hk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hv
  exact packed_digit hv.2 (by omega)

/-- A fixed three-bit digit determines the colour in every completion. -/
theorem packed_colour {K : List ℕ} {w : ℕ → Fin 6} (hk : K ∈ cores) (hw : Completes K w)
    {i j : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 545) (hj : j < 6)
    (h : ((pack K >>> (3 * (i - 1))) % 8) = j) : (w i).val = j := by
  refine hw i j hi hi' ?_ hj
  rw [packed_fixed_digit hk hi hi', h]

end ClassicalSchur.Locked545
