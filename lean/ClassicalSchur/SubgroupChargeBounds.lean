import Mathlib

/-! Charge arithmetic for task 60 in the main repository's
`docs/audits/s6-early-witness-2026-12-17/step-ball.md`. Coset partitions
and the column occupancy counts are inputs to these bounds. -/

namespace ClassicalSchur.SubgroupChargeBounds

open Finset

private theorem rounded_le {m cap k : ℕ} (hcap : 0 < cap) (hm : m ≤ cap * k) :
    (m + (cap - 1)) / cap ≤ k :=
  (Nat.div_le_iff_le_mul_add_pred hcap).2 (Nat.add_le_add_right hm _)

/-- If every occupied coset has between `L` and `U` sites, total size
`m` requires at least `ceil(m/U)` occupied cosets. -/
theorem size_occupancy {Q : Type*} (S : Finset Q) (n : Q → ℕ) (L U : ℕ)
    (hL : ∀ q ∈ S, L ≤ n q) (hU : ∀ q ∈ S, n q ≤ U) (hcap : 0 < U) :
    let m := ∑ q ∈ S, n q
    let k := (m + (U - 1)) / U
    k ≤ S.card ∧ k * L ≤ m := by
  dsimp only
  set m := ∑ q ∈ S, n q
  have hupper : m ≤ U * S.card := by
    simpa [Nat.mul_comm] using sum_le_sum hU
  have hk := rounded_le hcap hupper
  exact ⟨hk, (Nat.mul_le_mul_right L hk).trans (by simpa using sum_le_sum hL)⟩

/-- Columns within a coset reduce its charge by one exactly when full.
The first inequality on `f` counts the sites in full columns. The second
counts at most two sites in every other column, where `r` is the number
of columns in the coset. -/
theorem aligned_coset_charge (n f L U r : ℕ)
    (hL : L ≤ n) (hU : n ≤ U) (hfull : 3 * f ≤ n) (hother : n ≤ 2 * r + f) :
    (2 * L + 2) / 3 ≤ n - f ∧ n - f ≤ min U (2 * r) := by
  constructor
  · omega
  · exact le_min (by omega) (by omega)

/-- When full columns lie in single cosets, aggregate the lower and
upper charge bounds on the occupied cosets. -/
theorem aligned_occupancy {Q : Type*} (S : Finset Q) (n f : Q → ℕ) (L U r : ℕ)
    (hL : ∀ q ∈ S, L ≤ n q) (hU : ∀ q ∈ S, n q ≤ U)
    (hfull : ∀ q ∈ S, 3 * f q ≤ n q) (hother : ∀ q ∈ S, n q ≤ 2 * r + f q)
    (hcap : 0 < min U (2 * r)) :
    let c := ∑ q ∈ S, (n q - f q)
    let V := min U (2 * r)
    let k := (c + (V - 1)) / V
    k ≤ S.card ∧ k * ((2 * L + 2) / 3) ≤ c ∧
      k * L ≤ ∑ q ∈ S, n q ∧ k * L ≤ 3 * c / 2 := by
  dsimp only
  set c := ∑ q ∈ S, (n q - f q)
  set V := min U (2 * r)
  set k := (c + (V - 1)) / V
  have hc : c ≤ V * S.card := by
    calc
      c ≤ ∑ _q ∈ S, V := sum_le_sum fun q hq =>
        (aligned_coset_charge _ _ _ _ _ (hL q hq) (hU q hq) (hfull q hq) (hother q hq)).2
      _ = V * S.card := by simp [Nat.mul_comm]
  have hk : k ≤ S.card := rounded_le hcap hc
  have hlow : S.card * ((2 * L + 2) / 3) ≤ c := by
    simpa using sum_le_sum (s := S) fun q hq =>
      (aligned_coset_charge _ _ _ _ _ (hL q hq) (hU q hq) (hfull q hq) (hother q hq)).1
  have hsize : k * L ≤ ∑ q ∈ S, n q :=
    (Nat.mul_le_mul_right L hk).trans (by simpa using sum_le_sum hL)
  have hdouble : ∑ q ∈ S, 2 * n q ≤ ∑ q ∈ S, 3 * (n q - f q) := by
    apply sum_le_sum
    intro q hq
    have := hfull q hq
    omega
  rw [← mul_sum, ← mul_sum] at hdouble
  refine ⟨hk, (Nat.mul_le_mul_right _ hk).trans hlow, hsize, ?_⟩
  apply (Nat.le_div_iff_mul_le (by decide)).2
  simpa only [Nat.mul_comm (k * L) 2] using (Nat.mul_le_mul_left 2 hsize).trans hdouble

private def complete (a : ℕ) : ℕ := if a = 3 then 1 else 0

private theorem split_group_charge (a n f L : ℕ)
    (hL : a * L ≤ n) (hfull : 3 * f ≤ n) (hincomplete : a ≠ 3 → f = 0) :
    (a - complete a) * L ≤ n - f := by
  by_cases h : a = 3
  · subst a
    change 2 * L ≤ n - f
    omega
  · simpa [complete, h, hincomplete h] using hL

/-- When columns cross three cosets, index the groups of three by `Q`.
For each group `a` is the occupied-coset count, `n` the number of
sites, and `f` the number of full columns. -/
theorem split_occupancy {Q : Type*} (S : Finset Q) (a n f : Q → ℕ) (L U : ℕ)
    (hL : ∀ q ∈ S, a q * L ≤ n q) (hU : ∀ q ∈ S, n q ≤ a q * U)
    (hfull : ∀ q ∈ S, 3 * f q ≤ n q)
    (hincomplete : ∀ q ∈ S, a q ≠ 3 → f q = 0) (hcap : 0 < U) :
    let c := ∑ q ∈ S, (n q - f q)
    let k := (c + (U - 1)) / U
    k ≤ ∑ q ∈ S, a q ∧ (k - k / 3) * L ≤ c ∧
      k * L ≤ ∑ q ∈ S, n q ∧ k * L ≤ 3 * c / 2 := by
  dsimp only
  set c := ∑ q ∈ S, (n q - f q)
  set k := (c + (U - 1)) / U
  set m := ∑ q ∈ S, a q
  have hc : c ≤ U * m := by
    rw [mul_sum]
    exact sum_le_sum fun q hq =>
      (Nat.sub_le _ _).trans (by simpa [Nat.mul_comm] using hU q hq)
  have hk : k ≤ m := rounded_le hcap hc
  set b := ∑ q ∈ S, complete (a q)
  set s := ∑ q ∈ S, (a q - complete (a q))
  have hb : 3 * b ≤ m := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    by_cases h : a q = 3 <;> simp [complete, h]
  have hsb : s + b = m := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    by_cases h : a q = 3 <;> simp [complete, h]
  have hslow : s * L ≤ c := by
    rw [sum_mul]
    exact sum_le_sum fun q hq => split_group_charge _ _ _ _ (hL q hq) (hfull q hq)
      (hincomplete q hq)
  have hmono : Monotone (fun j : ℕ => j - j / 3) :=
    monotone_nat_of_le_succ (by intro j; omega)
  have hks : k - k / 3 ≤ s := (hmono hk).trans (by
    change m - m / 3 ≤ s
    omega)
  have hsize : k * L ≤ ∑ q ∈ S, n q :=
    (Nat.mul_le_mul_right L hk).trans (by rw [sum_mul]; exact sum_le_sum hL)
  have hdouble : ∑ q ∈ S, 2 * n q ≤ ∑ q ∈ S, 3 * (n q - f q) := by
    apply sum_le_sum
    intro q hq
    have := hfull q hq
    omega
  rw [← mul_sum, ← mul_sum] at hdouble
  refine ⟨hk, (Nat.mul_le_mul_right L hks).trans hslow, hsize, ?_⟩
  apply (Nat.le_div_iff_mul_le (by decide)).2
  simpa only [Nat.mul_comm (k * L) 2] using (Nat.mul_le_mul_left 2 hsize).trans hdouble

end ClassicalSchur.SubgroupChargeBounds
