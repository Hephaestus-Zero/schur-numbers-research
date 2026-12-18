/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Std

/-!
# Two-colour bound from a difference Ramsey premise

Each translated class has the same cardinality as the original class. Three
pairwise intersections vanish and the remaining three have no edge in either
of the two colours. This module proves the resulting counting bound from the
explicit cardinality premise `DifferenceBound`. Connecting that premise to
`TriangleRamsey 4 62` requires the project's Mathlib-backed API.
-/

namespace ClassicalSchur.TwoColourCore

def count (n : Nat) (P : Nat → Bool) : Nat := (List.range (n+1)).countP P

def shift (n a : Nat) (P : Nat → Bool) (x : Nat) : Bool :=
  (x+a ≤ n) && P (x+a)

theorem count_shift {n a : Nat} {P : Nat → Bool} (ha : a ≤ n)
    (hmin : ∀ x, x < a → P x = false) : count n (shift n a P) = count n P := by
  unfold count
  have hr : n+1 = a + (n+1-a) := by omega
  conv =>
    rhs
    rw [hr, List.range_add, List.countP_append, List.countP_map]
  have hzero : (List.range a).countP P = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    have hx' : x < a := List.mem_range.mp hx
    simp [hmin x hx']
  rw [hzero, Nat.zero_add]
  have hcut : (List.range (n+1)).countP (shift n a P) =
      (List.range (n+1-a)).countP (shift n a P) := by
    have hsplit : n+1 = (n+1-a) + a := by omega
    conv =>
      lhs
      rw [hsplit, List.range_add, List.countP_append, List.countP_map]
    have hz : (List.range a).countP ((shift n a P) ∘ (fun x => n+1-a+x)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro x hx
      simp only [Function.comp_apply, shift, Bool.and_eq_true, decide_eq_true_eq, not_and]
      omega
    simp only [hz, Nat.add_zero]
  rw [hcut]
  apply List.countP_congr
  intro x hx
  simp only [Function.comp_apply, shift, Bool.and_eq_true, decide_eq_true_eq]
  have hx' := List.mem_range.mp hx
  have ha' : x + a ≤ n := by omega
  have ha2 : a + x ≤ n := by omega
  simp [ha2, Nat.add_comm]

theorem four_set_count (xs : List Nat) (A B C D : Nat → Bool)
    (ab : ∀ x ∈ xs, ¬ (A x = true ∧ B x = true))
    (ac : ∀ x ∈ xs, ¬ (A x = true ∧ C x = true))
    (bd : ∀ x ∈ xs, ¬ (B x = true ∧ D x = true)) :
    xs.countP A + xs.countP B + xs.countP C + xs.countP D ≤
      xs.length + xs.countP (fun x => A x && D x) +
      xs.countP (fun x => B x && C x) + xs.countP (fun x => C x && D x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := ih (fun y hy => ab y (by simp [hy]))
      (fun y hy => ac y (by simp [hy])) (fun y hy => bd y (by simp [hy]))
    have h1 := ab x (by simp)
    have h2 := ac x (by simp)
    have h3 := bd x (by simp)
    simp only [List.countP_cons, List.length_cons] at *
    cases ha : A x <;> cases hb : B x <;> cases hc : C x <;> cases hd : D x <;>
      simp_all <;> omega

/-- A colour class on the positive part of the interval. -/
def colour (n : Nat) {α : Type} [DecidableEq α] (c : Nat → α) (i : α) (x : Nat) : Bool :=
  decide (1 ≤ x ∧ x ≤ n ∧ c x = i)

/-- A cardinality form of the four-colour Ramsey input. -/
def DifferenceBound (n r : Nat) {α : Type} (c : Nat → α) (i j : α) : Prop :=
  ∀ P : Nat → Bool,
    (∀ x y, x ≤ n → y ≤ n → x < y → P x = true → P y = true →
      c (y-x) ≠ i ∧ c (y-x) ≠ j) → count n P ≤ r

theorem colour_diff {n : Nat} {α : Type} [DecidableEq α] {c : Nat → α} {i : α}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    {x y : Nat} (hxy : x < y) (hx : colour n c i x = true)
    (hy : colour n c i y = true) : c (y-x) ≠ i := by
  simp only [colour, decide_eq_true_eq] at hx hy
  intro heq
  have hsum : (y-x)+x=y := by omega
  apply proper (y-x) x (by omega) (by omega) (by omega)
  exact ⟨heq.trans hx.2.2.symm, by simpa [hsum] using hx.2.2.trans hy.2.2.symm⟩

theorem shift_diff {n a : Nat} {α : Type} [DecidableEq α] {c : Nat → α} {i : α}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    {x y : Nat} (hxy : x < y) (hx : shift n a (colour n c i) x = true)
    (hy : shift n a (colour n c i) y = true) : c (y-x) ≠ i := by
  simp only [shift, Bool.and_eq_true, decide_eq_true_eq] at hx hy
  have hd : (y+a)-(x+a) = y-x := by omega
  rw [← hd]
  exact colour_diff proper (by omega) hx.2 hy.2

/-- A positive occurrence gives a least occurrence, with no finite-set imports. -/
theorem least_colour {n : Nat} {α : Type} [DecidableEq α] {c : Nat → α} {i : α}
    (hex : ∃ x, colour n c i x = true) :
    ∃ a, colour n c i a = true ∧ ∀ x, x < a → colour n c i x = false := by
  obtain ⟨w,hw⟩ := hex
  induction w using Nat.strongRecOn with
  | ind w ih =>
    by_cases h : ∃ x, x < w ∧ colour n c i x = true
    · obtain ⟨x,hx,hc⟩ := h
      exact ih x hx hc
    · refine ⟨w,hw,?_⟩
      intro x hx
      cases he : colour n c i x with
      | false => rfl
      | true => exact False.elim (h ⟨x,hx,he⟩)

/-- If both colours have a least site, the two-colour cap follows from a
Ramsey bound on sets whose positive distances avoid those two colours. -/
theorem pair_cap {n r a b : Nat} {α : Type} [DecidableEq α] {c : Nat → α}
    {i j : α} (hij : i ≠ j)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (hA : colour n c i a = true) (hB : colour n c j b = true)
    (hmina : ∀ x, x < a → colour n c i x = false)
    (hminb : ∀ x, x < b → colour n c j x = false)
    (ramsey : DifferenceBound n r c i j) :
    2*(count n (colour n c i) + count n (colour n c j)) ≤ n+1+3*r := by
  let A := colour n c i
  let B := colour n c j
  let C := shift n a A
  let D := shift n b B
  have hna : a ≤ n := by
    have h : 1 ≤ a ∧ a ≤ n ∧ c a = i := by simpa [colour] using hA
    exact h.2.1
  have hnb : b ≤ n := by
    have h : 1 ≤ b ∧ b ≤ n ∧ c b = j := by simpa [colour] using hB
    exact h.2.1
  have ha : 1 ≤ a ∧ c a = i := by
    have hh : 1 ≤ a ∧ a ≤ n ∧ c a = i := by simpa [A, colour] using hA
    exact ⟨hh.1,hh.2.2⟩
  have hb : 1 ≤ b ∧ c b = j := by
    have hh : 1 ≤ b ∧ b ≤ n ∧ c b = j := by simpa [B, colour] using hB
    exact ⟨hh.1,hh.2.2⟩
  have hab : ∀ x ∈ List.range (n+1), ¬ (A x = true ∧ B x = true) := by
    intro x _ ⟨hx,hy⟩
    simp only [A,B,colour,decide_eq_true_eq] at hx hy
    exact hij (hx.2.2.symm.trans hy.2.2)
  have hac : ∀ x ∈ List.range (n+1), ¬ (A x = true ∧ C x = true) := by
    intro x _ ⟨hx,hy⟩
    have hx' : 1 ≤ x ∧ x ≤ n ∧ c x = i := by simpa [A,colour] using hx
    have hy' : x+a ≤ n ∧ A (x+a) = true := by simpa [C,shift] using hy
    have hc' : c (x+a) = i := by
      have hh : 1 ≤ x+a ∧ x+a ≤ n ∧ c (x+a) = i := by simpa [A,colour] using hy'.2
      exact hh.2.2
    apply proper x a hx'.1 ha.1 hy'.1
    exact ⟨hx'.2.2.trans ha.2.symm, by simpa using ha.2.trans hc'.symm⟩
  have hbd : ∀ x ∈ List.range (n+1), ¬ (B x = true ∧ D x = true) := by
    intro x _ ⟨hx,hy⟩
    have hx' : 1 ≤ x ∧ x ≤ n ∧ c x = j := by simpa [B,colour] using hx
    have hy' : x+b ≤ n ∧ B (x+b) = true := by simpa [D,shift] using hy
    have hc' : c (x+b) = j := by
      have hh : 1 ≤ x+b ∧ x+b ≤ n ∧ c (x+b) = j := by simpa [B,colour] using hy'.2
      exact hh.2.2
    apply proper x b hx'.1 hb.1 hy'.1
    exact ⟨hx'.2.2.trans hb.2.symm, by simpa using hb.2.trans hc'.symm⟩
  have had : count n (fun x => A x && D x) ≤ r := by
    apply ramsey
    intro x y _ _ hxy hx hy
    simp only [Bool.and_eq_true] at hx hy
    exact ⟨colour_diff proper hxy hx.1 hy.1, shift_diff proper hxy hx.2 hy.2⟩
  have hbc : count n (fun x => B x && C x) ≤ r := by
    apply ramsey
    intro x y _ _ hxy hx hy
    simp only [Bool.and_eq_true] at hx hy
    exact ⟨shift_diff proper hxy hx.2 hy.2, colour_diff proper hxy hx.1 hy.1⟩
  have hcd : count n (fun x => C x && D x) ≤ r := by
    apply ramsey
    intro x y _ _ hxy hx hy
    simp only [Bool.and_eq_true] at hx hy
    exact ⟨shift_diff proper hxy hx.1 hy.1, shift_diff proper hxy hx.2 hy.2⟩
  have h := four_set_count (List.range (n+1)) A B C D hab hac hbd
  have hC : count n C = count n A := count_shift hna hmina
  have hD : count n D = count n B := count_shift hnb hminb
  change count n A + count n B + count n C + count n D ≤ _ at h
  simp only [List.length_range] at h
  change count n A + count n B + count n C + count n D ≤
    n+1 + count n (fun x => A x && D x) +
      count n (fun x => B x && C x) + count n (fun x => C x && D x) at h
  change 2*(count n A + count n B) ≤ n+1+3*r
  omega

/-- Every two distinct occurring colours satisfy the same bound. -/
theorem pair_cap_of_occurs {n r : Nat} {α : Type} [DecidableEq α] {c : Nat → α}
    {i j : α} (hij : i ≠ j)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (hA : ∃ x, colour n c i x = true) (hB : ∃ x, colour n c j x = true)
    (ramsey : DifferenceBound n r c i j) :
    2*(count n (colour n c i) + count n (colour n c j)) ≤ n+1+3*r := by
  obtain ⟨a,ha,hmina⟩ := least_colour hA
  obtain ⟨b,hb,hminb⟩ := least_colour hB
  exact pair_cap hij proper ha hb hmina hminb ramsey

/-- Numerical form at length 546 using the 62-vertex Ramsey bound. -/
theorem pair_cap_546 {α : Type} [DecidableEq α] {c : Nat → α}
    {i j : α} (hij : i ≠ j)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (hA : ∃ x, colour 546 c i x = true) (hB : ∃ x, colour 546 c j x = true)
    (ramsey : DifferenceBound 546 61 c i j) :
    count 546 (colour 546 c i) + count 546 (colour 546 c j) ≤ 365 := by
  have h := pair_cap_of_occurs hij proper hA hB ramsey
  omega

end ClassicalSchur.TwoColourCore
