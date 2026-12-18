/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Abel

/-! Counting neighbours with exceptional differences. -/

namespace ClassicalSchur.ExceptionalPalette

open scoped BigOperators

variable {G C : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq C]

/-- Bound a vertex's neighbours by exceptional differences and ordinary fibres. -/
theorem card_le_of_neighbour_bounds
    (V : Finset G) (S : Finset C) (E : Finset G) (c : G → C) (g : C → ℕ)
    (x : G) (hx : x ∈ V)
    (hpalette : ∀ y ∈ V, y ≠ x → c (y - x) ∈ S)
    (hbound : ∀ i ∈ S,
      ((V.erase x).filter fun y => y - x ∉ E ∧ c (y - x) = i).card ≤ g i) :
    V.card ≤ 1 + E.card + ∑ i ∈ S, g i := by
  classical
  let T := V.erase x
  let B := T.filter fun y => y - x ∈ E
  let N := T.filter fun y => y - x ∉ E
  have hB : B.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun y => y - x)
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro a _ b _ h
      exact sub_left_injective h
  have hN : N.card ≤ ∑ i ∈ S, g i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => c (y - x)) (t := S) (by
      intro y hy
      have hyT := (Finset.mem_filter.mp hy).1
      exact hpalette y (Finset.mem_of_mem_erase hyT) (Finset.ne_of_mem_erase hyT))]
    apply Finset.sum_le_sum
    intro i hi
    simpa [N, T, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using hbound i hi
  have hsplit : B.card + N.card = T.card := by
    exact Finset.card_filter_add_card_filter_not (fun y => y - x ∈ E)
  have herase : T.card + 1 = V.card := Finset.card_erase_add_one hx
  omega

/-- If the neighbour bound is attained, every exceptional translate is present. -/
theorem exceptional_translates_of_card_eq
    (V : Finset G) (S : Finset C) (E : Finset G) (c : G → C) (g : C → ℕ)
    (x : G) (hx : x ∈ V)
    (hpalette : ∀ y ∈ V, y ≠ x → c (y - x) ∈ S)
    (hbound : ∀ i ∈ S,
      ((V.erase x).filter fun y => y - x ∉ E ∧ c (y - x) = i).card ≤ g i)
    (heq : V.card = 1 + E.card + ∑ i ∈ S, g i) :
    ∀ d ∈ E, x + d ∈ V := by
  classical
  let T := V.erase x
  let B := T.filter fun y => y - x ∈ E
  let N := T.filter fun y => y - x ∉ E
  have hB : B.card ≤ E.card := by
    apply Finset.card_le_card_of_injOn (fun y => y - x)
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro a _ b _ h
      exact sub_left_injective h
  have hN : N.card ≤ ∑ i ∈ S, g i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun y => c (y - x)) (t := S) (by
      intro y hy
      have hyT := (Finset.mem_filter.mp hy).1
      exact hpalette y (Finset.mem_of_mem_erase hyT) (Finset.ne_of_mem_erase hyT))]
    apply Finset.sum_le_sum
    intro i hi
    simpa [N, T, Finset.filter_filter, and_assoc, and_left_comm, and_comm] using hbound i hi
  have hsplit : B.card + N.card = T.card := by
    exact Finset.card_filter_add_card_filter_not (fun y => y - x ∈ E)
  have herase : T.card + 1 = V.card := Finset.card_erase_add_one hx
  have hcard : E.card ≤ B.card := by omega
  have himage : B.image (fun y => y - x) = E := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      exact (Finset.mem_filter.mp hy).2
    · rw [Finset.card_image_of_injective _ sub_left_injective]
      exact hcard
  intro d hd
  have hd' : d ∈ B.image (fun y => y - x) := by rw [himage]; exact hd
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hd'
  have hyV : y ∈ V := Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1
  have : x + d = y := by rw [← hyx]; abel
  simpa [this] using hyV

end ClassicalSchur.ExceptionalPalette
