/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.TwoExceptionGeometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Degree counting for two exceptional differences

The degree-sum argument in `research/five-split-strengthening/two.md`.
-/

namespace ClassicalSchur.TwoException

open Finset

def neighbours (c : Vertex → Fin 5) (i : Fin 5) : Finset Vertex :=
  univ.filter fun x => x ≠ 0 ∧ c x = i

private theorem sum_card_neighbours (c : Vertex → Fin 5) :
    ∑ i, (neighbours c i).card = 545 := by
  calc
    ∑ i, (neighbours c i).card = ∑ i : Fin 5, ((univ.filter fun x : Vertex => x ≠ 0).filter
        fun x => c x = i).card := by simp only [neighbours, filter_filter]
    _ = 545 := by
      rw [sum_card_fiberwise_eq_card_filter]
      simp [filter_ne', card_erase_of_mem, ZMod.card]

private theorem card_neighbours_even {c : Vertex → Fin 5} {A i : Fin 5}
    (hsym : ∀ x, c (-x) = c x) (h273 : c 273 = A) (hi : i ≠ A) :
    (neighbours c i).card % 2 = 0 := by
  have hcolour {x : Vertex} (hx : x ∈ neighbours c i) : x ≠ 0 ∧ c x = i := by
    simpa [neighbours] using hx
  have hval {x : Vertex} (hx : x ∈ neighbours c i) : x.val ≠ 273 := by
    intro h
    have he : x = 273 := ZMod.val_injective 546 h
    exact hi ((hcolour hx).2.symm.trans (he ▸ h273))
  have hneg {x : Vertex} (hx : x ∈ neighbours c i) : -x ∈ neighbours c i := by
    simp [neighbours, (hcolour hx).1, hsym, (hcolour hx).2]
  have hsplit (x : Vertex) (hx : x ∈ neighbours c i) :
      (-x).val < 273 ↔ ¬ x.val < 273 := by
    have hpos : 0 < x.val := Nat.pos_of_ne_zero fun h => (hcolour hx).1 ((ZMod.val_eq_zero x).mp h)
    have hne := hval hx
    rw [val_neg_label hpos]
    omega
  have hpairs : ((neighbours c i).filter fun x => x.val < 273).card =
      ((neighbours c i).filter fun x => ¬ x.val < 273).card := by
    refine card_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ (fun x _ => neg_neg x)
      (fun x _ => neg_neg x)
    · intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hneg hx.1, fun h => (hsplit x hx.1).mp h hx.2⟩
    · intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨hneg hx.1, (hsplit x hx.1).mpr hx.2⟩
  have hcards := card_filter_add_card_filter_not (s := neighbours c i) (fun x => x.val < 273)
  omega

/-- Under the degree bounds, colour `A` has degree at least 65 and two
other colours attain degree 120. -/
theorem two_large {c : Vertex → Fin 5} {A : Fin 5} (hsym : ∀ x, c (-x) = c x)
    (h273 : c 273 = A) (hA : (neighbours c A).card ≤ 69)
    (hOther : ∀ i, i ≠ A → (neighbours c i).card ≤ 120) :
    65 ≤ (neighbours c A).card ∧ ∃ i j, i ≠ A ∧ j ≠ A ∧ i ≠ j ∧
      (neighbours c i).card = 120 ∧ (neighbours c j).card = 120 := by
  let degree (i : Fin 5) := (neighbours c i).card
  let others := (univ : Finset (Fin 5)).erase A
  have hmem {i : Fin 5} (hi : i ∈ others) : i ≠ A := (mem_erase.mp hi).1
  have htotal : (∑ i ∈ others, degree i) + degree A = 545 := by
    rw [sum_erase_add univ degree (mem_univ A)]
    exact sum_card_neighbours c
  have hcard : others.card = 4 := by simp [others, card_erase_of_mem]
  have hsum : (∑ i ∈ others, degree i) ≤ 480 := by
    simpa [hcard] using sum_le_card_nsmul others degree 120 (fun i hi => hOther i (hmem hi))
  constructor
  · change 65 ≤ degree A
    omega
  let full := others.filter fun i => degree i = 120
  let smaller := others.filter fun i => degree i ≠ 120
  have hsplit : (∑ i ∈ full, degree i) + (∑ i ∈ smaller, degree i) = ∑ i ∈ others, degree i :=
    sum_filter_add_sum_filter_not others (fun i => degree i = 120) degree
  have hcounts : full.card + smaller.card = 4 :=
    (card_filter_add_card_filter_not (s := others) (fun i => degree i = 120)).trans hcard
  have hfull : (∑ i ∈ full, degree i) = full.card * 120 :=
    sum_const_nat fun i hi => (mem_filter.mp hi).2
  have hsmaller : (∑ i ∈ smaller, degree i) ≤ smaller.card * 118 := by
    rw [← Nat.nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro i hi
    obtain ⟨hi, hne⟩ := mem_filter.mp hi
    have hle : degree i ≤ 120 := hOther i (hmem hi)
    have heven : degree i % 2 = 0 := card_neighbours_even hsym h273 (hmem hi)
    change degree i ≠ 120 at hne
    omega
  change degree A ≤ 69 at hA
  have htwo : 1 < full.card := by omega
  obtain ⟨i, j, hi, hj, hij⟩ := one_lt_card_iff.mp htwo
  exact ⟨i, j, hmem (mem_filter.mp hi).1, hmem (mem_filter.mp hj).1, hij,
    (mem_filter.mp hi).2, (mem_filter.mp hj).2⟩

end ClassicalSchur.TwoException
