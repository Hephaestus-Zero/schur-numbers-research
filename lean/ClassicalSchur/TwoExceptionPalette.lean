/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ExceptionalPalette
import ClassicalSchur.TwoExceptionGeometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Palette recursion with directed exceptions

The degree recursion in `research/five-split-strengthening/two.md`, scaled
by four to handle the two equality improvements in the order-six case.
-/

namespace ClassicalSchur.TwoException

open Finset ExceptionalPalette

abbrev Colour := Fin 5

/-- At least one of the two edges meeting the origin is exceptional.
Applying this at all three vertices counts repeated labels correctly. -/
def Covered (c : Vertex → Colour) (E : Finset Vertex) : Prop :=
  ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → c x = c y → c (y-x) = c x → x ∈ E ∨ y ∈ E

/-- Every edge between distinct members of `V` uses the palette `S`. -/
def Clique (c : Vertex → Colour) (S : Finset Colour) (V : Finset Vertex) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, y ≠ x → c (y-x) ∈ S

def active (c : Vertex → Colour) (E : Finset Vertex) (S : Finset Colour) : Finset Vertex :=
  E.filter fun x => c x ∈ S

def Bound (c : Vertex → Colour) (E : Finset Vertex) (n b k : ℕ) : Prop :=
  ∀ S : Finset Colour, ∀ V : Finset Vertex, S.card = n → Clique c S V →
    4 * V.card ≤ 4 * b + k * (active c E S).card

variable {c : Vertex → Colour} {E V : Finset Vertex} {S : Finset Colour}
  {n b k : ℕ}

theorem Covered.matched (ht : Covered c E) {i : Colour} (h : Clique c {i} V) :
    Matched (active c E {i}) V := by
  intro x hx y hy z hz hxy hxz hyz
  have hp := h x hx y hy hxy.symm
  have hq := h x hx z hz hxz.symm
  have hr := h y hy z hz hyz.symm
  have h1 := mem_singleton.mp hp
  have h2 := mem_singleton.mp hq
  have h3 := mem_singleton.mp hr
  have hs : c (z - x - (y - x)) = c (y - x) := by rw [sub_sub_sub_cancel_right, h3, h1]
  rcases ht (y-x) (z-x) (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr hxz.symm)
      (fun e => hyz (sub_left_injective e)) (h1.trans h2.symm) hs with h' | h'
  · exact .inl (mem_filter.mpr ⟨h', hp⟩)
  · exact .inr (mem_filter.mpr ⟨h', hq⟩)

/-- Ordinary neighbours in colour `i` form a clique on the smaller palette. -/
theorem Covered.erase (ht : Covered c E) (h : Clique c S V) {x : Vertex} (hx : x ∈ V)
    (i : Colour) :
    Clique c (S.erase i)
      ((V.erase x).filter fun y => y-x ∉ active c E S ∧ c (y-x) = i) := by
  intro y hy z hz hzy
  obtain ⟨hy', hye, hyi⟩ := mem_filter.mp hy
  obtain ⟨hz', hze, hzi⟩ := mem_filter.mp hz
  obtain ⟨hyx, hyV⟩ := mem_erase.mp hy'
  obtain ⟨hzx, hzV⟩ := mem_erase.mp hz'
  refine mem_erase.mpr ⟨?_, h y hyV z hzV hzy⟩
  intro heq
  have hs : c (z - x - (y - x)) = c (y - x) := by rw [sub_sub_sub_cancel_right, heq, hyi]
  rcases ht (y-x) (z-x) (sub_ne_zero.mpr hyx) (sub_ne_zero.mpr hzx)
      (fun e => hzy (sub_left_injective e.symm)) (hyi.trans hzi.symm) hs with h' | h'
  · exact hye (mem_filter.mpr ⟨h', h x hx y hyV hyx⟩)
  · exact hze (mem_filter.mpr ⟨h', h x hx z hzV hzx⟩)

private theorem active_erase {i : Colour} (hi : i ∈ S) :
    (active c E (S.erase i)).card + (E.filter fun x => c x = i).card =
      (active c E S).card := by
  have h1 : (active c E S).filter (fun x => c x = i) = E.filter (fun x => c x = i) := by
    ext x
    simp only [active, mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hi⟩, h.2⟩⟩
  have h2 : (active c E S).filter (fun x => ¬c x = i) = active c E (S.erase i) := by
    ext x
    simp only [active, mem_filter, mem_erase, ne_eq]
    tauto
  rw [← h1, ← h2, add_comm, card_filter_add_card_filter_not]

/-- Each directed exceptional offset is counted in every smaller palette
except the one that omits its colour. -/
private theorem sum_bound (hS : S.card = n+1) (g : Colour → ℕ)
    (hg : ∀ i ∈ S, 4 * g i ≤ 4 * b + k * (active c E (S.erase i)).card) :
    4 * (1 + (active c E S).card + ∑ i ∈ S, g i) ≤
    4 * (1 + (n+1) * b) + (4 + n*k) * (active c E S).card := by
  have hs : 4 * (∑ i ∈ S, g i) + k * (active c E S).card ≤
      (n+1) * (4 * b + k * (active c E S).card) := by
    calc
      _ = ∑ i ∈ S, (4*g i + k * (E.filter fun x => c x = i).card) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_card_fiberwise_eq_card_filter]
        rfl
      _ ≤ ∑ _i ∈ S, (4 * b + k * (active c E S).card) := by
        apply sum_le_sum
        intro i hi
        have := Nat.add_le_add_right (hg i hi) (k * (E.filter fun x => c x = i).card)
        rwa [add_assoc, ← mul_add, active_erase hi] at this
      _ = _ := by rw [sum_const, smul_eq_mul, hS]
  linarith

/-- Degree recursion and the translation closure forced by equality. -/
theorem Bound.at_vertex (h : Bound c E n b k) (ht : Covered c E)
    (hS : S.card = n+1) (hV : Clique c S V) {x : Vertex} (hx : x ∈ V) :
    4 * V.card ≤ 4 * (1 + (n+1) * b) + (4 + n*k) * (active c E S).card ∧
    (4 * V.card = 4 * (1 + (n+1) * b) + (4 + n*k) * (active c E S).card →
      ∀ d ∈ active c E S, x + d ∈ V) := by
  let g (i : Colour) := ((V.erase x).filter fun y => y-x ∉ active c E S ∧ c (y-x) = i).card
  have hsum := sum_bound (c := c) (E := E) (b := b) (k := k) hS g (by
    intro i hi
    exact h _ _ (by rw [card_erase_of_mem hi, hS, Nat.add_sub_cancel]) (ht.erase hV hx i))
  have hv := card_le_of_neighbour_bounds V S (active c E S) c g x hx
    (hV x hx) (fun _ _ => le_rfl)
  exact ⟨(Nat.mul_le_mul_left _ hv).trans hsum, fun heq =>
    exceptional_translates_of_card_eq V S (active c E S) c g x hx
      (hV x hx) (fun _ _ => le_rfl) (by omega)⟩

theorem Bound.step (h : Bound c E n b k) (ht : Covered c E) :
    Bound c E (n+1) (1 + (n+1) * b) (4 + n*k) := by
  intro S V hS hV
  rcases V.eq_empty_or_nonempty with rfl | ⟨_, hx⟩
  · simp
  · exact (h.at_vertex ht hS hV hx).1

theorem Bound.five (h : Bound c E 1 2 2) (ht : Covered c E) :
    Bound c E 5 326 212 :=
  (((h.step ht).step ht).step ht).step ht

theorem Bound.impossible (h : Bound c E 1 2 2) (ht : Covered c E) (hE : E.card ≤ 4) :
    False := by
  have hb := h.five ht univ univ (by simp [Colour]) (fun _ _ _ _ _ => mem_univ _)
  have hsize : (univ : Finset Vertex).card = 546 := by rw [card_univ, ZMod.card]
  have hle : (active c E univ).card ≤ 4 := (card_filter_le _ _).trans hE
  omega

end ClassicalSchur.TwoException
