/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenMarkedSelected
import ClassicalSchur.SevenActualCaps

/-! Translated-mark exclusions without fixing the central orientation. -/
namespace ClassicalSchur.SevenMarksAnyOrientation
open MixedPairCore SevenColumnMarks SevenMarkedSelected
open SevenMarkRamsey SevenDesignatedCap SevenActualCaps SevenColumnBridge

/-- If neither central endpoint has colour C, its selected edge is not C. -/
theorem central_ne_of_both {c : Nat → Fin 6} {C : Fin 6}
    (h182 : c 182 ≠ C) (h364 : c 364 ≠ C) : edge c 26 ≠ C := by
  unfold edge selected folded
  norm_num
  split <;> assumption

/-- When the low central endpoint is nonterminal, it is the selected edge. -/
theorem central_selected_low {c : Nat → Fin 6} (h182 : c 182 ≠ c 546) :
    edge c 26 = c 182 := by
  simp [edge, selected, folded, h182]

theorem support0_marks {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (hcentral : edge c 26 ≠ c 315)
    {i j k : Nat} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ∈ marks period0) (hj : j ∈ marks period0) (hk : k ∈ marks period0) (t : Nat) :
    ¬ translatedMono c (c 315) t i j k := by
  have hsupport : ∀ q, 0 < q → q ≤ 39 → Mixed 546 c (7*q) → q ∈ low0 ∨ q = 26 := by
    intro q hq hb hm
    have hh := hD (7*q) (Reflection546.mem_labels.mpr ⟨by omega, by omega⟩) hm
    simp [Reflection546.sevenSupport0] at hh
    simp [low0]
    omega
  have hb : ∀ q ∈ forced0, 0 < q ∧ q < 78 := by
    intro q hq
    simp [forced0] at hq
    omega
  have h545 : SchurColoring 545 c := by
    intro a b ha hb hab hcol hs
    exact hc a b (by omega) (by omega) (by omega) ⟨hcol,hcol.symm.trans hs.symm⟩
  exact no_unordered_translated_triangle h545 marks0_triangle_check hb
    (Reflection546.seven_support0_forced hc hfive hD h14 h196 h231)
    hcentral (matched_of_support hsupport) hij hjk hik hi hj hk t

theorem support1_marks {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (hcentral : edge c 26 ≠ c 441)
    {i j k : Nat} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ∈ marks period1) (hj : j ∈ marks period1) (hk : k ∈ marks period1) (t : Nat) :
    ¬ translatedMono c (c 441) t i j k := by
  have hsupport : ∀ q, 0 < q → q ≤ 39 → Mixed 546 c (7*q) → q ∈ low1 ∨ q = 26 := by
    intro q hq hb hm
    have hh := hD (7*q) (Reflection546.mem_labels.mpr ⟨by omega, by omega⟩) hm
    simp [Reflection546.sevenSupport1] at hh
    simp [low1]
    omega
  have hb : ∀ q ∈ forced1, 0 < q ∧ q < 78 := by
    intro q hq
    simp [forced1] at hq
    omega
  have h545 : SchurColoring 545 c := by
    intro a b ha hb hab hcol hs
    exact hc a b (by omega) (by omega) (by omega) ⟨hcol,hcol.symm.trans hs.symm⟩
  exact no_unordered_translated_triangle h545 marks1_triangle_check hb
    (Reflection546.seven_support1_forced hc hfive hD h56 h105 h238)
    hcentral (matched_of_support hsupport) hij hjk hik hi hj hk t

/-- First support: the actual reduced family has at most 99 sites,
without a hypothesis fixing the central orientation. -/
theorem support0_cap {c : Nat → Fin 6} {d : Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (hR : TriangleRamsey 4 62) (hdL : d ≠ c 546) :
    colourCount c d - fullCount c d ≤ 99 := by
  have hconstraints := Reflection546.seven_support0_colour_constraints hc hfive hD h14 h196 h231
  have hcentral : edge c 26 ≠ c 315 := central_ne_of_both hconstraints.1.symm hconstraints.2.1.symm
  apply reduced_family_le_99 hR (reduced c d) (cycleEdge c) (by rw [reduced_card])
    (fun x _ => covers0 x) hdL
  · intro x _ y _ hxy
    exact cycleEdge_ne_terminal hc hxy
  · intro x hx y hy hxy
    exact cycleEdge_ne_matched_colour hc (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  · intro x hx y hy z hz hxy hyz hxz h1 h2
    rcases SevenTriangleVertices.support0_vertices hc hfive hD h14 h196 h231 hxy hyz hxz h1 h2 with h | h
    · exact h
    · exact (no_three_in_column c d hx hy hz hxy hyz hxz h.1 h.2).elim
  · intro x _ y _ hxy hres
    exact cycle_metric hxy hres
  · intro i j k hij hjk hik hi hj hk t
    exact support0_marks hc hfive hD h14 h196 h231 hcentral hij hjk hik hi hj hk t

/-- The same orientation-free 99-site bound for the second support. -/
theorem support1_cap {c : Nat → Fin 6} {d : Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (hR : TriangleRamsey 4 62) (hdL : d ≠ c 546) :
    colourCount c d - fullCount c d ≤ 99 := by
  have hconstraints := Reflection546.seven_support1_colour_constraints hc hfive hD h56 h105 h238
  have hcentral : edge c 26 ≠ c 441 := central_ne_of_both hconstraints.1.symm hconstraints.2.1.symm
  apply reduced_family_le_99 hR (reduced c d) (cycleEdge c) (by rw [reduced_card])
    (fun x _ => covers1 x) hdL
  · intro x _ y _ hxy
    exact cycleEdge_ne_terminal hc hxy
  · intro x hx y hy hxy
    exact cycleEdge_ne_matched_colour hc (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  · intro x hx y hy z hz hxy hyz hxz h1 h2
    rcases SevenTriangleVertices.support1_vertices hc hfive hD h56 h105 h238 hxy hyz hxz h1 h2 with h | h
    · exact h
    · exact (no_three_in_column c d hx hy hz hxy hyz hxz h.1 h.2).elim
  · intro x _ y _ hxy hres
    exact cycle_metric hxy hres
  · intro i j k hij hjk hik hi hj hk t
    exact support1_marks hc hfive hD h56 h105 h238 hcentral hij hjk hik hi hj hk t

end ClassicalSchur.SevenMarksAnyOrientation
