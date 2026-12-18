/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.MixedPairCore
import ClassicalSchur.SevenPullback
import Mathlib

/-! Modular difference triples and their selected endpoint colours. -/
namespace ClassicalSchur.SevenTriangleClassification
open MixedPairCore

def colour (c : Nat → Fin 6) (r : Nat) : Fin 6 :=
  c (selected (n := 546) c (rep 546 r))

theorem colour_available {c : Nat → Fin 6} (hc : Proper 546 c)
    {r : Nat} (hr : 0 < r) (hrn : r < 546) : Available 546 c r (colour c r) := by
  have hb := rep_bounds hr hrn
  exact available_unfold hrn (selected_available hc hb.1 hb.2)

/-- A monochromatic modular sum has at least two mixed occurrences.
The occurrences are counted separately, including when two residues coincide. -/
theorem two_mixed {c : Nat → Fin 6} (hc : Proper 546 c)
    {a b z : Nat} (ha : 0 < a ∧ a < 546) (hb : 0 < b ∧ b < 546)
    (hz : 0 < z ∧ z < 546) (hs : (a+b)%546=z)
    (hab : colour c a = colour c b) (hbz : colour c b = colour c z) :
    (Mixed 546 c a ∧ Mixed 546 c b) ∨
    (Mixed 546 c a ∧ Mixed 546 c z) ∨
    (Mixed 546 c b ∧ Mixed 546 c z) := by
  classical
  by_contra h
  have hclean :
      (c a = c (546-a) ∧ c b = c (546-b)) ∨
      (c a = c (546-a) ∧ c z = c (546-z)) ∨
      (c b = c (546-b) ∧ c z = c (546-z)) := by
    simp only [Mixed, not_or, not_and, not_not] at h
    tauto
  apply no_lifted hc ha hb hz hs (colour_available hc ha.1 ha.2)
    ?_ ?_ hclean
  · have hb' : Available 546 c b (colour c b) := colour_available hc hb.1 hb.2
    rw [← hab] at hb'
    exact hb'
  · have hz' : Available 546 c z (colour c z) := colour_available hc hz.1 hz.2
    rw [← hbz, ← hab] at hz'
    exact hz'

def Central (r : Nat) : Prop := r = 182 ∨ r = 364

/-- Divisibility of mixed representatives transfers to both orientations. -/
theorem mixed_divisible_of_low_representatives {c : Nat → Fin 6}
    (hcover : ∀ q, 0 < q → q ≤ 273 → Mixed 546 c q → 7 ∣ q)
    {r : Nat} (hr : 0 < r) (hrn : r < 546) (hm : Mixed 546 c r) : 7 ∣ r := by
  by_cases h : r ≤ 273
  · exact hcover r hr h hm
  · have hneg : Mixed 546 c (546-r) := by
      unfold Mixed at *
      have heq : 546 - (546-r) = r := by omega
      rw [heq]
      exact Ne.symm hm
    have hd := hcover (546-r) (by omega) (by omega) hneg
    omega

/-- The noncentral mixed folded representative selects its high endpoint
when the low endpoint has the terminal colour. -/
theorem mixed_colour_of_low_representatives {c : Nat → Fin 6} {C : Fin 6}
    (hcover : ∀ q, 0 < q → q ≤ 273 → Mixed 546 c q → q ≠ 182 →
      c q = c 546 ∧ c (546-q) = C)
    {r : Nat} (hr : 0 < r) (hrn : r < 546) (hm : Mixed 546 c r)
    (hcentral : ¬ Central r) : colour c r = C := by
  have hb := rep_bounds hr hrn
  have hq : rep 546 r ≤ 273 := by unfold rep; omega
  have hmix : Mixed 546 c (rep 546 r) := (mixed_rep hrn).2 hm
  have hn : rep 546 r ≠ 182 := by
    intro he
    apply hcentral
    unfold rep at he
    unfold Central
    omega
  obtain ⟨hl,hh⟩ := hcover (rep 546 r) hb.1 hq hmix hn
  simpa [colour, selected, hl] using hh

theorem support0_representatives {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    {q : Nat} (hq : 0 < q) (hq' : q ≤ 273) (hm : Mixed 546 c q) :
    7 ∣ q ∧ (q ≠ 182 → c q = c 546 ∧ c (546-q) = c 315) := by
  have hd := hD q (Reflection546.mem_labels.mpr ⟨hq,hq'⟩) hm
  have high := Reflection546.seven_support0_high hc hfive hD h14 h196 h231
  simp only [Reflection546.sevenSupport0, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h <;> subst q <;> norm_num at * <;> simp_all

theorem support1_representatives {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    {q : Nat} (hq : 0 < q) (hq' : q ≤ 273) (hm : Mixed 546 c q) :
    7 ∣ q ∧ (q ≠ 182 → c q = c 546 ∧ c (546-q) = c 441) := by
  have hd := hD q (Reflection546.mem_labels.mpr ⟨hq,hq'⟩) hm
  have high := Reflection546.seven_support1_high hc hfive hD h56 h105 h238
  simp only [Reflection546.sevenSupport1, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with h | h | h | h <;> subst q <;> norm_num at * <;> simp_all

/-- A modular sum with two central occurrences has three. -/
theorem central_triangle {a b z : Nat} (ha : 0 < a ∧ a < 546) (hb : 0 < b ∧ b < 546)
    (hz : 0 < z) (hs : (a+b)%546=z)
    (h : (Central a ∧ Central b) ∨ (Central a ∧ Central z) ∨
      (Central b ∧ Central z)) : Central a ∧ Central b ∧ Central z := by
  unfold Central at *
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    subst_vars <;> norm_num at * <;> omega

/-- If all mixed residues are divisible by seven and each noncentral mixed
residue has selected colour C, a monochromatic modular sum is either a
central column or has colour C and all three residues divisible by seven. -/
theorem classify {c : Nat → Fin 6} (hc : Proper 546 c) {C : Fin 6}
    {a b z : Nat} (ha : 0 < a ∧ a < 546) (hb : 0 < b ∧ b < 546)
    (hz : 0 < z ∧ z < 546) (hs : (a+b)%546=z)
    (hab : colour c a = colour c b) (hbz : colour c b = colour c z)
    (hdiv : ∀ r, 0 < r → r < 546 → Mixed 546 c r → 7 ∣ r)
    (hcolour : ∀ r, 0 < r → r < 546 → Mixed 546 c r →
      ¬ Central r → colour c r = C) :
    (colour c a = C ∧ 7 ∣ a ∧ 7 ∣ b ∧ 7 ∣ z) ∨
      (Central a ∧ Central b ∧ Central z) := by
  have hm := two_mixed hc ha hb hz hs hab hbz
  have hd : (7 ∣ a ∧ 7 ∣ b) ∨ (7 ∣ a ∧ 7 ∣ z) ∨ (7 ∣ b ∧ 7 ∣ z) := by
    rcases hm with h | h | h
    · exact Or.inl ⟨hdiv a ha.1 ha.2 h.1, hdiv b hb.1 hb.2 h.2⟩
    · exact Or.inr (Or.inl ⟨hdiv a ha.1 ha.2 h.1, hdiv z hz.1 hz.2 h.2⟩)
    · exact Or.inr (Or.inr ⟨hdiv b hb.1 hb.2 h.1, hdiv z hz.1 hz.2 h.2⟩)
  have hdivall : 7 ∣ a ∧ 7 ∣ b ∧ 7 ∣ z := by
    rcases hd with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> omega
  by_cases hC : colour c a = C
  · exact Or.inl ⟨hC,hdivall⟩
  · right
    apply central_triangle ha hb hz.1 hs
    have hx : ∀ r, 0 < r → r < 546 → Mixed 546 c r → colour c r ≠ C → Central r := by
      intro r hr hrn hm' hne
      by_contra hn
      exact hne (hcolour r hr hrn hm' hn)
    rcases hm with h | h | h
    · exact Or.inl ⟨hx a ha.1 ha.2 h.1 hC, hx b hb.1 hb.2 h.2 (by simpa [← hab] using hC)⟩
    · exact Or.inr (Or.inl ⟨hx a ha.1 ha.2 h.1 hC, hx z hz.1 hz.2 h.2 (by simpa [← hbz, ← hab] using hC)⟩)
    · exact Or.inr (Or.inr ⟨hx b hb.1 hb.2 h.1 (by simpa [← hab] using hC), hx z hz.1 hz.2 h.2 (by simpa [← hbz, ← hab] using hC)⟩)

/-- For three increasingly ordered vertices, a monochromatic selected-edge
triangle is either C-coloured in one residue class modulo seven, or the
three vertices form a complete central column. -/
theorem classify_ordered {c : Nat → Fin 6} (hc : Proper 546 c) {C : Fin 6}
    {x y z : Nat} (hxy : x < y) (hyz : y < z) (hz : z < 546)
    (hab : colour c (y-x) = colour c (z-y))
    (hbz : colour c (z-y) = colour c (z-x))
    (hdiv : ∀ r, 0 < r → r < 546 → Mixed 546 c r → 7 ∣ r)
    (hcolour : ∀ r, 0 < r → r < 546 → Mixed 546 c r →
      ¬ Central r → colour c r = C) :
    (colour c (y-x) = C ∧ x % 7 = y % 7 ∧ y % 7 = z % 7) ∨
      (y = x + 182 ∧ z = x + 364) := by
  have hsum : ((y-x)+(z-y))%546=z-x := by
    rw [show (y-x)+(z-y)=z-x by omega, Nat.mod_eq_of_lt (by omega)]
  have h := classify hc (by omega) (by omega) (by omega) hsum hab hbz hdiv hcolour
  rcases h with ⟨hC,h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · left
    exact ⟨hC, by omega, by omega⟩
  · right
    unfold Central at h1 h2 h3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

end ClassicalSchur.SevenTriangleClassification
