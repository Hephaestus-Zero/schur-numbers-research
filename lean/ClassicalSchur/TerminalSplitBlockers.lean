/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedCore
import ClassicalSchur.MixedPair546
import ClassicalSchur.TriadRestriction

/-! The single-site blocker argument from
`docs/audits/s6-early-witness-2026-12-17/collapse5.md`. -/
namespace ClassicalSchur
open LockedCore

/-- Failure after a single-site edit gives an ordinary triple containing the
edited site, with all other sites already of the proposed colour. -/
theorem blocks_of_failed_update {N k z : ℕ} {c : ℕ → Fin k} {d : Fin k}
    (hc : SchurColoring N c) (hbad : ¬ SchurColoring N (Function.update c z d)) :
    Blocks N (Finset.Icc 1 N) c z d := by
  classical
  obtain ⟨x, y, hx, hy, hxy, he, hs⟩ :
      ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧
        Function.update c z d x = Function.update c z d y ∧
        Function.update c z d (x + y) = Function.update c z d x := by
    by_contra h
    exact hbad fun x y hx hy hb he hs => h ⟨x, y, hx, hy, hb, he, hs⟩
  let S : Finset ℕ := {x, y, x + y}
  have hz : z ∈ S := by
    by_contra hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [Function.update_of_ne (Ne.symm hn.1), Function.update_of_ne (Ne.symm hn.2.1)] at he
    rw [Function.update_of_ne (Ne.symm hn.2.2), Function.update_of_ne (Ne.symm hn.1)] at hs
    exact hc x y hx hy hxy he hs
  have hcolor (i : ℕ) (hi : i ∈ S) :
      Function.update c z d i = Function.update c z d x := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    obtain rfl | rfl | rfl := hi
    · rfl
    · exact he.symm
    · exact hs
  refine ⟨x, y, hx, hy, hxy, hz, fun i hi hne => ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact Finset.mem_Icc.mpr (by omega)
  · have h := (hcolor i hi).trans (hcolor z hz).symm
    simpa [Function.update_of_ne hne] using h

/-- A blocker for adopting the reflected partner's nonterminal colour
uses the edited site twice or another split occurrence. -/
theorem collapseBlocker {N k z : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring N c) (hz : 0 < z) (hzN : z < N)
    (hn : c (N - z) ≠ c N) (hbad : ¬ SchurColoring N (Function.update c z (c (N - z)))) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ N ∧
      z ∈ ({x, y, x + y} : Finset ℕ) ∧
      (∀ j ∈ ({x, y, x + y} : Finset ℕ), j ≠ z → c j = c (N - z)) ∧
      ((x = z ∧ y = z) ∨
        ∃ j ∈ ({x, y, x + y} : Finset ℕ), j ≠ z ∧ ¬ TriadMatched N c j) := by
  obtain ⟨x, y, hx, hy, hxy, hmem, hpins⟩ := blocks_of_failed_update hc hbad
  have hcol (j : ℕ) (hj : j ∈ ({x, y, x + y} : Finset ℕ)) (hne : j ≠ z) :=
    (hpins j hj hne).2
  refine ⟨x, y, hx, hy, hxy, hmem, hcol, ?_⟩
  have hlt : x + y < N := by
    apply lt_of_le_of_ne hxy
    intro he
    exact hn (he ▸ (hcol (x + y) (by simp) (by omega)).symm)
  by_contra! h
  have hxz : x = z ∨ y = z ∨ x + y = z := by
    simpa [eq_comm] using hmem
  have hmatched (j : ℕ) (hj : j ∈ ({x, y, x + y} : Finset ℕ)) (hne : j ≠ z) :
      c (N - j) = c (N - z) :=
    (h.2 j hj hne).symm.trans (hcol j hj hne)
  rcases hxz with h₁ | h₂ | h₃
  · have hne : y ≠ z := h.1 h₁
    have e : y + (N - (x + y)) = N - z := by omega
    exact hc y (N - (x + y)) hy (by omega) (by omega)
      ((hcol y (by simp) hne).trans (hmatched (x + y) (by simp) (by omega)).symm)
      (e ▸ (hcol y (by simp) hne).symm)
  · have hne : x ≠ z := fun he => h.1 he h₂
    have e : x + (N - (x + y)) = N - z := by omega
    exact hc x (N - (x + y)) hx (by omega) (by omega)
      ((hcol x (by simp) hne).trans (hmatched (x + y) (by simp) (by omega)).symm)
      (e ▸ (hcol x (by simp) hne).symm)
  · have e : (N - z) + x = N - y := by omega
    exact hc (N - z) x (by omega) hx (by omega) (hcol x (by simp) (by omega)).symm
      (e ▸ hmatched y (by simp) (by omega))

end ClassicalSchur

namespace ClassicalSchur.Reflection546

/-- Positions of the terminal colour in a word through 546. -/
def terminalSites (c : ℕ → Fin 6) : Finset ℕ :=
  (Finset.Icc 1 546).filter fun i => c i = c 546

/-- Among proper words on the same mixed support, some word maximizes the
number of occurrences of the terminal colour. -/
theorem exists_maximal_terminal {c : ℕ → Fin 6} (hc : SchurColoring 546 c) :
    ∃ w : ℕ → Fin 6, SchurColoring 546 w ∧
      MixedPair546.mixedLabels w = MixedPair546.mixedLabels c ∧
      ∀ f : ℕ → Fin 6, SchurColoring 546 f →
        MixedPair546.mixedLabels f = MixedPair546.mixedLabels w →
        (terminalSites f).card ≤ (terminalSites w).card := by
  classical
  let P := fun j => ∃ w : ℕ → Fin 6, SchurColoring 546 w ∧
    MixedPair546.mixedLabels w = MixedPair546.mixedLabels c ∧ (terminalSites w).card = j
  have bounded (w : ℕ → Fin 6) : (terminalSites w).card ≤ 546 := by
    simpa [terminalSites] using
      Finset.card_filter_le (s := Finset.Icc 1 546) (p := fun i => w i = w 546)
  obtain ⟨w, hw, he, hcard⟩ := Nat.findGreatest_spec (P := P) (bounded c) ⟨c, hc, rfl, rfl⟩
  refine ⟨w, hw, he, fun f hf hfD => ?_⟩
  rw [hcard]
  exact Nat.le_findGreatest (P := P) (bounded f) ⟨f, hf, hfD.trans he, rfl⟩

/-- A split with two nonterminal endpoints cannot be recoloured to enlarge
a maximal terminal class. This gives a blocker for either endpoint. -/
theorem terminalBlocker {c : ℕ → Fin 6} (hc : SchurColoring 546 c)
    (hmax : ∀ f : ℕ → Fin 6, SchurColoring 546 f →
      MixedPair546.mixedLabels f = MixedPair546.mixedLabels c →
      (terminalSites f).card ≤ (terminalSites c).card)
    {z : ℕ} (hz : 0 < z) (hzN : z < 546) (hsplit : c z ≠ c (546 - z))
    (hn : c z ≠ c 546) (hn' : c (546 - z) ≠ c 546) :
    LockedCore.Blocks 546 (Finset.Icc 1 546) c z (c 546) := by
  classical
  let f := Function.update c z (c 546)
  have unchanged (a : ℕ) (hne : a ≠ z) : f a = c a := Function.update_of_ne hne _ _
  have hend : f 546 = c 546 := unchanged 546 (by omega)
  have hfz : f z = c 546 := by simp [f]
  have hmixed : MixedPair546.mixedLabels f = MixedPair546.mixedLabels c := by
    unfold MixedPair546.mixedLabels
    apply List.filter_congr
    intro a ha
    have ⟨i, hi, hea⟩ := List.mem_range'.mp ha
    have haN : a ≤ 272 := by omega
    by_cases h₁ : a = z
    · rw [h₁, hfz, unchanged _ (by omega)]
      simp [Ne.symm hn', hsplit]
    by_cases h₂ : 546 - a = z
    · rw [h₂, hfz, unchanged a h₁, show a = 546 - z by omega]
      simp [hn', Ne.symm hsplit]
    · rw [unchanged a h₁, unchanged _ h₂]
  have hcard : terminalSites f = insert z (terminalSites c) := by
    ext i
    by_cases h : i = z
    · subst i
      simp [terminalSites, hfz, hend, show 1 ≤ z by omega, show z ≤ 546 by omega]
    · simp [terminalSites, h, hend, unchanged i h]
  have hz' : z ∉ terminalSites c := by simp [terminalSites, hn]
  apply blocks_of_failed_update hc
  intro hf
  have hb := hmax f hf hmixed
  rw [hcard, Finset.card_insert_of_notMem hz'] at hb
  omega

/-- Copying the reflected partner's colour deletes exactly the updated
pair's label from the mixed support. -/
theorem mixedLabels_update_partner (c : ℕ → Fin 6) {z : ℕ} (hz : 0 < z) (hzN : z < 546) :
    MixedPair546.mixedLabels (Function.update c z (c (546 - z))) =
      (MixedPair546.mixedLabels c).filter (fun a => decide (a ≠ min z (546 - z))) := by
  classical
  unfold MixedPair546.mixedLabels
  rw [List.filter_filter]
  apply List.filter_congr
  intro a ha
  have haN : a ≤ 272 := by
    obtain ⟨i, hi, hea⟩ := List.mem_range'.mp ha
    omega
  by_cases h₁ : a = z
  · rw [h₁, Nat.min_eq_left (show z ≤ 546 - z by omega)]
    simp [Function.update_of_ne (show 546 - z ≠ z by omega)]
  by_cases h₂ : 546 - a = z
  · have ea : 546 - z = a := by omega
    rw [Nat.min_eq_right (show 546 - z ≤ z by omega), ea, h₂]
    simp [Function.update_of_ne h₁]
  have hne : a ≠ min z (546 - z) := by
    rcases le_total z (546 - z) with h | h
    · simpa [Nat.min_eq_left h] using h₁
    · rw [Nat.min_eq_right h]
      omega
  simp [Function.update_of_ne h₁, Function.update_of_ne h₂, hne]

/-- If deleting the folded label gives an excluded support, copying the
nonterminal partner's colour forces a blocker at the edited site. -/
theorem collapseBlocker_of_excluded_support {c : ℕ → Fin 6} (hc : SchurColoring 546 c)
    {z : ℕ} (hz : 0 < z) (hzN : z < 546) (hn : c (546 - z) ≠ c 546)
    (hexcluded : ∀ f : ℕ → Fin 6, SchurColoring 546 f →
      MixedPair546.mixedLabels f ≠
        (MixedPair546.mixedLabels c).filter (fun a => decide (a ≠ min z (546 - z)))) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ 546 ∧
      z ∈ ({x, y, x + y} : Finset ℕ) ∧
      (∀ j ∈ ({x, y, x + y} : Finset ℕ), j ≠ z → c j = c (546 - z)) ∧
      ((x = z ∧ y = z) ∨
        ∃ j ∈ ({x, y, x + y} : Finset ℕ), j ≠ z ∧ ¬ TriadMatched 546 c j) := by
  apply collapseBlocker hc hz hzN hn
  intro hf
  exact hexcluded _ hf (mixedLabels_update_partner c hz hzN)

/-- If the old split sites alone do not block copying the nonterminal
partner's colour, a matched label must carry that colour at one of the
ordinary sum or difference candidates. -/
theorem matched_candidate_of_excluded_support {c : ℕ → Fin 6} (hc : SchurColoring 546 c)
    {z : ℕ} (hz : 0 < z) (hzN : z < 546) (hn : c (546 - z) ≠ c 546)
    (hexcluded : ∀ f : ℕ → Fin 6, SchurColoring 546 f →
      MixedPair546.mixedLabels f ≠
        (MixedPair546.mixedLabels c).filter (fun a => decide (a ≠ min z (546 - z))))
    (hclean : ¬ LockedCore.Blocks 546 ((Finset.Icc 1 545).filter fun j => c j ≠ c (546 - j))
      c z (c (546 - z))) :
    ∃ t, 0 < t ∧ t < 546 ∧ TriadMatched 546 c t ∧ c (min t (546 - t)) = c (546 - z) ∧
      (t = 2 * z ∨ ∃ s, 0 < s ∧ s < 546 ∧ s ≠ z ∧ ¬ TriadMatched 546 c s ∧
        c s = c (546 - z) ∧ (t = s + z ∨ t = s - z ∨ t = z - s)) := by
  obtain ⟨x, y, hx, hy, hxy, hzmem, hcol, hsplit⟩ :=
    collapseBlocker_of_excluded_support hc hz hzN hn hexcluded
  let T : Finset ℕ := {x, y, x + y}
  have hb : x + y < 546 := by
    apply lt_of_le_of_ne hxy
    intro h
    exact hn (h ▸ (hcol _ (by simp) (by omega)).symm)
  have inside (i : ℕ) (hi : i ∈ T) : 0 < i ∧ i < 546 := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  obtain ⟨t, htmem, htne, htmatch⟩ : ∃ t ∈ T, t ≠ z ∧ TriadMatched 546 c t := by
    by_contra! h
    apply hclean
    refine ⟨x, y, hx, hy, hxy, hzmem, fun i hi hine => ⟨?_, hcol i hi hine⟩⟩
    have hh := inside i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega), h i hi hine⟩
  have htcol : c (min t (546 - t)) = c (546 - z) := by
    rcases le_total t (546 - t) with h | h
    · rw [Nat.min_eq_left h]
      exact hcol t htmem htne
    · rw [Nat.min_eq_right h]
      exact htmatch.symm.trans (hcol t htmem htne)
  exact ⟨t, (inside t htmem).1, (inside t htmem).2, htmatch, htcol, by
    rcases hsplit with ⟨rfl, rfl⟩ | ⟨s, hsmem, hsne, hsmatch⟩
    · apply Or.inl
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at htmem
      omega
    · have hs := inside s hsmem
      have hst : s ≠ t := fun h => hsmatch (h ▸ htmatch)
      refine Or.inr ⟨s, hs.1, hs.2, hsne, hsmatch, hcol s hsmem hsne, ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at htmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem hsmem
      omega⟩

end ClassicalSchur.Reflection546
