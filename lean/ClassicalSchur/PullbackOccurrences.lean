/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546OrientAny
import ClassicalSchur.TriadRestriction
import Mathlib.Data.Fin.SuccPred

/-! The occurrence choices in
`docs/audits/s6-early-witness-2026-12-17/repeat5.md`. -/
namespace ClassicalSchur

/-- From any selection of a nonterminal colour per pullback index, obtain
a monochromatic sum with at least two split occurrences. The same index
may occur twice in the sum. Distinct indices with the same folded label
may choose independently. -/
theorem pullback_two_split_occurrences {N m k u : ℕ} {c d : ℕ → Fin (k + 1)}
    (hN : 0 < N) (hm : 0 < m) (hc : SchurColoring N c)
    (hbound : ∀ f : ℕ → Fin k, ¬ SchurColoring m f)
    (hpos : ∀ i, 0 < i → i ≤ m → 0 < u * i % N)
    (hd : ∀ i, 0 < i → i ≤ m →
      d i ≠ c N ∧ d i ∈ triadPalette N c (MixedPairCore.pull N u i)) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ m ∧ d x = d y ∧ d y = d (x + y) ∧
      let split := fun i => ¬ TriadMatched N c (MixedPairCore.pull N u i)
      (split x ∧ split y) ∨ (split x ∧ split (x + y)) ∨ (split y ∧ split (x + y)) := by
  classical
  let r := fun i => u * i % N
  have hrd (i : ℕ) : r i < N := Nat.mod_lt _ hN
  have hpal {i : ℕ} (hi : 0 < i) (hib : i ≤ m) : d i ∈ triadPalette N c (r i) := by
    have hp := (hd i hi hib).2
    change d i ∈ triadPalette N c (min (r i) (N - r i)) at hp
    rcases le_total (r i) (N - r i) with h | h
    · simpa [min_eq_left h] using hp
    · simpa [min_eq_right h, triadPalette, show N - (N - r i) = r i by have := hrd i; omega,
        Finset.pair_comm] using hp
  have index (i : ℕ) :
      ∃ q : Fin k, 0 < i → i ≤ m → (c N).succAbove q = d i := by
    by_cases h : 0 < i ∧ i ≤ m
    · obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (hd i h.1 h.2).1
      exact ⟨q, fun _ _ => hq⟩
    · obtain ⟨q, _⟩ := Fin.exists_succAbove_eq (hd 1 (by decide) hm).1
      exact ⟨q, fun hi hib => (h ⟨hi, hib⟩).elim⟩
  choose f hf using index
  obtain ⟨x, y, hx, hy, hxy, hfx, hfy⟩ :
      ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ m ∧ f x = f y ∧ f y = f (x + y) := by
    by_contra h
    apply hbound f
    intro x y hx hy hxy hfx hfy
    exact h ⟨x, y, hx, hy, hxy, hfx, (hfy.trans hfx).symm⟩
  have hz : 0 < x + y := by omega
  have exy : d x = d y := by
    rw [← hf x hx (by omega), ← hf y hy (by omega), hfx]
  have eyz : d y = d (x + y) := by
    rw [← hf y hy (by omega), ← hf (x + y) hz hxy, hfy]
  refine ⟨x, y, hx, hy, hxy, exy, eyz, ?_⟩
  have rx := hrd x
  have ry := hrd y
  have rz := hrd (x + y)
  have rpx : 0 < r x := hpos x hx (by omega)
  have rpy : 0 < r y := hpos y hy (by omega)
  have rpz : 0 < r (x + y) := hpos (x + y) hz hxy
  have hs : r x + r y + (N - r (x + y)) = N ∨
      r x + r y + (N - r (x + y)) = 2 * N := by
    have hmod : (r x + r y) % N = r (x + y) := MixedPairCore.pull_triple_residue
    by_cases h : r x + r y < N
    · rw [Nat.mod_eq_of_lt h] at hmod
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : N ≤ r x + r y),
        Nat.mod_eq_of_lt (by omega : r x + r y - N < N)] at hmod
      omega
  have pz : d x ∈ triadPalette N c (N - r (x + y)) := by
    rw [exy, eyz]
    simpa [triadPalette, show N - (N - r (x + y)) = r (x + y) by omega,
      Finset.pair_comm] using hpal hz hxy
  have htri := modular_triangle_two_splits
    (fun a b ha hb hab hcolor => hc a b ha hb (by omega) hcolor)
    rpx rpy (by omega : 0 < N - r (x + y)) rx ry (by omega : N - r (x + y) < N)
    hs (hpal hx (by omega)) (by rw [exy]; exact hpal hy (by omega)) pz
  have same (i : ℕ) :
      TriadMatched N c (MixedPairCore.pull N u i) ↔ TriadMatched N c (r i) := by
    change c (min (r i) (N - r i)) = c (N - min (r i) (N - r i)) ↔ c (r i) = c (N - r i)
    rcases le_total (r i) (N - r i) with h | h
    · rw [min_eq_left h]
    · have hr := hrd i
      rw [min_eq_right h, show N - (N - r i) = r i by omega, eq_comm]
  have hreflect : TriadMatched N c (N - r (x + y)) ↔ TriadMatched N c (r (x + y)) := by
    simp only [TriadMatched, show N - (N - r (x + y)) = r (x + y) by omega, eq_comm]
  simpa only [same, hreflect] using htri

end ClassicalSchur

namespace ClassicalSchur.Reflection546
open MixedPairCore

/-- The length-161 occurrence clause for a six-colouring through 546. -/
theorem pullback_two_split_occurrences546 {c d : ℕ → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) {u : ℕ} (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u * i % 546)
    (hd : ∀ i, 0 < i → i ≤ 161 → Available 546 c (p u i) (d i)) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ 161 ∧ d x = d y ∧ d y = d (x + y) ∧
      let split := fun i => Mixed 546 c (p u i)
      (split x ∧ split y) ∨ (split x ∧ split (x + y)) ∨ (split y ∧ split (x + y)) := by
  refine pullback_two_split_occurrences (by decide) (by decide) ?_ ?_ hpos ?_
  · intro x y hx hy hxy he hz
    exact hc x y hx hy hxy ⟨he, he.symm.trans hz.symm⟩
  · intro f hf
    apply hfive f
    intro x y hx hy hxy h
    exact hf x y hx hy hxy h.1 (h.1.trans h.2).symm
  · intro i hi hib
    obtain ⟨hn, he⟩ := hd i hi hib
    exact ⟨hn, by simpa [triadPalette, eq_comm] using he⟩

/-- Keep the selected endpoint of each supported index and both endpoints of
an index outside the support. The choice depends on the index itself. -/
def occurrenceSites (D : List ℕ) (u : ℕ) (upper : ℕ → Bool) (i : ℕ) : List ℕ :=
  let a := p u i
  if a ∈ D then [if upper i then 546 - a else a] else [a, 546 - a]

private def checkOccurrenceTriple (D : List ℕ) (u : ℕ) (upper : ℕ → Bool)
    (x y z : ℕ) : Bool :=
  if 0 < x ∧ 0 < y ∧ x + y = z ∧ z ≤ 161 then
    containsSum (occurrenceSites D u upper x ++ occurrenceSites D u upper y ++
      occurrenceSites D u upper z)
  else true

/-- Inspect the sum and difference triples generated by pairs of supported
indices, allowing the pair to use the same index twice. -/
def occurrenceOrientationOK (D : List ℕ) (u : ℕ) (upper : ℕ → Bool) : Bool :=
  let I := sourceIndices D u
  I.all fun i => I.all fun j =>
    checkOccurrenceTriple D u upper i j (i + j) &&
      checkOccurrenceTriple D u upper (j - i) i j

/-- If each triple containing two supported occurrences has an ordinary sum
among its retained endpoints, that occurrence orientation is impossible. -/
theorem forbid_occurrence_orientation546 {c : ℕ → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) {D : List ℕ} {u : ℕ} {upper : ℕ → Bool}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u * i % 546)
    (hchoice : ∀ i, 0 < i → i ≤ 161 → p u i ∈ D →
      c (if upper i then 546 - p u i else p u i) ≠ c 546)
    (hcert : occurrenceOrientationOK D u upper = true) : False := by
  let endpoint := fun i => if p u i ∈ D ∧ upper i = true then 546 - p u i else p u i
  let d := fun i => c (endpoint i)
  have info (i : ℕ) (hi : 0 < i) (hib : i ≤ 161) :
      Available 546 c (p u i) (d i) ∧
        ∀ s ∈ occurrenceSites D u upper i, 0 < s ∧ s < 546 ∧ c s = d i := by
    have hb : 0 < p u i ∧ p u i < 546 :=
      rep_bounds (hpos i hi hib) (Nat.mod_lt _ (by decide : 0 < 546))
    have hlabel : p u i ∈ labels := mem_labels.mpr ⟨hb.1, p_le u i⟩
    by_cases hmem : p u i ∈ D
    · have he : d i ≠ c 546 := by simpa [d, endpoint, hmem] using hchoice i hi hib hmem
      cases hor : upper i with
      | false =>
        have hsite : c (p u i) = d i := by simp [d, endpoint, hor]
        refine ⟨⟨he, Or.inl hsite⟩, ?_⟩
        intro s hs
        have hs' : s = p u i := by simpa [occurrenceSites, hmem, hor] using hs
        subst s
        exact ⟨hb.1, hb.2, hsite⟩
      | true =>
        have hsite : c (546 - p u i) = d i := by simp [d, endpoint, hmem, hor]
        have hr : 0 < 546 - p u i ∧ 546 - p u i < 546 := by omega
        refine ⟨⟨he, Or.inr hsite⟩, ?_⟩
        intro s hs
        have hs' : s = 546 - p u i := by simpa [occurrenceSites, hmem, hor] using hs
        subst s
        exact ⟨hr.1, hr.2, hsite⟩
    · have heq : c (p u i) = c (546 - p u i) :=
        Classical.byContradiction fun he => hmem (hD _ hlabel he)
      have he : c (p u i) ≠ c 546 := by
        intro he
        have hsum : p u i + (546 - p u i) = 546 := by omega
        exact hc (p u i) (546 - p u i) hb.1 (by omega) (by omega)
          ⟨heq, by rw [hsum, ← heq, he]⟩
      have hr : 0 < 546 - p u i ∧ 546 - p u i < 546 := by omega
      have hsite : c (p u i) = d i := by simp [d, endpoint, hmem]
      refine ⟨⟨he ∘ (hsite.trans ·), Or.inl hsite⟩, ?_⟩
      intro s hs
      obtain rfl | rfl : s = p u i ∨ s = 546 - p u i := by
        simpa [occurrenceSites, hmem] using hs
      · exact ⟨hb.1, hb.2, hsite⟩
      · exact ⟨hr.1, hr.2, heq.symm.trans hsite⟩
  obtain ⟨x, y, hx, hy, hxy, exy, eyz, hsplit⟩ :=
    pullback_two_split_occurrences546 hc hfive hpos fun i hi hb => (info i hi hb).1
  let I := sourceIndices D u
  have inI (i : ℕ) (hi : 0 < i) (hib : i ≤ 161) (hm : Mixed 546 c (p u i)) : i ∈ I := by
    have hb := rep_bounds (hpos i hi hib) (Nat.mod_lt _ (by decide : 0 < 546))
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩,
      decide_eq_true (hD _ (mem_labels.mpr ⟨hb.1, p_le u i⟩) hm)⟩
  have use (a b z : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : a + b = z) (hz : z ≤ 161)
      (eab : d a = d b) (ebz : d b = d z) (ht : checkOccurrenceTriple D u upper a b z = true) :
      False := by
    have h : containsSum (occurrenceSites D u upper a ++ occurrenceSites D u upper b ++
        occurrenceSites D u upper z) = true := by simpa [checkOccurrenceTriple, ha, hb, hs, hz] using ht
    simp only [containsSum, List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨r, hr, s, hs', hrs⟩ := h
    have region (q : ℕ) (hq : q ∈ occurrenceSites D u upper a ++ occurrenceSites D u upper b ++
        occurrenceSites D u upper z) : 0 < q ∧ q < 546 ∧ c q = d a := by
      simp only [List.mem_append] at hq
      have read (j : ℕ) (hj : 0 < j) (hjb : j ≤ 161) (he : d j = d a)
          (hw : q ∈ occurrenceSites D u upper j) : 0 < q ∧ q < 546 ∧ c q = d a := by
        obtain ⟨hp, hq', hc'⟩ := (info j hj hjb).2 q hw
        exact ⟨hp, hq', hc'.trans he⟩
      rcases hq with (h | h) | h
      · exact read a ha (by omega) rfl h
      · exact read b hb (by omega) eab.symm h
      · exact read z (by omega) hz (ebz.symm.trans eab.symm) h
    have rr := region r hr
    have ss := region s hs'
    have rs := region (r + s) hrs
    exact hc r s rr.1 ss.1 (by omega)
      ⟨rr.2.2.trans ss.2.2.symm, ss.2.2.trans rs.2.2.symm⟩
  have checks (i j : ℕ) (hi : i ∈ I) (hj : j ∈ I) :
      checkOccurrenceTriple D u upper i j (i + j) = true ∧
        checkOccurrenceTriple D u upper (j - i) i j = true := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp hcert i hi) j hj
  rcases hsplit with h | h | h
  · exact use x y (x + y) hx hy rfl hxy exy eyz
      (checks x y (inI x hx (by omega) h.1) (inI y hy (by omega) h.2)).1
  · have ht := (checks x (x + y) (inI x hx (by omega) h.1)
        (inI (x + y) (by omega) hxy h.2)).2
    rw [show x + y - x = y by omega] at ht
    exact use y x (x + y) hy hx (Nat.add_comm y x) hxy exy.symm (exy.trans eyz) ht
  · have ht := (checks y (x + y) (inI y hy (by omega) h.1)
        (inI (x + y) (by omega) hxy h.2)).2
    rw [show x + y - y = x by omega] at ht
    exact use x y (x + y) hx hy rfl hxy exy eyz ht

end ClassicalSchur.Reflection546
