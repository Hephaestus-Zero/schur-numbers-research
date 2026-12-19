/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitGapCert545

/-!
# Exact counts of proper images for a fixed tracked completion

The twelve destinations have two possible lists. When too many units
are good to avoid the chosen patterns, take one of those images as the
new source. Its row rules out the missing counts. The positive examples
use at most two edits to a single twelve-image word in each list.
-/

namespace ClassicalSchur.Locked545
open ImageCheck

private theorem use_gap {G S : List (List Nat)} {k : Nat} {w : Nat → Fin 6}
    (hG : ∀ K ∈ G, K ∈ cores)
    (hall : ∀ u ∈ goodUnits w, ∃ K ∈ G, Fits K (unitImage u w))
    (hsmall : (G.filter fun K => !S.contains K).length + k ≤ 12)
    (hgaps : ∀ K ∈ S, Gap K k) :
    (goodUnits w).card + k ≤ 12 ∨ (goodUnits w).card = 12 := by
  by_cases hn : (goodUnits w).card + k ≤ 12
  · exact Or.inl hn
  obtain ⟨u, hu, K, hK, hfit⟩ := goodUnits_hit (S := S) hG hall (by omega)
  rw [goodUnits_card_image (mem_goodUnits.mp hu).2.1]
  exact hgaps K hK _ hfit

private theorem first_bound {w : Nat → Fin 6}
    (hall : ∀ u ∈ goodUnits w, ∃ K ∈ cores[3]! :: firstEleven, Fits K (unitImage u w)) :
    (goodUnits w).card ≤ 9 ∨ (goodUnits w).card = 12 := by
  have hG := (group_lists.2 firstEleven (by simp)).2.2
  have h := use_gap (k := 3) (S := [cores[0]!, cores[10]!, cores[11]!]) hG hall
    (by decide +kernel) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨gap1, gap11, gap12⟩)
  omega

private theorem second_bound {w : Nat → Fin 6}
    (hall : ∀ u ∈ goodUnits w, ∃ K ∈ cores[3]! :: secondEleven, Fits K (unitImage u w)) :
    (goodUnits w).card ≤ 10 ∨ (goodUnits w).card = 12 := by
  have hG := (group_lists.2 secondEleven (by simp)).2.2
  have h := use_gap (k := 2) (S := [cores[1]!, cores[7]!]) hG hall
    (by decide +kernel) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨gap2, gap8⟩)
  omega

/-- A word matching any pattern in `firstEleven` has at most nine
proper images unless it has all twelve. -/
theorem goodUnits_first {w : Nat → Fin 6} {K : List Nat}
    (hK : K ∈ firstEleven) (hw : Fits K w) :
    (goodUnits w).card ≤ 9 ∨ (goodUnits w).card = 12 := by
  have hk := (group_lists.2 firstEleven (by simp)).2.2 K (List.mem_cons_of_mem _ hK)
  have ht : InPatterns w := ⟨K, hk, hw⟩
  apply first_bound
  intro u hu
  obtain ⟨hlt, hc, hp⟩ := mem_goodUnits.mp hu
  obtain ⟨L, hl, hv⟩ := inPatterns_unitImage ht hc hp
  refine ⟨L, ?_, hv⟩
  rcases classify_cores L hl with he | h₁ | h₂
  · exact List.mem_cons.mpr (Or.inl he)
  · exact List.mem_cons_of_mem _ h₁
  · exact (no_first_to_second hK h₂ (mem_units.mpr ⟨hlt, hc⟩) hw hv).elim

/-- Exactly eleven proper images are impossible, even when the tracked
word need not itself be proper. -/
theorem goodUnits_le_ten_or_twelve {w : Nat → Fin 6} (hw : InPatterns w) :
    (goodUnits w).card ≤ 10 ∨ (goodUnits w).card = 12 := by
  obtain ⟨G, hg, hall⟩ := goodUnits_one_group hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · have := first_bound hall
    omega
  · exact second_bound hall

/-- It suffices that one unit image matches some pattern. -/
theorem goodUnits_le_ten_or_twelve_of_image {u : Nat} {w : Nat → Fin 6}
    (hu : u.Coprime 546) (hw : InPatterns (unitImage u w)) :
    (goodUnits w).card ≤ 10 ∨ (goodUnits w).card = 12 := by
  rw [goodUnits_card_image hu]
  exact goodUnits_le_ten_or_twelve hw

/-- In a fixed pattern from each list, every smaller permitted count
occurs within two edits of a single proper twelve-image completion.
All positive counts have proper witnesses. -/
theorem goodUnits_nearby : Nearby cores[0]! 9 ∧ Nearby cores[7]! 10 :=
  ⟨nearby1, nearby8⟩

private theorem attained {K : List Nat} {t n : Nat} (h : Nearby K t)
    (hn : n ≤ t ∨ n = 12) :
    ∃ w : Nat → Fin 6, Completes K w ∧ (0 < n → SchurColoring 545 w) ∧
      (goodUnits w).card = n := by
  obtain ⟨w, hw, hp, h12, ht⟩ := h
  rcases hn with hn | rfl
  · obtain ⟨v, hv, hproper, hvn, _⟩ := ht n hn
    exact ⟨v, hv, hproper, hvn⟩
  · exact ⟨w, hw, fun _ => hp, h12⟩

/-- Complete set of attainable counts on the first list, with the
shared fourth pattern omitted. -/
theorem goodUnits_first_spectrum (n : Nat) :
    (∃ K ∈ firstEleven, ∃ w : Nat → Fin 6, Fits K w ∧ (goodUnits w).card = n) ↔
      n ≤ 9 ∨ n = 12 := by
  constructor
  · rintro ⟨K, hk, w, hw, rfl⟩
    exact goodUnits_first hk hw
  · intro hn
    obtain ⟨w, hw, _, hcount⟩ := attained nearby1 hn
    exact ⟨cores[0]!, by decide +kernel, w, ⟨Equiv.refl _, hw⟩, hcount⟩

/-- Every permitted count in the whole catalogue is realized on pattern
eight alone. The zero example is necessarily improper. -/
theorem goodUnits_spectrum (n : Nat) :
    (∃ w : Nat → Fin 6, InPatterns w ∧ (goodUnits w).card = n) ↔
      n ≤ 10 ∨ n = 12 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact goodUnits_le_ten_or_twelve hw
  · intro hn
    obtain ⟨w, hw, _, hcount⟩ := attained nearby8 hn
    exact ⟨w, ⟨cores[7]!, by decide +kernel, Equiv.refl _, hw⟩, hcount⟩

/-- For a proper tracked word the count ranges from one to ten, or is twelve. -/
theorem goodUnits_proper_spectrum (n : Nat) :
    (∃ w : Nat → Fin 6, InPatterns w ∧ SchurColoring 545 w ∧ (goodUnits w).card = n) ↔
      (1 ≤ n ∧ n ≤ 10) ∨ n = 12 := by
  constructor
  · rintro ⟨w, hw, hp, rfl⟩
    have hone : 1 ∈ goodUnits w := by
      refine mem_goodUnits.mpr ⟨by decide, by decide, ?_⟩
      intro a b ha hb hab
      simp only [unitImage, one_mul, Nat.mod_eq_of_lt (show a < 546 by omega),
        Nat.mod_eq_of_lt (show b < 546 by omega), Nat.mod_eq_of_lt (show a + b < 546 by omega)]
      exact hp a b ha hb hab
    have := Finset.card_pos.mpr ⟨1, hone⟩
    have := goodUnits_le_ten_or_twelve hw
    omega
  · intro hn
    obtain ⟨w, hw, hp, hcount⟩ := attained (n := n) nearby8 (by omega)
    exact ⟨w, ⟨cores[7]!, by decide +kernel, Equiv.refl _, hw⟩, hp (by omega), hcount⟩

end ClassicalSchur.Locked545
