/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ElevenProjection182

/-!
# Markers for the projected intersection formulas

A marker is a nonspecial colour on a lift of either sign. A majority
determines the marker. On a deficient label give priority to the two
colours defining the intersection, so a marker outside the pair detects
availability. The marker at 91 exists but is outside the deficiency count.
-/

namespace ClassicalSchur.Translated182

open Finset

variable {w : ℕ → Fin 6} {i j c : Fin 6} {r : Fin 182}

/-- A marker chooses an actual colour and respects both priority rules. -/
structure LiftMarker (w : ℕ → Fin 6) (i j : Fin 6) (r : Fin 182) (c : Fin 6) : Prop where
  occurs : ∃ d : ℕ, 0 < d ∧ d ≤ 546 ∧ (residue d = r ∨ residue d = -r) ∧ w d = c
  nonspecial : c ∉ ({w 182, w 364} : Finset (Fin 6))
  forced : ∀ k, r ∈ majority w k → c = k
  prefer : r ∉ good w → ¬ LiftPalette w r ({i, j}ᶜ) → c ∈ ({i, j} : Finset (Fin 6))

theorem LiftMarker.mem_palette (h : LiftMarker w i j r c) {K : Finset (Fin 6)}
    (hp : LiftPalette w r K) : c ∈ K := by
  obtain ⟨d, hd, hd', hr, rfl⟩ := h.occurs
  exact hp d hd hd' hr

theorem LiftMarker.neg (h : LiftMarker w i j r c) : LiftMarker w i j (-r) c := by
  refine ⟨?_, h.nonspecial, ?_, ?_⟩
  · obtain ⟨d, hd, hd', hr, hc⟩ := h.occurs
    exact ⟨d, hd, hd', by rw [neg_neg, or_comm]; exact hr, hc⟩
  · intro k hk
    exact h.forced k (by simpa using majority_neg hk)
  · intro hg hp
    exact h.prefer (fun ht => hg (good_neg w r ht)) (fun ht => hp ht.neg)

private theorem outside_lift_palette {K : Finset (Fin 6)} (h : ¬ LiftPalette w r K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 546 ∧ (residue d = r ∨ residue d = -r) ∧ w d ∉ K := by
  by_contra hex
  apply h
  intro d hd hd' hr
  by_contra hn
  exact hex ⟨d, hd, hd', hr, hn⟩

private theorem marker_exists (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364)
    (hi : i ∉ ({w 182, w 364} : Finset (Fin 6)))
    (hj : j ∉ ({w 182, w 364} : Finset (Fin 6))) (hr : r ≠ 0) :
    ∃ c, LiftMarker w i j r c := by
  by_cases hg : r ∈ good w
  · obtain ⟨c, hc⟩ := mem_good.mp hg
    obtain ⟨d, hd⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (mem_majority.mp hc))
    obtain ⟨hd0, _, hdr, hdc⟩ := mem_lifts.mp hd
    refine ⟨c, ⟨d.val, hd0, by omega, Or.inl hdr, hdc⟩, ?_, ?_, ?_⟩
    · have h₁ : w 182 ≠ c := two_good hw hc hc (by decide) (by decide) (add_zero r)
      have h₂ : w 364 ≠ c := two_good hw hc hc (by decide) (by decide) (add_zero r)
      simp [Ne.symm h₁, Ne.symm h₂]
    · intro k hk
      by_contra hne
      exact disjoint_left.mp (majority_disjoint hne) hc hk
    · exact fun hn => (hn hg).elim
  have absent : ∀ k, r ∈ majority w k → False := fun k hk => hg (mem_good.mpr ⟨k, hk⟩)
  by_cases hp : LiftPalette w r ({i, j}ᶜ)
  · obtain ⟨d, hd, hd', hs, hc⟩ := outside_lift_palette (not_two_colour_liftPalette hw hL hr)
    exact ⟨w d, ⟨d, hd, hd', hs, rfl⟩, hc, fun k hk => (absent k hk).elim,
      fun _ hn => (hn hp).elim⟩
  obtain ⟨d, hd, hd', hs, hc⟩ := outside_lift_palette hp
  have hpair : w d ∈ ({i, j} : Finset (Fin 6)) :=
    not_not.mp (fun hn => hc (mem_compl.mpr hn))
  refine ⟨w d, ⟨d, hd, hd', hs, rfl⟩, ?_, fun k hk => (absent k hk).elim, fun _ _ => hpair⟩
  rw [mem_insert, mem_singleton] at hpair
  rcases hpair with h | h
  · exact fun hn => hi (h ▸ hn)
  · exact fun hn => hj (h ▸ hn)

/-- Among deficient representatives, the markers outside the pair are exactly
the available labels. The antipode never satisfies the first conjunct. -/
theorem LiftMarker.available (h : LiftMarker w i j r c) :
    PairAvailable w i j r ↔ r ∈ deficientPairs (good w) ∧ c ≠ i ∧ c ≠ j := by
  constructor
  · rintro ⟨hd, hp⟩
    have hm := h.mem_palette hp
    exact ⟨hd, by simpa using hm⟩
  · rintro ⟨hd, hi, hj⟩
    refine ⟨hd, ?_⟩
    by_contra hn
    have hpair := h.prefer (mem_filter.mp hd).2.2.2.1 hn
    simp [hi, hj] at hpair

/-- Choose one marker for both signs of every nonzero residue. This gives
the availability test on all the representatives in 1,…,90 at once. -/
theorem exists_signed_markers (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364)
    (hi : i ∉ ({w 182, w 364} : Finset (Fin 6)))
    (hj : j ∉ ({w 182, w 364} : Finset (Fin 6))) :
    ∃ m : Fin 182 → Fin 6, (∀ r, m (-r) = m r) ∧
      (∀ r, r ≠ 0 → LiftMarker w i j r (m r)) ∧
      ∀ r, PairAvailable w i j r ↔ r ∈ deficientPairs (good w) ∧ m r ≠ i ∧ m r ≠ j := by
  have pick (r : Fin 182) : ∃ c, r ≠ 0 → LiftMarker w i j r c := by
    by_cases hr : r = 0
    · exact ⟨i, fun hn => (hn hr).elim⟩
    obtain ⟨c, hc⟩ := marker_exists hw hL hi hj hr
    exact ⟨c, fun _ => hc⟩
  choose f hf using pick
  let m (r : Fin 182) := f (min r (-r))
  have hm (r : Fin 182) (hr : r ≠ 0) : LiftMarker w i j r (m r) := by
    dsimp [m]
    rcases le_total r (-r) with h | h
    · rw [min_eq_left h]
      exact hf r hr
    · rw [min_eq_right h]
      simpa using (hf (-r) (neg_ne_zero.mpr hr)).neg
  refine ⟨m, fun r => by simp only [m, neg_neg, min_comm (-r) r], hm, ?_⟩
  intro r
  by_cases hr : r = 0
  · subst r
    simp [PairAvailable, deficientPairs]
  exact (hm r hr).available

end ClassicalSchur.Translated182
