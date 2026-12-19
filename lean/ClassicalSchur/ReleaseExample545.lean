/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Release2345
import ClassicalSchur.UnitFeasibility545

/-! # A proper completion realizing the five-count hypotheses

This example uses a synthetic choice of colours on the free sites of pattern 4.
The arithmetic replay in `research/edit-bound-545/release_counts.py` also checks
the full list of one-site changes and the maximal sets of transfers.
-/

namespace ClassicalSchur.Locked545

open ImageCheck

/-- Three bits per site, with the low three bits unused. -/
private def countWord := readWord
  0x128352d06546288981ab102a2210a488d56a14e10ec44272b4627547496d3b22360a9ca48898421a2442a258b0221508c1518855110a444d88d52a32541c210868b116a30cc9585152834e404d8c27291256d426a913b0856468c950318522a1444a11930216508485c089518aa441a21584872540aad48a93136a406c68354a7234c435481a8530a2654aa98102985642ac54a94152205454285508a160284a192a8520a6041a80851aa152a2ad38857157614ec68192b063462753809a102e2214a9884a8a156116c4c2250

private def countPerm : Equiv.Perm (Fin 6) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private def countUpdates : List ℕ := [59, 78, 185, 204, 304, 360, 460, 479, 487]

set_option maxRecDepth 4096 in
private theorem countFive : FiveCounts countWord := by
  unfold FiveCounts
  decide +kernel

private def legalChange (i : ℕ) (d : Fin 6) : Bool :=
  decide (1 ≤ i ∧ i ≤ 545 ∧ countWord i ≠ d) && checkProper (Function.update countWord i d)

private theorem legalChange_sound {i : ℕ} {d : Fin 6} (h : legalChange i d = true) :
    i ∈ newSites countWord d := by
  classical
  simp only [legalChange, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, hi', ne⟩, hp⟩ := h
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hi'⟩, ne, checkProper_sound hp⟩

set_option maxRecDepth 4096 in
private theorem countChecks :
    checkFixed (countPerm ∘ countWord) 1 cores[3]! = true ∧ checkProper countWord = true ∧
    legalChange 395 5 = true ∧ countWord 395 = 4 ∧
    (countUpdates.all fun i => legalChange i 1 &&
      decide (countWord i ∈ ({2, 3, 4, 5} : Finset (Fin 6)))) = true := by
  decide +kernel

section Crossings

attribute [local irreducible] Release.changes

/-- The five counts, crossing at 395 and nine other crossings can hold together. -/
theorem exists_release_count_example :
    ∃ (w : ℕ → Fin 6) (π : Equiv.Perm (Fin 6)), Completes cores[3]! (π ∘ w) ∧
      SchurColoring 545 w ∧ FiveCounts w ∧ 395 ∈ newSites w 5 ∧ w 395 = 4 ∧
      9 ≤ (newSites w 1).card ∧ (395, 5) ∈ Release.crossing 545 w {0, 1, 3, 4} ∧
      9 ≤ ((Release.crossing 545 w {2, 3, 4, 5}).filter fun p => p.2 = 1).card := by
  obtain ⟨hfix, hp, h395, h4, hall⟩ := countChecks
  have updates (i : ℕ) (hi : i ∈ countUpdates.toFinset) :
      i ∈ newSites countWord 1 ∧ countWord i ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by
    have h := List.all_eq_true.mp hall i (List.mem_toFinset.mp hi)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨legalChange_sound h.1, h.2⟩
  have hn : 9 ≤ countUpdates.toFinset.card := by decide
  refine ⟨countWord, countPerm, checkFixed_sound hfix, checkProper_sound hp, countFive,
    legalChange_sound h395, h4, hn.trans (Finset.card_le_card fun i hi => (updates i hi).1),
    ?_, hn.trans ?_⟩
  · rw [Release.crossing, Finset.mem_filter]
    exact ⟨mem_newSites.mp (legalChange_sound h395), by simp [h4], by decide⟩
  · apply Finset.card_le_card_of_injOn (fun i => (i, (1 : Fin 6)))
    · intro i hi
      obtain ⟨hu, hm⟩ := updates i hi
      rw [Finset.mem_coe, Finset.mem_filter, Release.crossing, Finset.mem_filter]
      exact ⟨⟨mem_newSites.mp hu, hm, by simp⟩, rfl⟩
    · exact fun _ _ _ _ e => congrArg Prod.fst e

end Crossings

end ClassicalSchur.Locked545

namespace ClassicalSchur.Locked545.Release2345

open ImageCheck

private def tripleWord : ℕ → Fin 6 :=
  Function.update (Function.update countWord 98 3) 448 3

set_option maxRecDepth 4096 in
theorem exists_all_three :
    ∃ (w : ℕ → Fin 6) (π : Equiv.Perm (Fin 6)),
      SchurColoring 545 w ∧ Completes cores[3]! (π ∘ w) ∧ π 0 = 2 ∧ π 1 = 0 ∧
        Admissible w 0 ∧ Admissible w 3 ∧ Admissible w 5 := by
  refine ⟨tripleWord, countPerm, checkProper_sound ?_, checkFixed_sound ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try unfold Admissible
    decide +kernel

/-- A single proper completion reaches the upper bound of three maximal transfers. -/
theorem exists_three_maximal :
    ∃ (w : ℕ → Fin 6) (π : Equiv.Perm (Fin 6)),
      SchurColoring 545 w ∧ Completes cores[3]! (π ∘ w) ∧ π 0 = 2 ∧ π 1 = 0 ∧
        ∃ s : Finset (Finset ℕ), s.card = 3 ∧ ∀ D ∈ s, Release.MaximalTransfer 545 w mask D := by
  obtain ⟨w, π, hw, hp, h0, h1, ha, hb, hc⟩ := exists_all_three
  exact ⟨w, π, hw, hp, h0, h1, three_maximal hw hp h0 h1 ha hb hc⟩

/-- Each of the three residual problems yields a repair of the same synthetic
source. In the other direction any repair of any aligned completion yields
one of the three residual colourings. -/
theorem exists_repair_iff_three {j : Fin 6} (hj : j ∈ mask) :
    (∃ (w : ℕ → Fin 6) (π : Equiv.Perm (Fin 6)), SchurColoring 545 w ∧
      Completes cores[3]! (π ∘ w) ∧ π 0 = 2 ∧ π 1 = 0 ∧ ∃ d, Release.Repair 545 w mask d) ↔
    problem 0 j ∨ problem 3 j ∨ problem 5 j := by
  constructor
  · rintro ⟨w, π, hw, hp, h0, h1, hr⟩
    exact three_of_repair hw hp h0 h1 hj hr
  · intro h
    obtain ⟨w, π, hw, hp, h0, h1, ha, hb, hc⟩ := exists_all_three
    refine ⟨w, π, hw, hp, h0, h1, (repair_iff_six hw hp h0 h1 hj).mpr ?_⟩
    rcases h with h | h | h
    · exact ⟨0, ha, h⟩
    · exact ⟨3, hb, h⟩
    · exact ⟨5, hc, h⟩

end ClassicalSchur.Locked545.Release2345
