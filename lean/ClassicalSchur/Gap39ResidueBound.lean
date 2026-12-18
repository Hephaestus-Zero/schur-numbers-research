/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.FiveWitness

/-!
# A residue-pair bound for a missing gap-39 witness

We use the adjacent-column exclusions from the “A local restriction independent
of the catalogue” section of `docs/audits/s6-two-missing-2026-12-17/README.md`
in `flound1129/schur-numbers` (revision `c99c1f6e7d5e8b960ea9037dddc4e21f764a1d65`).
Three consecutive columns contribute at most four sites. The 14 columns split
into four such triples and one adjacent pair.
-/

namespace ClassicalSchur.FiveWitness

private def leftSite (r i : ℕ) : ℕ := r + 39 * i

private def rightSite (r i : ℕ) : ℕ := 546 - leftSite r i

private def column (r i : ℕ) : Finset ℕ := {leftSite r i, rightSite r i}

variable {k : ℕ} {w : ℕ → Fin k} {d : Fin k} {r i : ℕ}

private def marked (w : ℕ → Fin k) (d : Fin k) (r i : ℕ) : Prop :=
  w (leftSite r i) = d ∧ w (rightSite r i) = d

private def columnCount (w : ℕ → Fin k) (d : Fin k) (r i : ℕ) : ℕ :=
  ((column r i).filter fun x => w x = d).card

private theorem count_le_two (w : ℕ → Fin k) (d : Fin k) (r i : ℕ) :
    columnCount w d r i ≤ 2 :=
  (Finset.card_filter_le _ _).trans Finset.card_le_two

private theorem count_le_one (h : ¬ marked w d r i) : columnCount w d r i ≤ 1 := by
  by_cases hleft : w (leftSite r i) = d
  · have hright : w (rightSite r i) ≠ d := fun he => h ⟨hleft, he⟩
    simp [columnCount, column, Finset.filter_insert, Finset.filter_singleton, hleft, hright]
  · by_cases hright : w (rightSite r i) = d <;>
      simp [columnCount, column, Finset.filter_insert, Finset.filter_singleton, hleft, hright]

private theorem adjacent_exclusions (hr : 1 ≤ r) (hr' : r ≤ 19) (hr13 : r ≠ 13)
    (hi : i < 13) (hn : ¬ Witness 546 39 w d (fun x => ¬ 13 ∣ x)) :
    (marked w d r (i + 1) → w (leftSite r i) ≠ d) ∧
    (marked w d r i → w (rightSite r (i + 1)) ≠ d) := by
  constructor
  · rintro ⟨hle, hre⟩ he
    refine hn ⟨leftSite r (i + 1), leftSite r i, ?_, ?_, ?_, Or.inl ?_, ?_, hle, hre, he⟩
    all_goals unfold leftSite; omega
  · rintro ⟨hle, hre⟩ he
    have hle' : w (546 - rightSite r i) = d := by
      have hmirror : 546 - rightSite r i = leftSite r i := by unfold rightSite leftSite; omega
      rwa [hmirror]
    refine hn ⟨rightSite r i, rightSite r (i + 1), ?_, ?_, ?_, Or.inl ?_, ?_, hre, hle', he⟩
    all_goals unfold rightSite leftSite; omega

private theorem count_adjacent_le_three
    (hex : marked w d r i → w (rightSite r (i + 1)) ≠ d) :
    columnCount w d r i + columnCount w d r (i + 1) ≤ 3 := by
  by_cases hm : marked w d r i
  · have hfirst := count_le_two w d r i
    have hsecond := count_le_one (fun h => hex hm h.2)
    omega
  · have hfirst := count_le_one hm
    have hsecond := count_le_two w d r (i + 1)
    omega

private theorem count_three_consecutive_le_four
    (hex₀ : (marked w d r (i + 1) → w (leftSite r i) ≠ d) ∧
      (marked w d r i → w (rightSite r (i + 1)) ≠ d))
    (hex₁ : (marked w d r (i + 2) → w (leftSite r (i + 1)) ≠ d) ∧
      (marked w d r (i + 1) → w (rightSite r (i + 2)) ≠ d)) :
    columnCount w d r i + columnCount w d r (i + 1) + columnCount w d r (i + 2) ≤ 4 := by
  have hfirst := count_le_two w d r i
  have hmiddle := count_le_two w d r (i + 1)
  have hlast := count_le_two w d r (i + 2)
  by_cases hm₀ : marked w d r i
  · have hright := hex₀.2 hm₀
    by_cases hm₂ : marked w d r (i + 2)
    · have hleft := hex₁.1 hm₂
      have hzero : columnCount w d r (i + 1) = 0 := by
        simp [columnCount, column, Finset.filter_insert, Finset.filter_singleton, hleft, hright]
      omega
    · have hmiddle' := count_le_one (fun h => hright h.2)
      have hlast' := count_le_one hm₂
      omega
  · have hfirst' := count_le_one hm₀
    by_cases hm₁ : marked w d r (i + 1)
    · have hlast' := count_le_one (fun h => hex₁.2 hm₁ h.2)
      omega
    · have hmiddle' := count_le_one hm₁
      omega

/-- In the absence of an exterior witness at gap 39 for colour `d`, that colour
occupies at most 19 sites in the residue pair `±r` modulo 39 in `[1, 545]`.
The bound uses only the absence of the witness, and holds for any colouring. -/
theorem card_residue_pair_le_nineteen_of_no_gap39_witness
    (hr : 1 ≤ r) (hr' : r ≤ 19) (hr13 : r ≠ 13)
    (hn : ¬ Witness 546 39 w d (fun x => ¬ 13 ∣ x)) :
    ((Finset.Icc 1 545).filter (fun x => (x % 39 = r ∨ x % 39 = 39 - r) ∧ w x = d)).card ≤ 19 := by
  have hcover : (Finset.Icc 1 545).filter
      (fun x => (x % 39 = r ∨ x % 39 = 39 - r) ∧ w x = d) ⊆
      (Finset.range 14).biUnion (fun j => (column r j).filter fun x => w x = d) := by
    intro x hx
    obtain ⟨hxrange, hres, hxd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp hxrange
    apply Finset.mem_biUnion.mpr
    rcases hres with hres | hres
    · have he : x = leftSite r (x / 39) := by unfold leftSite; omega
      exact ⟨x / 39, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
        ⟨Finset.mem_insert.mpr (Or.inl he), hxd⟩⟩
    · have he : x = rightSite r ((546 - x) / 39) := by unfold rightSite leftSite; omega
      exact ⟨(546 - x) / 39, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr
        ⟨Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he)), hxd⟩⟩
  refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
  change ∑ j ∈ Finset.range 14, columnCount w d r j ≤ 19
  have hex {j : ℕ} (hj : j < 13) := adjacent_exclusions hr hr' hr13 hj hn
  have triple {j : ℕ} (hj : j + 1 < 13) :=
    count_three_consecutive_le_four (hex (j := j) (by omega)) (hex hj)
  have h₀ := triple (j := 0) (by decide)
  have h₃ := triple (j := 3) (by decide)
  have h₆ := triple (j := 6) (by decide)
  have h₉ := triple (j := 9) (by decide)
  have h₁₂ := count_adjacent_le_three (hex (j := 12) (by decide)).2
  norm_num [Finset.sum_range_succ] at h₀ h₃ h₆ h₉ h₁₂ ⊢
  omega

end ClassicalSchur.FiveWitness
