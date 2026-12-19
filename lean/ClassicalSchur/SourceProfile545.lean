/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.FrozenPins545
import ClassicalSchur.PairBound545
import ClassicalSchur.TerminalCert545

/-! # Losses in three distinct source colours at the 545 boundary -/

namespace ClassicalSchur.Locked545

/-- Some source colour other than the terminal colour loses at least twelve pins. -/
theorem second_source_loses_twelve {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6)) :
    ∃ d : Fin 6, d ≠ v 546 ∧ 12 ≤ (changedFixedSitesOf K (π ∘ w) v d).card :=
  (all_terminal_rows_twelve hk).exists_other hk hw hv π

/-- The released palette contains three different source colours losing
at least 27, 12 and 5 fixed sites, with the terminal colour first. -/
theorem frozen_loss_profile {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6))
    {R : Finset (Fin 6)} (hfreeze : ∀ i ∈ fixedPins K, π (w i) ∉ R → v i = π (w i)) :
    3 ≤ R.card ∧ v 546 ∈ R ∧ ∃ d ∈ R, ∃ e ∈ R,
      d ≠ v 546 ∧ e ≠ v 546 ∧ e ≠ d ∧
      27 ≤ (changedFixedSitesOf K (π ∘ w) v (v 546)).card ∧
      12 ≤ (changedFixedSitesOf K (π ∘ w) v d).card ∧
      5 ≤ (changedFixedSitesOf K (π ∘ w) v e).card := by
  let S := changedSourceLabelsAtLeast K 5 (π ∘ w) v
  have hS : 3 ≤ S.card := three_source_colours_lose_five hk hw hv π
  have hsub : S ⊆ R := by
    intro a ha
    have h5 := (Finset.mem_filter.mp ha).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) h5)
    obtain ⟨hrange, hpin, hcol, he⟩ := Finset.mem_filter.mp hi
    change π (w i) = a at hcol
    by_contra hn
    exact he (hfreeze i (Finset.mem_filter.mpr ⟨hrange, hpin⟩) (by rwa [hcol])).symm
  have h27 := terminal_source_loses_twenty_seven hk hw hv π
  obtain ⟨d, hd, h12⟩ := second_source_loses_twelve hk hw hv π
  have hlt : ({v 546, d} : Finset (Fin 6)).card < S.card :=
    lt_of_le_of_lt Finset.card_le_two hS
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  have ht : v 546 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : 5 ≤ 27).trans h27⟩
  have hd' : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by decide : 5 ≤ 12).trans h12⟩
  exact ⟨hS.trans (Finset.card_le_card hsub), hsub ht, d, hsub hd', e, hsub he,
    hd, hne.1, hne.2, h27, h12, (Finset.mem_filter.mp he).2⟩

/-- Three distinct source labels with the terminal colour first. -/
theorem source_loss_profile {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6)) :
    ∃ d e : Fin 6, d ≠ v 546 ∧ e ≠ v 546 ∧ e ≠ d ∧
      27 ≤ (changedFixedSitesOf K (π ∘ w) v (v 546)).card ∧
      12 ≤ (changedFixedSitesOf K (π ∘ w) v d).card ∧
      5 ≤ (changedFixedSitesOf K (π ∘ w) v e).card := by
  obtain ⟨_, _, d, _, e, _, h⟩ := frozen_loss_profile hk hw hv π (R := Finset.univ) (by simp)
  exact ⟨d, e, h⟩

/-- Choose the same pattern for all target colourings and relabellings.
The profile counts losses within the total of at least 51 fixed-site edits. -/
theorem InPatterns.source_loss_profile {w : ℕ → Fin 6} (hw : InPatterns w) :
    ∃ K ∈ cores, ∃ τ : Equiv.Perm (Fin 6), Completes K (τ ∘ w) ∧
      ∀ v : ℕ → Fin 6, SchurColoring 546 v → ∀ π : Equiv.Perm (Fin 6),
        51 ≤ ((fixedPins K).filter fun i => π (w i) ≠ v i).card ∧
        ∃ d e : Fin 6, d ≠ v 546 ∧ e ≠ v 546 ∧ e ≠ d ∧
          27 ≤ (changedFixedSitesOf K (π ∘ w) v (v 546)).card ∧
          12 ≤ (changedFixedSitesOf K (π ∘ w) v d).card ∧
          5 ≤ (changedFixedSitesOf K (π ∘ w) v e).card := by
  obtain ⟨K, hk, τ, ht⟩ := hw
  refine ⟨K, hk, τ, ht, ?_⟩
  intro v hv π
  let ρ := τ.symm.trans π
  have h : ρ ∘ (τ ∘ w) = π ∘ w := by
    funext x
    simp [ρ]
  constructor
  · have h51 := (frozen_complement hk ht hv ρ (R := Finset.univ) (by simp)).2.2
    simpa [ρ] using h51
  · rw [← h]
    exact ClassicalSchur.Locked545.source_loss_profile hk ht hv ρ

end ClassicalSchur.Locked545
