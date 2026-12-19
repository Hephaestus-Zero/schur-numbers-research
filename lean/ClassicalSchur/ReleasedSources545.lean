/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules
import ClassicalSchur.LockedData545

/-! Releasing whole classes of fixed sites in a partial pattern through 545. -/

namespace ClassicalSchur.Locked545

/-- The colouring agrees with every fixed entry whose prescribed colour is outside `R`. -/
def AgreesOutsideReleased (K : List ℕ) (R : Finset (Fin 6)) (v : ℕ → Fin 6) : Prop :=
  ∀ i c : ℕ, 1 ≤ i → i ≤ 545 → K[i-1]? = some c → ∀ hc : c < 6,
    (⟨c, hc⟩ : Fin 6) ∉ R → v i = ⟨c, hc⟩

/-- Releasing any `r` prescribed colours still precludes a Schur colouring through 546. -/
def ReleaseObstruction (K : List ℕ) (r : ℕ) : Prop :=
  ∀ R : Finset (Fin 6), R.card = r → ∀ v : ℕ → Fin 6,
    SchurColoring 546 v → ¬ AgreesOutsideReleased K R v

/-- The source colours at changed fixed sites of `K` through 545. -/
def changedSourceLabels (K : List ℕ) (w v : ℕ → Fin 6) : Finset (Fin 6) :=
  ((Finset.Icc 1 545).filter fun i => (K[i-1]?).getD 6 < 6 ∧ w i ≠ v i).image w

private theorem changedSourceLabels_subset_iff {K : List ℕ} {w v : ℕ → Fin 6}
    {R : Finset (Fin 6)} (hw : Completes K w) :
    changedSourceLabels K w v ⊆ R ↔ AgreesOutsideReleased K R v := by
  constructor
  · intro h i c hlo hhi hK hc hR
    have hwi : w i = ⟨c, hc⟩ := Fin.ext (hw i c hlo hhi hK hc)
    by_contra hEq
    apply hR
    rw [← hwi]
    apply h
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
    · simpa [hK] using hc
    · exact fun he => hEq (he.symm.trans hwi)
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hi, hfixed, hne⟩ := Finset.mem_filter.mp hi
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    cases hK : K[i-1]? with
    | none => simp [hK] at hfixed
    | some c =>
      have hc : c < 6 := by simpa [hK] using hfixed
      have hwi : w i = ⟨c, hc⟩ := Fin.ext (hw i c hlo hhi hK hc)
      by_contra hR
      exact hne (hwi.trans (h i c hlo hhi hK hc (hwi ▸ hR)).symm)

/-- A release obstruction forces changes in at least `r + 1` distinct source colours. -/
theorem changedSourceLabels_ge {K : List ℕ} {r : ℕ} {w v : ℕ → Fin 6}
    (hK : ReleaseObstruction K r) (hr : r ≤ 6) (hw : Completes K w)
    (hv : SchurColoring 546 v) : r + 1 ≤ (changedSourceLabels K w v).card := by
  by_contra! hcard
  obtain ⟨R, hsub, _, hR⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (changedSourceLabels K w v)) (Nat.le_of_lt_succ hcard)
    (show r ≤ (Finset.univ : Finset (Fin 6)).card by simpa using hr)
  exact hK R hR v hv ((changedSourceLabels_subset_iff hw).mp hsub)

/-- A lower bound for a completion implies the corresponding release obstruction. -/
theorem releaseObstruction_of_changedSourceLabels_ge {K : List ℕ} {r : ℕ}
    {w : ℕ → Fin 6} (hw : Completes K w)
    (h : ∀ v, SchurColoring 546 v → r + 1 ≤ (changedSourceLabels K w v).card) :
    ReleaseObstruction K r := by
  intro R hR v hv hagree
  have hbound := h v hv
  have hcard := Finset.card_le_card ((changedSourceLabels_subset_iff hw).mpr hagree)
  omega

/-- Permuting the seed colours preserves the lower bound on distinct source colours. -/
theorem changedSourceLabels_ge_perm {K : List ℕ} {r : ℕ} {w v : ℕ → Fin 6}
    (hK : ReleaseObstruction K r) (hr : r ≤ 6) (hw : Completes K w)
    (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6)) :
    r + 1 ≤ (changedSourceLabels K (π ∘ w) v).card := by
  have hmap : changedSourceLabels K (π ∘ w) v =
      (changedSourceLabels K w (π.symm ∘ v)).image π := by
    unfold changedSourceLabels
    rw [Finset.image_image]
    apply congrArg (Finset.image (π ∘ w))
    apply Finset.filter_congr
    intro i _
    exact and_congr_right fun _ => not_congr π.eq_symm_apply.symm
  rw [hmap, Finset.card_image_of_injective _ π.injective]
  exact changedSourceLabels_ge hK hr hw (hv.comp_perm π.symm)

/-- The three-colour release premise for the locked cores forces at least four
distinct source colours to change, under every relabelling of the seed. -/
theorem changedSourceLabels_ge_four {K : List ℕ} {w v : ℕ → Fin 6}
    (hreleases : ∀ K ∈ cores, ReleaseObstruction K 3) (hk : K ∈ cores)
    (hw : Completes K w) (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6)) :
    4 ≤ (changedSourceLabels K (π ∘ w) v).card :=
  changedSourceLabels_ge_perm (hreleases K hk) (by decide) hw hv π

end ClassicalSchur.Locked545
