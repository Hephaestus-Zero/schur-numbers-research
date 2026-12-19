/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.RobustSources545

/-! A palette obstruction may depend on the exact sets of lost fixed sites. -/

namespace ClassicalSchur.Locked545

/-- After any losses below `q` in each outside colour, some set of sites
has no proper colouring in the palette and retains blockers for every outside colour. -/
def LossObstruction (K : List ℕ) (q : ℕ) : Prop :=
  ∀ (R : Finset (Fin 6)), R.card = 3 → ∀ E : Fin 6 → Finset ℕ,
    (∀ c ∉ R, (E c).card < q) → ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 546 ∧
      PaletteObstruction S R ∧ ∀ x ∈ S, ∀ c ∉ R,
        ∃ B, FixedSourceBlocker K x c B ∧ Disjoint B (E c)

/-- Decreasing the per-colour loss threshold restricts the loss sets to check. -/
theorem LossObstruction.mono {K : List ℕ} {p q : ℕ}
    (h : LossObstruction K q) (hpq : p ≤ q) : LossObstruction K p := by
  intro R hR E hE
  exact h R hR E fun c hc => (hE c hc).trans_le hpq

/-- At least four source colours each lose at least `q` fixed sites under any
relabelling of a seed completing the partial pattern. -/
theorem LossObstruction.changedSourceLabelsAtLeast_ge_four_perm
    {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (h : LossObstruction K q) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) : 4 ≤ (changedSourceLabelsAtLeast K q (π ∘ w) v).card := by
  by_contra! hcard
  obtain ⟨U, hsub, _, hU⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (changedSourceLabelsAtLeast K q (π ∘ w) v))
    (Nat.le_of_lt_succ hcard) (show 3 ≤ (Finset.univ : Finset (Fin 6)).card by simp)
  let R := U.image π.symm
  let E := fun c => changedFixedSitesOf K (π ∘ w) v (π c)
  have hR : R.card = 3 := by
    simpa only [R, Finset.card_image_of_injective _ π.symm.injective] using hU
  have hE : ∀ c ∉ R, (E c).card < q := by
    intro c hc
    by_contra! hq
    apply hc
    refine Finset.mem_image.mpr ⟨π c, hsub ?_, π.symm_apply_apply c⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  obtain ⟨S, _, hS, hB⟩ := h R hR E hE
  let u := π.symm ∘ v
  have hu : SchurColoring 546 u := hv.comp_perm π.symm
  apply hS u ?_ (fun a b ha hb hab _ _ _ => hu a b ha hb hab)
  intro x hx
  by_contra hc
  obtain ⟨B, hblock, hdisj⟩ := hB x hx (u x) hc
  obtain ⟨i, hi, hne⟩ := hblock.forces_edit hu rfl
  obtain ⟨his, hK⟩ := hblock.1 i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp his
  have hwi : w i = u x := Fin.ext (hw _ _ hlo hhi hK (u x).isLt)
  apply Finset.disjoint_left.mp hdisj hi
  refine Finset.mem_filter.mpr ⟨his, by simp [hK], congrArg π hwi, ?_⟩
  exact fun he => hne ((π.eq_symm_apply.mpr he).symm.trans hwi)

/-- The per-class lower bound in the seed's original labels. -/
theorem LossObstruction.changedSourceLabelsAtLeast_ge_four
    {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (h : LossObstruction K q) (hw : Completes K w) (hv : SchurColoring 546 v) :
    4 ≤ (changedSourceLabelsAtLeast K q w v).card := by
  simpa using h.changedSourceLabelsAtLeast_ge_four_perm hw hv (Equiv.refl _)

private theorem DisjointSourceBlockersOn.exists_disjoint_of_card_lt {K : List ℕ} {q : ℕ}
    {D E : Finset ℕ} {c : Fin 6} (h : DisjointSourceBlockersOn K q D c) (hE : E.card < q) :
    ∃ x ∈ D, ∃ B, FixedSourceBlocker K x c B ∧ Disjoint B E := by
  obtain ⟨x, B, hB, hdisj⟩ := h
  by_contra hnone
  have hall (j : Fin q) : ∃ i ∈ B j, i ∈ E := by
    by_contra! hsep
    exact hnone ⟨x j, (hB j).1, B j, (hB j).2, Finset.disjoint_left.mpr hsep⟩
  choose i hiB hiE using hall
  let f : Fin q → E := fun j => ⟨i j, hiE j⟩
  have hinj : Function.Injective f := by
    intro j k he
    by_contra hjk
    have hij : i j = i k := congrArg Subtype.val he
    apply Finset.disjoint_left.mp (hdisj hjk) (hiB j)
    rw [hij]
    exact hiB k
  exact (not_le_of_gt hE) (by simpa using Fintype.card_le_of_injective f hinj)

private theorem DisjointSourceBlockers.exists_disjoint_of_card_lt {K : List ℕ} {q x : ℕ}
    {E : Finset ℕ} {c : Fin 6} (h : DisjointSourceBlockers K q x c) (hE : E.card < q) :
    ∃ B, FixedSourceBlocker K x c B ∧ Disjoint B E := by
  obtain ⟨y, hy, B, hB, hBE⟩ := DisjointSourceBlockersOn.exists_disjoint_of_card_lt h hE
  exact ⟨B, Finset.mem_singleton.mp hy ▸ hB, hBE⟩

/-- A joint blocker that survives the losses singles out an exceptional site to
adjoin to the common set. -/
theorem RobustReleaseObstruction.lossObstruction {K : List ℕ} {q : ℕ}
    (h : RobustReleaseObstruction K q) : LossObstruction K q := by
  intro R hR E hE
  obtain ⟨S, D, c, hc, hS, hD, _, hbad, hSB, hDB, hDC⟩ := h R hR
  obtain ⟨x, hx, B, hB, hBE⟩ := hDC.exists_disjoint_of_card_lt (hE c hc)
  refine ⟨insert x S, ?_, hbad x hx, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hD hx
    · exact hS hy
  · intro y hy d hd
    rcases Finset.mem_insert.mp hy with rfl | hy
    · by_cases hdc : d = c
      · subst d
        exact ⟨B, hB, hBE⟩
      · exact DisjointSourceBlockers.exists_disjoint_of_card_lt
          (hDB y hx d hd hdc) (hE d hd)
    · exact DisjointSourceBlockers.exists_disjoint_of_card_lt (hSB y hy d hd) (hE d hd)

/-- Four losses in each of at least four source colours, conditional on the
explicit checks for the 23 locked patterns. -/
theorem four_source_colours_lose_four {K : List ℕ} {w v : ℕ → Fin 6}
    (checks : ∀ L ∈ cores, LossObstruction L 4)
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) : 4 ≤ (changedSourceLabelsAtLeast K 4 (π ∘ w) v).card :=
  (checks K hk).changedSourceLabelsAtLeast_ge_four_perm hw hv π

end ClassicalSchur.Locked545
