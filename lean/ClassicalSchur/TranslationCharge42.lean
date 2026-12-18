import ClassicalSchur.CleanRowBounds
import ClassicalSchur.TranslationCharge

/-! Translation and full-column counts for task 18 of
`docs/classical-schur-s6/universal-obstruction.md` in the main Schur numbers repository. -/

namespace ClassicalSchur.TranslationCharge42

open ClassicalSchur.CleanRowBounds
open Finset

/-- The order-three columns that lie entirely in a row. -/
abbrev full (A : Finset (ZMod 42)) : Finset (ZMod 14) :=
  fullColumns univ rowColumn42 A

/-- Cyclic translation of a row. -/
def translate (A : Finset (ZMod 42)) (t : ZMod 42) : Finset (ZMod 42) :=
  A.map (Equiv.addRight t).toEmbedding

theorem mem_translate {P : Finset (ZMod 42)} {t x : ZMod 42} :
    x ∈ translate P t ↔ x - t ∈ P := by
  simp only [translate, mem_map, Equiv.toEmbedding_apply, Equiv.coe_addRight]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨x - t, hx, sub_add_cancel x t⟩

/-- Each site is covered exactly once for each mark of `P`. -/
theorem coverage (P : Finset (ZMod 42)) (x : ZMod 42) :
    (univ.filter fun t => x ∈ translate P t).card = P.card := by
  rw [card_filter]
  simp_rw [mem_translate]
  exact ((Equiv.subLeft x).sum_comp (fun y => if y ∈ P then 1 else (0 : ℕ))).trans
    (by simp)

theorem translate_translate (P : Finset (ZMod 42)) (t u : ZMod 42) :
    translate (translate P t) u = translate P (t + u) := by
  ext x
  simp only [mem_translate]
  rw [sub_sub, add_comm u t]

@[simp] theorem translate_zero (P : Finset (ZMod 42)) : translate P 0 = P := by
  ext x
  simp [mem_translate]

private theorem column_card (a : ZMod 14) : (rowColumn42 a).card = 3 := by
  decide +revert

/-- Two given columns coincide after exactly three shifts. -/
theorem column_alignment (p a : ZMod 14) :
    (univ.filter fun t : ZMod 42 => p + columnResidue42 t = a).card = 3 := by
  have h : (univ.filter fun t : ZMod 42 => p + columnResidue42 t = a) =
      rowColumn42 (a - p) := by
    ext t
    change t ∈ (univ.filter fun t => p + columnResidue42 t = a) ↔
      t ∈ (univ.filter fun t => columnResidue42 t = a - p)
    simp [eq_sub_iff_add_eq, add_comm]
  rw [h, column_card]

private theorem full_inter (A P : Finset (ZMod 42)) : full (A ∩ P) = full A ∩ full P := by
  ext a
  simp [fullColumns, subset_inter_iff]

/-- Summed over shifts, the charge counts each pair of full columns three times. -/
theorem total_full_columns (P A : Finset (ZMod 42)) :
    (∑ t : ZMod 42, (full (A ∩ translate P t)).card) = 3 * (full P).card * (full A).card := by
  calc
    _ = ∑ t : ZMod 42, ∑ p ∈ full P, ∑ a ∈ full A,
        if p + columnResidue42 t = a then 1 else 0 := by
      apply sum_congr rfl
      intro t _
      rw [full_inter]
      simp only [translate, full, fullColumns42_map_addRight]
      rw [inter_comm, ← filter_mem_eq_inter, filter_map, card_map, card_filter]
      apply sum_congr rfl
      intro p _
      rw [sum_ite_eq]
      by_cases h : p + columnResidue42 t ∈ full A <;> simp [h]
    _ = _ := TranslationCharge.alignment_count univ (full P) (full A)
      (fun t p a => p + columnResidue42 t = a) 3 (fun p _ a _ => column_alignment p a)

/-- The translation charge inequality with the actual full-column counts. -/
theorem charge_bound (P A : Finset (ZMod 42)) (j : ℕ)
    (hlocal : ∀ t, (A ∩ translate P t).card ≤ j + (full (A ∩ translate P t)).card) :
    P.card * A.card ≤ 42 * j + 3 * (full P).card * (full A).card := by
  have h := TranslationCharge.indexed_charge_bound univ A (translate P)
    (fun t => (full (A ∩ translate P t)).card) P.card j
    (fun x _ => coverage P x) (fun t _ => hlocal t)
  simpa only [card_univ, ZMod.card, total_full_columns] using h

/-- A mask whose only forbidden subsets are full columns gives the charge bound
for any row with clean optimum at most `j`. -/
theorem charge_bound_of_cleanBound {forbidden : Finset (Finset (ZMod 42))}
    (P A : Finset (ZMod 42)) (j : ℕ)
    (hrotate : ∀ t : ZMod 42, ∀ T, T ∈ forbidden ↔ translate T t ∈ forbidden)
    (hP : ∀ T ∈ forbidden, T ⊆ P → ∃ a, T = rowColumn42 a)
    (hA : CleanBound forbidden A j) :
    P.card * A.card ≤ 42 * j + 3 * (full P).card * (full A).card := by
  apply charge_bound
  intro t
  obtain ⟨B, hsub, hfull, hcard⟩ := exists_trimmed_set
    (fun a _ => rowColumn42_nonempty a) rowColumn42_pairwiseDisjoint (A ∩ translate P t) 0
  have hB : Clean forbidden B := by
    intro T hT hTB
    have hback : translate T (-t) ⊆ P := by
      have h := (map_subset_map (f := (Equiv.addRight (-t)).toEmbedding)).mpr
        (hTB.trans (hsub.trans inter_subset_right))
      change translate T (-t) ⊆ translate (translate P t) (-t) at h
      simpa only [translate_translate, add_neg_cancel, translate_zero] using h
    obtain ⟨a, ha⟩ := hP _ ((hrotate (-t) T).mp hT) hback
    have hcolumn : rowColumn42 a ⊆ translate B (-t) := by
      rw [← ha]
      exact map_subset_map.mpr hTB
    have hm : a ∈ full (translate B (-t)) := mem_filter.mpr ⟨mem_univ _, hcolumn⟩
    have hz : (full (translate B (-t))).card = 0 := by
      simpa [translate, fullColumns42_map_addRight] using hfull
    exact (Nat.not_lt_zero _) (hz ▸ card_pos.mpr ⟨a, hm⟩)
  have hcap := hA B (hsub.trans inter_subset_left) hB
  change B.card = (A ∩ translate P t).card - ((full (A ∩ translate P t)).card - 0) at hcard
  omega

end ClassicalSchur.TranslationCharge42
