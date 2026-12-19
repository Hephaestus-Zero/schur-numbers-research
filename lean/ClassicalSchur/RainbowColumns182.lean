import ClassicalSchur.DestinationProjection182
import ClassicalSchur.ObstructionClosure546

/-!
# Deficient columns and the split-support rows at 546

A deficient label from `TranslatedProjection182` need not contain a split.
After removing the projected split support, every remaining deficient label
has three matched lifts with three distinct colours. Several splits can
project to the same label, and the compulsory split at 182 projects to zero.
-/

namespace ClassicalSchur.Translated182

open Finset ObstructionClosure546

variable {w : ℕ → Fin 6}

/-- A label in 1,…,90 whose three lifts are all matched and pairwise
distinct in colour. The central column at 91 is omitted. -/
def rainbowLabels (w : ℕ → Fin 6) : Finset ℕ :=
  (Icc 1 90).filter fun d =>
    w d = w (546 - d) ∧ w (d + 182) = w (364 - d) ∧ w (d + 364) = w (182 - d) ∧
    w d ≠ w (d + 182) ∧ w d ≠ w (d + 364) ∧ w (d + 182) ≠ w (d + 364)

/-- The three reflection pairs above label `d` have smaller endpoints
`d`, `d + 182` and `182 - d`. The compulsory split contributes zero. -/
def foldLabel (x : ℕ) : ℕ :=
  if x ≤ 91 then x else if x ≤ 182 then 182 - x else x - 182

def projectedSplits (l : List ℕ) : Finset ℕ :=
  (l.toFinset.image foldLabel).erase 0

theorem rainbow_of_deficient {d : ℕ} (hd : d ∈ Icc 1 90)
    (hdef : DeficientLabel w d) (hout : d ∉ projectedSplits (mixedLabels w)) :
    d ∈ rainbowLabels w := by
  obtain ⟨hl, hu⟩ := mem_Icc.mp hd
  have matched (x : ℕ) (hx : 1 ≤ x) (hx' : x ≤ 272) (he : foldLabel x = d) :
      w x = w (546 - x) := by
    by_contra h
    exact hout (mem_erase.mpr ⟨by omega, mem_image.mpr
      ⟨x, List.mem_toFinset.mpr (mem_mixedLabels.mpr ⟨hx, hx', h⟩), he⟩⟩)
  have ha := matched d hl (by omega) (by unfold foldLabel; split_ifs <;> omega)
  have hb := matched (d + 182) (by omega) (by omega) (by unfold foldLabel; split_ifs <;> omega)
  have hc : w (d + 364) = w (546 - (d + 364)) := by
    have he := matched (182 - d) (by omega) (by omega) (by unfold foldLabel; split_ifs <;> omega)
    rw [show 546 - (182 - d) = d + 364 by omega] at he
    rw [show 546 - (d + 364) = 182 - d by omega]
    exact he.symm
  refine mem_filter.mpr ⟨hd, ha, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [show 364 - d = 546 - (d + 182) by omega]
  · rwa [show 182 - d = 546 - (d + 364) by omega]
  · exact fun e => hdef ⟨0, 1, by decide, by decide, ha, hb, e⟩
  · exact fun e => hdef ⟨0, 2, by decide, by decide, ha, hc, e⟩
  · exact fun e => hdef ⟨1, 2, by decide, by decide, hb, hc, e⟩

/-- Charge each deficient label to a distinct projected split or a fully
matched column with three colours. -/
theorem sixteen_le_rainbow_add_projected (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    16 ≤ (rainbowLabels w).card + (projectedSplits (mixedLabels w)).card := by
  classical
  refine (sixteen_le_deficient hw ha hb).trans ((card_le_card ?_).trans (card_union_le _ _))
  intro d hd
  obtain ⟨hd, hdef⟩ := mem_filter.mp hd
  exact mem_union.mpr (or_iff_not_imp_right.mpr (rainbow_of_deficient hd hdef))

theorem fifteen_le_rainbow_add_projected (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    15 ≤ (rainbowLabels w).card + (projectedSplits (mixedLabels w)).card :=
  le_trans (by decide : 15 ≤ 16) (sixteen_le_rainbow_add_projected hw ha hb)

/-- At four and five splits this forces respectively thirteen and twelve
fully matched columns with three distinct colours. -/
theorem seventeen_le_rainbow_add_splits (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    17 ≤ (rainbowLabels w).card + (mixedLabels w).length := by
  have hm : 182 ∈ mixedLabels w := mem_mixedLabels.mpr ⟨by decide, by decide,
    fun e => hw 182 182 (by decide) (by decide) (by decide) ⟨rfl, e⟩⟩
  have hz : 0 ∈ (mixedLabels w).toFinset.image foldLabel :=
    mem_image.mpr ⟨182, List.mem_toFinset.mpr hm, rfl⟩
  have h := sixteen_le_rainbow_add_projected hw ha hb
  unfold projectedSplits at h
  have hi : ((mixedLabels w).toFinset.image foldLabel).card ≤ (mixedLabels w).length :=
    card_image_le.trans (List.toFinset_card_le _)
  have := card_erase_add_one hz
  omega

open scoped Classical in
/-- If `91` is also split, its folded label is a nonzero projected split
other than `0`, which raises the bound to `18`. -/
theorem eighteen_le_rainbow_add_splits_of_91 (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) (h91 : 91 ∈ mixedLabels w) :
    18 ≤ (rainbowLabels w).card + (mixedLabels w).length := by
  have hm : 182 ∈ mixedLabels w := mem_mixedLabels.mpr ⟨by decide, by decide,
    fun e => hw 182 182 (by decide) (by decide) (by decide) ⟨rfl, e⟩⟩
  set I := (mixedLabels w).toFinset.image foldLabel with hI
  have h0 : 0 ∈ I := mem_image.mpr ⟨182, List.mem_toFinset.mpr hm, rfl⟩
  have h91' : 91 ∈ I.erase 0 :=
    mem_erase.mpr ⟨by decide, mem_image.mpr ⟨91, List.mem_toFinset.mpr h91, rfl⟩⟩
  have hsub : (Icc 1 90).filter (DeficientLabel w) ⊆ rainbowLabels w ∪ ((I.erase 0).erase 91) := by
    intro d hd
    obtain ⟨hd', hdef'⟩ := mem_filter.mp hd
    by_cases hp : d ∈ projectedSplits (mixedLabels w)
    · exact mem_union_right _ (mem_erase.mpr ⟨by have := (mem_Icc.mp hd').2; omega, hp⟩)
    · exact mem_union_left _ (rainbow_of_deficient hd' hdef' hp)
  have h16 := (sixteen_le_deficient hw ha hb).trans ((card_le_card hsub).trans (card_union_le _ _))
  have e1 := card_erase_add_one h0
  have e2 := card_erase_add_one h91'
  have hi : I.card ≤ (mixedLabels w).length :=
    card_image_le.trans (List.toFinset_card_le _)
  omega

theorem sixteen_le_rainbow_add_splits (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    16 ≤ (rainbowLabels w).card + (mixedLabels w).length :=
  le_trans (by decide : 16 ≤ 17) (seventeen_le_rainbow_add_splits hw ha hb)

/-- Each single-support row has two projected split labels and a pair
of low endpoints separated by 182. -/
theorem singleton_row_restriction {g : Group}
    (hg : g = .sevenLast ∨ g = .signature905 ∨ g = .otherSignatures)
    (hw : Proper w) (hrow : InRow w (.listed g))
    (hlow : ∀ x ∈ mixedLabels w, x ≠ 182 → w x = w 546) :
    w 182 ≠ w 546 ∧ (w 364 = w 546 ∨ 14 ≤ (rainbowLabels w).card) := by
  have hcheck : ∀ l ∈ supports g, (projectedSplits l).card ≤ 2 ∧
      ∃ x ∈ l, 0 < x ∧ x < 182 ∧ x + 182 ∈ l := by
    rcases hg with rfl | rfl | rfl <;> decide
  obtain ⟨hp, x, hx, hx0, hx1, hx'⟩ := hcheck _ hrow.2
  have ha : w 182 ≠ w 546 := by
    intro he
    exact hw x 182 hx0 (by decide) (by omega)
      ⟨(hlow x hx (by omega)).trans he.symm, he.trans (hlow _ hx' (by omega)).symm⟩
  refine ⟨ha, or_iff_not_imp_left.mpr fun hb => ?_⟩
  have := sixteen_le_rainbow_add_projected hw ha hb
  omega

/-- The three listed supports that project to a single noncentral column
force both central colours to avoid the terminal colour. -/
theorem one_column_restriction (hw : Proper w)
    (hrow : mixedLabels w ∈ [[26,156,182,208], [52,130,182,234], [78,104,182,260]])
    (hlow : ∀ x ∈ mixedLabels w, x ≠ 182 → w x = w 546) :
    w 182 ≠ w 546 ∧ w 364 ≠ w 546 ∧ 15 ≤ (rainbowLabels w).card := by
  have hcheck : ∀ l ∈ [[26,156,182,208], [52,130,182,234], [78,104,182,260]],
      (projectedSplits l).card ≤ 1 ∧
      ∃ d ∈ l, 0 < d ∧ d < 182 ∧ 182 - d ∈ l ∧ d + 182 ∈ l := by decide
  obtain ⟨hp, d, hd, hd0, hd1, hy', hz'⟩ := hcheck _ hrow
  have hx := hlow d hd (by omega)
  have hy := hlow (182 - d) hy' (by omega)
  have hz := hlow (d + 182) hz' (by omega)
  have ha : w 182 ≠ w 546 :=
    fun e => hw d 182 hd0 (by decide) (by omega) ⟨hx.trans e.symm, e.trans hz.symm⟩
  have hb : w 364 ≠ w 546 := by
    intro e
    apply hw (182 - d) (d + 182) (by omega) (by omega) (by omega)
    rw [show 182 - d + (d + 182) = 364 by omega]
    exact ⟨hy.trans hz.symm, hz.trans e.symm⟩
  have := sixteen_le_rainbow_add_projected hw ha hb
  exact ⟨ha, hb, by omega⟩

end ClassicalSchur.Translated182
