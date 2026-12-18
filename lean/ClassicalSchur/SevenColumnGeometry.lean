import Mathlib
import ClassicalSchur.MixedPairCore

/-! Conditional geometry for the order-three columns used in the four-split
argument. The colouring-specific hypotheses are deliberately explicit. -/

namespace ClassicalSchur.SevenColumnGeometry

open scoped BigOperators

/-- The column of a site in the 546-cycle; each fibre has three sites. -/
def column (x : Fin 546) : Fin 182 := ⟨x.val % 182, Nat.mod_lt _ (by decide)⟩

/-- The least representative of a column. -/
def representative (j : Fin 182) : Fin 546 := ⟨j.val, by have := j.isLt; omega⟩

theorem column_representative (j : Fin 182) : column (representative j) = j := by
  apply Fin.ext
  simp [column, representative, Nat.mod_eq_of_lt j.isLt]

/-- The exact three representatives of each column, including the origin
column `{0,182,364}`. -/
theorem column_members (x : Fin 546) (j : Fin 182) (h : column x = j) :
    x.val = j.val ∨ x.val = j.val + 182 ∨ x.val = j.val + 364 := by
  have hmod : x.val % 182 = j.val := congrArg Fin.val h
  have hx := x.isLt
  have hj := j.isLt
  omega

/-- Distinct sites in one column are separated by 182 or 364. -/
theorem same_column_separation (x y : Fin 546) (h : column x = column y) :
    x.val = y.val ∨ x.val + 182 = y.val ∨ y.val + 182 = x.val ∨
      x.val + 364 = y.val ∨ y.val + 364 = x.val := by
  have hmod : x.val % 182 = y.val % 182 := congrArg Fin.val h
  have hx := x.isLt
  have hy := y.isLt
  omega

/-- Matched nonzero sites, with the complementary site taken about 546. -/
def actualMatched (c : Nat → Fin 6) : Finset (Fin 546) :=
  Finset.univ.filter fun x => 0 < x.val ∧ c x.val = c (546 - x.val)

/-- Properness excludes every matched site in the origin column. -/
theorem origin_column_unmatched {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (x : Fin 546) (hx : column x = 0) : x ∉ actualMatched c := by
  intro hm
  have hm' := (Finset.mem_filter.mp hm).2
  have hcases := column_members x 0 hx
  simp only [Fin.val_zero, Nat.zero_add] at hcases
  rcases hcases with h | h | h
  · omega
  · have hne : c 182 ≠ c 364 := by
      intro he
      exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
    apply hne
    simpa [h] using hm'.2
  · have hne : c 182 ≠ c 364 := by
      intro he
      exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, by simpa using he⟩
    apply hne
    have h' : c 364 = c 182 := by simpa [h] using hm'.2
    exact h'.symm

/-- Properness and matchedness force central-colour sites into distinct
columns. This uses the modular sum rule for matched addends. -/
theorem central_column_injective {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c) :
    Set.InjOn column ↑((actualMatched c).filter fun x => c x.val = c 182) := by
  intro x hx y hy hcol
  have hx' := (Finset.mem_filter.mp hx)
  have hy' := (Finset.mem_filter.mp hy)
  have hxm := (Finset.mem_filter.mp hx'.1).2
  have hym := (Finset.mem_filter.mp hy'.1).2
  have hxlt := x.isLt
  have hylt := y.isLt
  by_contra hne
  have hv : x.val ≠ y.val := fun h => hne (Fin.ext h)
  have hsep := same_column_separation x y hcol
  have hor : (x.val + 182) % 546 = y.val ∨ (y.val + 182) % 546 = x.val := by
    rcases hsep with h | h | h | h | h <;> omega
  rcases hor with h | h
  · exact MixedPairCore.no_oriented hc ⟨hxm.1, hxlt⟩ ⟨by decide, by decide⟩
      ⟨hym.1, hylt⟩ h hx'.2 hy'.2.symm (Or.inl hxm.2)
  · exact MixedPairCore.no_oriented hc ⟨hym.1, hylt⟩ ⟨by decide, by decide⟩
      ⟨hxm.1, hxlt⟩ h hy'.2 hx'.2.symm (Or.inl hym.2)

/-- Columns fully contained in `matched` and monochromatic in `colour`. -/
def fullColumns (matched : Finset (Fin 546)) (colour : Fin 546 → Fin 6)
    (c : Fin 6) : Finset (Fin 182) :=
  Finset.univ.filter fun j => ∀ x, column x = j → x ∈ matched ∧ colour x = c

/-- Matched sites of a specified colour, projected to their columns. -/
def colourColumns (matched : Finset (Fin 546)) (colour : Fin 546 → Fin 6)
    (c : Fin 6) : Finset (Fin 182) :=
  (matched.filter fun x => colour x = c).image column

theorem fullColumns_disjoint (matched : Finset (Fin 546))
    (colour : Fin 546 → Fin 6) {c d : Fin 6} (hcd : c ≠ d) :
    Disjoint (fullColumns matched colour c) (fullColumns matched colour d) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  have hj' := (Finset.mem_filter.mp hj).2 (representative j) (column_representative j)
  have hk' := (Finset.mem_filter.mp hk).2 (representative j) (column_representative j)
  exact hcd (hj'.2.symm.trans hk'.2)

theorem colour_full_disjoint (matched : Finset (Fin 546))
    (colour : Fin 546 → Fin 6) {e c : Fin 6} (hec : e ≠ c) :
    Disjoint (colourColumns matched colour e) (fullColumns matched colour c) := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  obtain ⟨x, hx, hcol⟩ := Finset.mem_image.mp hj
  have hxe := (Finset.mem_filter.mp hx).2
  have hxc := (Finset.mem_filter.mp hk).2 x hcol
  exact hec (hxe.symm.trans hxc.2)

/-- A column budget once matched central-colour sites have distinct columns,
the origin column is unmatched, and the counted full columns have other colours. -/
theorem column_budget
    (matched : Finset (Fin 546)) (colour : Fin 546 → Fin 6) (e : Fin 6)
    (cs : Finset (Fin 6))
    (hzero : ∀ x, column x = 0 → x ∉ matched)
    (hne : e ∉ cs)
    (hinj : Set.InjOn column ↑(matched.filter fun x => colour x = e)) :
    (matched.filter fun x => colour x = e).card +
      ∑ c ∈ cs, (fullColumns matched colour c).card ≤ 181 := by
  classical
  have hpair : (↑cs : Set (Fin 6)).PairwiseDisjoint (fullColumns matched colour) := by
    intro c hc d hd hcd
    exact fullColumns_disjoint matched colour hcd
  have hdis : Disjoint (colourColumns matched colour e)
      (cs.biUnion (fullColumns matched colour)) := by
    apply (Finset.disjoint_biUnion_right _ _ _).2
    intro c hc
    exact colour_full_disjoint matched colour (by intro h; subst c; exact hne hc)
  have hsub : colourColumns matched colour e ∪ cs.biUnion (fullColumns matched colour) ⊆
      Finset.univ.erase (0 : Fin 182) := by
    intro j hj
    rw [Finset.mem_erase]
    constructor
    · intro hj0
      subst j
      rcases Finset.mem_union.mp hj with he | hf
      · obtain ⟨x, hx, hcol⟩ := Finset.mem_image.mp he
        exact hzero x hcol (Finset.mem_filter.mp hx).1
      · obtain ⟨c, hc, hfull⟩ := Finset.mem_biUnion.mp hf
        have hz := (Finset.mem_filter.mp hfull).2 0 (by decide)
        exact hzero 0 (by decide) hz.1
    · exact Finset.mem_univ _
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis, Finset.card_biUnion hpair] at hcard
  have himage : (colourColumns matched colour e).card =
      (matched.filter fun x => colour x = e).card := Finset.card_image_of_injOn hinj
  rw [himage] at hcard
  simpa using hcard

/-- The 181-column budget for actual matched sites in any proper colouring.
The colours in `cs` must omit the central colour `c 182`. -/
theorem actual_column_budget {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (cs : Finset (Fin 6)) (hne : c 182 ∉ cs) :
    ((actualMatched c).filter fun x => c x.val = c 182).card +
      ∑ d ∈ cs, (fullColumns (actualMatched c) (fun x => c x.val) d).card ≤ 181 := by
  exact column_budget (actualMatched c) (fun x => c x.val) (c 182) cs
    (origin_column_unmatched hc) hne (central_column_injective hc)

end ClassicalSchur.SevenColumnGeometry
