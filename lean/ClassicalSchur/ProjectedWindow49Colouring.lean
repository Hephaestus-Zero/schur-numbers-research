import ClassicalSchur.ProjectedWindow49
import ClassicalSchur.SevenDesignatedCap

/-! A colouring-level interface to the 49-site projected-window estimate.
The geometric triangle classification and the rowwise Ramsey budgets remain
explicit premises; this file does not assert either of them. -/

namespace ClassicalSchur.ProjectedWindow49Colouring

open SevenColumnGeometry SevenDesignatedCap ProjectedWindow49

/-- Matched sites of the central colour in one residue class modulo seven. -/
noncomputable def row (c : Nat → Fin 6) (r : Nat) : Finset (Fin 546) :=
  (family c (c 182)).filter fun x => x.val % 7 = r

/-- The 26 columns in an exterior row of the 78-cycle. -/
def project (x : Fin 546) : Fin 26 := ⟨(x.val / 7) % 26, by omega⟩

/-- The projected columns of matched central-colour sites in one row. -/
noncomputable def projectedRow (c : Nat → Fin 6) (r : Nat) : Finset (Fin 26) :=
  (row c r).image project

/-- Actual selected difference edges contain no monochromatic triangle. -/
def TriangleFree (c : Nat → Fin 6) (s : Finset (Fin 546)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → y ≠ z → x ≠ z →
    ¬ (cycleEdge c x y = cycleEdge c y z ∧ cycleEdge c x y = cycleEdge c x z)

/-- In one residue class the 26-cycle projection determines the 182-column. -/
theorem same_column_of_project_eq {x y : Fin 546} {r : Nat}
    (hx : x.val % 7 = r) (hy : y.val % 7 = r)
    (hp : project x = project y) : column x = column y := by
  have hp' : (x.val / 7) % 26 = (y.val / 7) % 26 := congrArg Fin.val hp
  apply Fin.ext
  change x.val % 182 = y.val % 182
  omega

/-- Properness makes the projection injective on each actual matched row. -/
theorem project_injective {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c) (r : Nat) :
    Set.InjOn project ↑(row c r) := by
  intro x hx y hy hp
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  apply central_column_injective hc hx'.1 hy'.1
  exact same_column_of_project_eq hx'.2 hy'.2 hp

theorem projectedRow_card {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c) (r : Nat) :
    (projectedRow c r).card = (row c r).card :=
  Finset.card_image_of_injOn (project_injective hc r)

/-- A row budget for genuinely triangle-free subsets gives the clean-set cap,
provided the projected triangle classification is available. -/
theorem clean_cap_of_row_budget {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (r j : Nat)
    (hgeometry : ∀ t ⊆ row c r, Clean (t.image project) → TriangleFree c t)
    (hbudget : ∀ t ⊆ row c r, TriangleFree c t → t.card ≤ j) :
    ∀ s ⊆ projectedRow c r, Clean s → s.card ≤ j := by
  classical
  intro s hs hclean
  let t := (row c r).filter fun x => project x ∈ s
  have ht : t ⊆ row c r := Finset.filter_subset _ _
  have himage : t.image project = s := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hx).2
    · intro q hq
      obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hs hq)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, he ▸ hq⟩, he⟩
  have hfree : TriangleFree c t := hgeometry t ht (by simpa [himage] using hclean)
  have hcard : s.card = t.card := by
    rw [← himage, Finset.card_image_of_injOn ((project_injective hc r).mono ht)]
  rw [hcard]
  exact hbudget t ht hfree

/-- With the three rowwise geometric and budget inputs, the actual matched
central-colour sites in rows 1, 2, 3 total at most 49. -/
theorem matched_rows_le_49 {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (j k l : Nat) (hj : j + k + l ≤ 27)
    (hgeometry : ∀ r ∈ ({1, 2, 3} : Finset Nat), ∀ t ⊆ row c r,
      Clean (t.image project) → TriangleFree c t)
    (hbudget1 : ∀ t ⊆ row c 1, TriangleFree c t → t.card ≤ j)
    (hbudget2 : ∀ t ⊆ row c 2, TriangleFree c t → t.card ≤ k)
    (hbudget3 : ∀ t ⊆ row c 3, TriangleFree c t → t.card ≤ l) :
    (row c 1).card + (row c 2).card + (row c 3).card ≤ 49 := by
  have h := projected_total_le_49_of_clean_caps
    (projectedRow c 1) (projectedRow c 2) (projectedRow c 3) j k l hj
    (clean_cap_of_row_budget hc 1 j (hgeometry 1 (by decide)) hbudget1)
    (clean_cap_of_row_budget hc 2 k (hgeometry 2 (by decide)) hbudget2)
    (clean_cap_of_row_budget hc 3 l (hgeometry 3 (by decide)) hbudget3)
  simpa only [projectedRow_card hc] using h

/-- Central-colour sites in a residue class, without assuming matchedness. -/
noncomputable def siteRow (c : Nat → Fin 6) (r : Nat) : Finset (Fin 546) :=
  Finset.univ.filter fun x => 0 < x.val ∧ c x.val = c 182 ∧ x.val % 7 = r

/-- When all sites in the row are matched, the actual row is the matched row. -/
theorem siteRow_eq_row (c : Nat → Fin 6) (r : Nat)
    (hmatch : ∀ x : Fin 546, x.val % 7 = r → 0 < x.val →
      c x.val = c (546 - x.val)) : siteRow c r = row c r := by
  classical
  ext x
  simp only [siteRow, row, family, actualMatched, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hx, hc, hr⟩
    exact ⟨⟨⟨hx, hmatch x hr hx⟩, hc⟩, hr⟩
  · rintro ⟨⟨⟨hx, hm⟩, hc⟩, hr⟩
    exact ⟨hx, hc, hr⟩

/-- The 49-bound applies to all central-colour sites in the three exterior
rows when those rows contain no mixed complementary pairs. -/
theorem site_rows_le_49 {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (j k l : Nat) (hj : j + k + l ≤ 27)
    (hmatch : ∀ x : Fin 546, x.val % 7 ∈ ({1, 2, 3} : Finset Nat) → 0 < x.val →
      c x.val = c (546 - x.val))
    (hgeometry : ∀ r ∈ ({1, 2, 3} : Finset Nat), ∀ t ⊆ row c r,
      Clean (t.image project) → TriangleFree c t)
    (hbudget1 : ∀ t ⊆ row c 1, TriangleFree c t → t.card ≤ j)
    (hbudget2 : ∀ t ⊆ row c 2, TriangleFree c t → t.card ≤ k)
    (hbudget3 : ∀ t ⊆ row c 3, TriangleFree c t → t.card ≤ l) :
    (siteRow c 1).card + (siteRow c 2).card + (siteRow c 3).card ≤ 49 := by
  have hm1 := siteRow_eq_row c 1 (fun x hx hp => hmatch x (by simpa [hx]) hp)
  have hm2 := siteRow_eq_row c 2 (fun x hx hp => hmatch x (by simpa [hx]) hp)
  have hm3 := siteRow_eq_row c 3 (fun x hx hp => hmatch x (by simpa [hx]) hp)
  simpa only [hm1, hm2, hm3] using
    matched_rows_le_49 hc j k l hj hgeometry hbudget1 hbudget2 hbudget3

/-- Folded mixed support divisible by seven makes every nonzero exterior
residue class matched. The support bound is a separate hypothesis. -/
theorem exterior_matched_of_folded_support {c : Nat → Fin 6}
    (hD : ∀ a, 0 < a → a ≤ 273 → MixedPairCore.Mixed 546 c a → a % 7 = 0)
    (x : Fin 546) (hx : x.val % 7 ∈ ({1, 2, 3} : Finset Nat)) (hp : 0 < x.val) :
    c x.val = c (546 - x.val) := by
  by_contra hn
  have hm : MixedPairCore.Mixed 546 c x.val := hn
  have hr : MixedPairCore.Mixed 546 c (MixedPairCore.rep 546 x.val) :=
    (MixedPairCore.mixed_rep x.isLt).2 hm
  have hpos := (MixedPairCore.rep_bounds hp x.isLt).1
  have hle : MixedPairCore.rep 546 x.val ≤ 273 := by
    unfold MixedPairCore.rep
    omega
  have hd := hD _ hpos hle hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  unfold MixedPairCore.rep at hd
  omega

/-- The same site bound with the exterior matchedness supplied by folded
mixed support contained in multiples of seven. -/
theorem site_rows_le_49_of_folded_support {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c)
    (hD : ∀ a, 0 < a → a ≤ 273 → MixedPairCore.Mixed 546 c a → a % 7 = 0)
    (j k l : Nat) (hj : j + k + l ≤ 27)
    (hgeometry : ∀ r ∈ ({1, 2, 3} : Finset Nat), ∀ t ⊆ row c r,
      Clean (t.image project) → TriangleFree c t)
    (hbudget1 : ∀ t ⊆ row c 1, TriangleFree c t → t.card ≤ j)
    (hbudget2 : ∀ t ⊆ row c 2, TriangleFree c t → t.card ≤ k)
    (hbudget3 : ∀ t ⊆ row c 3, TriangleFree c t → t.card ≤ l) :
    (siteRow c 1).card + (siteRow c 2).card + (siteRow c 3).card ≤ 49 :=
  site_rows_le_49 hc j k l hj (exterior_matched_of_folded_support hD)
    hgeometry hbudget1 hbudget2 hbudget3

end ClassicalSchur.ProjectedWindow49Colouring
