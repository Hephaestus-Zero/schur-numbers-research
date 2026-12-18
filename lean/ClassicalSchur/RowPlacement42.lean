import ClassicalSchur.CleanRowBounds
import ClassicalSchur.ExteriorRows42

/-!
# Rotation and distance masks for row placements

Task 14 of `docs/classical-schur-s6/universal-obstruction.md` and the
candidate sets of `docs/audits/s6-early-witness-2026-12-17/placements42.md`
in the main Schur numbers repository. Row sites use the table's index
coordinates: the site at `r + 13 * i` has index `i`.
-/

namespace ClassicalSchur.RowPlacement42

open CleanRowBounds

/-- The representative of a cyclic distance, folded into `0, …, 21`. -/
def fold (d : ZMod 42) : ℕ := min d.val (42 - d.val)

theorem fold_neg (d : ZMod 42) : fold (-d) = fold d := by
  by_cases h : d = 0
  · simp [h]
  · rw [fold, fold, ZMod.neg_val, ite_eq_right h]
    have := d.val_lt
    omega

private theorem fold_eq_cases {d e : ZMod 42} (h : fold e = fold d) :
    e = d ∨ e = -d := by
  by_cases hd : d = 0
  · left
    apply (ZMod.val_injective 42)
    simp only [fold, hd, ZMod.val_zero] at h ⊢
    have := e.val_lt
    omega
  · have he := e.val_lt
    have hd' := d.val_lt
    simp only [fold] at h
    rcases (show e.val = d.val ∨ e.val = 42 - d.val by omega) with h' | h'
    · exact Or.inl ((ZMod.val_injective 42) h')
    · exact Or.inr ((ZMod.val_injective 42) (by rwa [ZMod.neg_val, ite_eq_right hd]))

/-- The set of folded nonzero differences of a row. -/
def differences (A : Finset (ZMod 42)) : Finset ℕ :=
  ((A ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => fold (p.2 - p.1)

theorem mem_differences {A : Finset (ZMod 42)} {d : ℕ} :
    d ∈ differences A ↔ ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ fold (y - x) = d := by
  simp only [differences, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  grind

/-- Rotation preserves every folded difference. -/
theorem differences_map_addRight (A : Finset (ZMod 42)) (t : ZMod 42) :
    differences (A.map (Equiv.addRight t).toEmbedding) = differences A := by
  ext d
  simp only [mem_differences, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_addRight]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    exact ⟨x, hx, y, hy, by simpa using hne, by simpa using hd⟩
  · rintro ⟨x, hx, y, hy, hne, hd⟩
    exact ⟨x + t, ⟨x, hx, rfl⟩, y + t, ⟨y, hy, rfl⟩, by simpa, by simpa⟩

/-- Actual row sites in index coordinates. -/
def indexRow {k : ℕ} (w : ℕ → Fin k) (c : Fin k) (r : Fin 13) :
    Finset (ZMod 42) :=
  (ExteriorRows42.sites w c r).image fun x => (x / 13 : ℕ)

/-- A distance is forbidden once either sign of its internal label has colour `c`.
At distance 21 both signs denote the same internal site. -/
def distanceMask {k : ℕ} (w : ℕ → Fin k) (c : Fin k) : Finset ℕ :=
  ((Finset.Icc 1 41).filter fun i => w (13 * i) = c).image fun i : ℕ => fold (i : ZMod 42)

private theorem distance_colours_avoid {k : ℕ} {w : ℕ → Fin k} {c : Fin k}
    {r : Fin 13} {x y : ℕ}
    (hw : SchurColoring 545 w) (hs : ExteriorRows42.SplitsOn13 w)
    (hx : x ∈ ExteriorRows42.sites w c r) (hy : y ∈ ExteriorRows42.sites w c r)
    (hxy : x < y) : w (y - x) ≠ c ∧ w (546 - (y - x)) ≠ c := by
  have hyc := ExteriorRows42.reflected_colour hs hy
  obtain ⟨⟨hxl, hxu⟩, _, _, hxc⟩ := ExteriorRows42.mem_sites.mp hx
  obtain ⟨⟨hyl, hyu⟩, _, _, hyc'⟩ := ExteriorRows42.mem_sites.mp hy
  constructor
  · intro hc
    exact hw (y - x) x (by omega) hxl (by omega) (hc.trans hxc.symm)
      (by rw [show y - x + x = y by omega, hyc', hc])
  · intro hc
    exact hw x (546 - y) hxl (by omega) (by omega) (hxc.trans hyc.symm)
      (by rwa [show x + (546 - y) = 546 - (y - x) by omega, hxc])

private theorem ascending_difference_notMem_mask {k : ℕ} {w : ℕ → Fin k} {c : Fin k}
    {r : Fin 13} {x y : ℕ}
    (hw : SchurColoring 545 w) (hs : ExteriorRows42.SplitsOn13 w)
    (hx : x ∈ ExteriorRows42.sites w c r) (hy : y ∈ ExteriorRows42.sites w c r)
    (hxy : x < y) :
    fold ((y / 13 : ℕ) - (x / 13 : ℕ) : ZMod 42) ∉ distanceMask w c := by
  intro hm
  obtain ⟨i, hi, hfold⟩ := Finset.mem_image.mp hm
  obtain ⟨hi, hic⟩ := Finset.mem_filter.mp hi
  obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
  obtain ⟨⟨hxl, hxu⟩, _, hxr, _⟩ := ExteriorRows42.mem_sites.mp hx
  obtain ⟨⟨hyl, hyu⟩, _, hyr, _⟩ := ExteriorRows42.mem_sites.mp hy
  have hr : x % 13 = y % 13 := by
    simpa only [Fin.val_natCast] using congrArg Fin.val (hxr.trans hyr.symm)
  have hq : x / 13 < y / 13 := by omega
  have hdu : y / 13 - x / 13 < 42 := by omega
  have hdist : 13 * (y / 13 - x / 13) = y - x := by omega
  let d := y / 13 - x / 13
  rw [← Nat.cast_sub hq.le] at hfold
  change fold (i : ZMod 42) = fold (d : ZMod 42) at hfold
  have hav := distance_colours_avoid hw hs hx hy hxy
  have hiv : (i : ZMod 42).val = i := ZMod.val_natCast_of_lt (by omega)
  have hdv : (d : ZMod 42).val = d := ZMod.val_natCast_of_lt hdu
  rcases fold_eq_cases hfold with he | he
  · have h : i = d := by simpa only [hiv, hdv] using congrArg ZMod.val he
    exact hav.1 (by rwa [h, hdist] at hic)
  · have hn : (d : ZMod 42) ≠ 0 := by
      intro hz
      have : d = 0 := by simpa only [hdv, ZMod.val_zero] using congrArg ZMod.val hz
      change y / 13 - x / 13 = 0 at this
      omega
    have h : i = 42 - d := by
      simpa only [hiv, ZMod.neg_val, ite_eq_right hn, hdv] using congrArg ZMod.val he
    change i = 42 - (y / 13 - x / 13) at h
    have hsigned : 13 * i = 546 - (y - x) := by omega
    exact hav.2 (by rwa [hsigned] at hic)

/-- Every actual exterior row avoids the distance mask of its colour. -/
theorem disjoint_differences_distanceMask {k : ℕ} {w : ℕ → Fin k}
    (hw : SchurColoring 545 w) (hs : ExteriorRows42.SplitsOn13 w)
    (c : Fin k) (r : Fin 13) :
    Disjoint (differences (indexRow w c r)) (distanceMask w c) := by
  apply Finset.disjoint_left.mpr
  intro d hd
  obtain ⟨a, hx, b, hy, hne, rfl⟩ := mem_differences.mp hd
  unfold indexRow at hx hy
  obtain ⟨x, hxSite, hxa⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hySite, hyb⟩ := Finset.mem_image.mp hy
  subst a b
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact ascending_difference_notMem_mask hw hs hxSite hySite hxy
  · exact (hne rfl).elim
  · rw [← neg_sub, fold_neg]
    exact ascending_difference_notMem_mask hw hs hySite hxSite hyx

/-- Parity in the 42-cycle. -/
def siteParity : ZMod 42 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 42) (ZMod 2)

/-- Parity of the sites of a column, read from its residue modulo 14. -/
def columnParity : ZMod 14 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 14) (ZMod 2)

theorem columnParity_columnResidue42 (x : ZMod 42) :
    columnParity (columnResidue42 x) = siteParity x := by
  change (columnParity.comp columnResidue42) x = _
  simp [columnParity, columnResidue42, siteParity]

/-- The count of the row's sites of a given parity. -/
def siteCount (A : Finset (ZMod 42)) (p : ZMod 2) : ℕ :=
  (A.filter fun x => siteParity x = p).card

/-- The count of full order-three columns of a given parity. -/
def fullColumnCount (A : Finset (ZMod 42)) (p : ZMod 2) : ℕ :=
  ((fullColumns Finset.univ rowColumn42 A).filter fun x => columnParity x = p).card

private theorem parityCount_map_addRight {n : ℕ} [NeZero n]
    (q : ZMod n →+* ZMod 2) (A : Finset (ZMod n)) (t : ZMod n) (p : ZMod 2) :
    ((A.map (Equiv.addRight t).toEmbedding).filter (fun x => q x = p + q t)).card =
      (A.filter fun x => q x = p).card := by
  rw [Finset.filter_map, Finset.card_map]
  simp [Function.comp_def, map_add]

/-- A rotation changes both parity counts by its parity. -/
theorem counts_map_addRight (A : Finset (ZMod 42)) (t : ZMod 42) (p : ZMod 2) :
    siteCount (A.map (Equiv.addRight t).toEmbedding) (p + siteParity t) = siteCount A p ∧
    fullColumnCount (A.map (Equiv.addRight t).toEmbedding) (p + siteParity t) =
      fullColumnCount A p := by
  refine ⟨parityCount_map_addRight siteParity A t p, ?_⟩
  unfold fullColumnCount
  rw [fullColumns42_map_addRight, ← columnParity_columnResidue42 t]
  exact parityCount_map_addRight columnParity _ _ p

/-- Odd rotation preserves the folded differences and swaps both parity counts
with their opposite-parity counts in the same rotation. -/
theorem odd_rotation (A : Finset (ZMod 42)) (t : ZMod 42) (ht : siteParity t = 1) :
    let B := A.map (Equiv.addRight t).toEmbedding
    differences B = differences A ∧ ∀ p : ZMod 2,
      siteCount B (p + 1) = siteCount A p ∧
      fullColumnCount B (p + 1) = fullColumnCount A p :=
  ⟨differences_map_addRight A t, fun p => by simpa only [ht] using counts_map_addRight A t p⟩

end ClassicalSchur.RowPlacement42
