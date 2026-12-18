import ClassicalSchur.FoldedMarkRows42

/-! Kernel checks of the 20-mark charge masks on the retained folded labelings
with signatures 3109 and 3237. The masks are from `after42.out` in
`docs/audits/s6-early-witness-2026-12-17` in the main Schur numbers repository. -/

namespace ClassicalSchur.RetainedCharge42

open Finset
open ClassicalSchur.CleanRowBounds ClassicalSchur.TranslationCharge42
open ClassicalSchur.LargeRowMarks42 ClassicalSchur.FoldedMarkRows42

private def points (bits : ℕ) : List (ZMod 42) :=
  ((List.range 42).filter (Nat.testBit bits)).map fun i : ℕ => (i : ZMod 42)

private theorem mem_points {bits : ℕ} {x : ZMod 42} (hx : x ∈ mask bits) : x ∈ points bits := by
  unfold points
  refine List.mem_map.mpr ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr x.val_lt, (mem_filter.mp hx).2⟩

private def pattern (x y z : ZMod 42) : ℕ :=
  2 ^ RowPlacement42.fold (y - x) ||| 2 ^ RowPlacement42.fold (z - y) |||
    2 ^ RowPlacement42.fold (z - x)

/-- Record the distance patterns of triples that do not form a full column. -/
private def patterns (bits : ℕ) : List ℕ :=
  ((points bits).flatMap fun x => (points bits).flatMap fun y =>
    (points bits).filterMap fun z =>
      if x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          ¬ (columnResidue42 x = columnResidue42 y ∧ columnResidue42 y = columnResidue42 z)
      then some (pattern x y z) else none).eraseDups

private theorem mem_patterns {bits : ℕ} {x y z : ZMod 42}
    (hx : x ∈ mask bits) (hy : y ∈ mask bits) (hz : z ∈ mask bits)
    (hne : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hnoncolumn : ¬ (columnResidue42 x = columnResidue42 y ∧
      columnResidue42 y = columnResidue42 z)) : pattern x y z ∈ patterns bits := by
  simp only [patterns, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap]
  exact ⟨x, mem_points hx, y, mem_points hy, z, mem_points hz, ite_eq_left
    ⟨hne.1, hne.2.1, hne.2.2, hnoncolumn⟩⟩

private theorem monochrome_pattern {m : ℕ} {x y z : ZMod 42}
    (hxy : Nat.testBit m (RowPlacement42.fold (y - x)) = true)
    (hyz : Nat.testBit m (RowPlacement42.fold (z - y)) = true)
    (hxz : Nat.testBit m (RowPlacement42.fold (z - x)) = true) :
    m &&& pattern x y z = pattern x y z := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h₁ : RowPlacement42.fold (y - x) = i <;>
    by_cases h₂ : RowPlacement42.fold (z - y) = i <;>
    by_cases h₃ : RowPlacement42.fold (z - x) = i <;>
    simp_all [pattern]

private theorem column_card (a : ZMod 14) : (rowColumn42 a).card = 3 := by
  change (univ.filter fun x => columnResidue42 x = a).card = 3
  simpa using column_alignment 0 a

private theorem checked_patterns_sound (bits : ℕ) (colours : List ℕ)
    (hcheck : Swap42Certificate.patternClean (patterns bits) colours = true) :
    ∀ T ∈ forbidden colours, T ⊆ mask bits → ∃ a, T = rowColumn42 a := by
  intro T hT hsub
  classical
  simp only [Swap42Certificate.patternClean, List.all_eq_true, bne_iff_ne] at hcheck
  unfold forbidden at hT
  simp only [mem_filter, mem_powersetCard] at hT
  obtain ⟨⟨_, hcard⟩, x, hx, y, hy, z, hz, hxy, hxz, hyz, m, hm, e₁, e₂, e₃⟩ := hT
  have hcolumn : columnResidue42 x = columnResidue42 y ∧
      columnResidue42 y = columnResidue42 z := by
    by_contra hnoncolumn
    have hp := mem_patterns (hsub hx) (hsub hy) (hsub hz) ⟨hxy, hxz, hyz⟩ hnoncolumn
    exact (hcheck _ hp m hm) (monochrome_pattern e₁ e₂ e₃)
  have htriple : T = {x, y, z} := by
    have hxyz : ({x, y, z} : Finset (ZMod 42)) ⊆ T := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have hsize : ({x, y, z} : Finset (ZMod 42)).card = 3 :=
      card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
    exact (eq_of_subset_of_card_le hxyz (by rw [hcard, hsize])).symm
  refine ⟨columnResidue42 x, eq_of_subset_of_card_le (fun w hw => ?_) ?_⟩
  · change w ∈ univ.filter (fun v => columnResidue42 v = columnResidue42 x)
    rw [htriple] at hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · simp
    · simp [hcolumn.1]
    · simp [hcolumn.1, hcolumn.2]
  · rw [hcard, column_card]

private def checkedAssignment (r : ℕ × List ℕ) : Bool :=
  if r.1 = 3109 then Swap42Certificate.patternClean (patterns 864147360987) r.2
  else if r.1 = 3237 then Swap42Certificate.patternClean (patterns 877837634763) r.2
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem assignments_checked : Swap42Certificate.assignments.all checkedAssignment = true := by
  decide +kernel

/-- The charged 3109 mask has only full-column forbidden triples on this list. -/
theorem retained_vertical3109 {r : ℕ × List ℕ}
    (hr : r ∈ Swap42Certificate.assignments) (hs : r.1 = 3109) :
    ∀ T ∈ forbidden r.2, T ⊆ charge3109 → ∃ a, T = rowColumn42 a := by
  apply checked_patterns_sound
  simpa [checkedAssignment, hs] using List.all_eq_true.mp assignments_checked r hr

/-- The charged 3237 mask has only full-column forbidden triples on this list. -/
theorem retained_vertical3237 {r : ℕ × List ℕ}
    (hr : r ∈ Swap42Certificate.assignments) (hs : r.1 = 3237) :
    ∀ T ∈ forbidden r.2, T ⊆ charge3237 → ∃ a, T = rowColumn42 a := by
  apply checked_patterns_sound
  have hs' : r.1 ≠ 3109 := by omega
  simpa [checkedAssignment, hs, hs'] using List.all_eq_true.mp assignments_checked r hr

theorem retained_charge3109 {r : ℕ × List ℕ}
    (hr : r ∈ Swap42Certificate.assignments) (hs : r.1 = 3109)
    {A : Finset (ZMod 42)} {j : ℕ} (hA : CleanBound (forbidden r.2) A j) :
    10 * A.card ≤ 21 * j + 6 * (full A).card := by
  have h := charge_bound_of_cleanBound charge3109 A j (forbidden_translate r.2)
    (retained_vertical3109 hr hs) hA
  rw [charge3109_sizes.1, charge3109_sizes.2] at h
  omega

theorem retained_charge3237 {r : ℕ × List ℕ}
    (hr : r ∈ Swap42Certificate.assignments) (hs : r.1 = 3237)
    {A : Finset (ZMod 42)} {j : ℕ} (hA : CleanBound (forbidden r.2) A j) :
    10 * A.card ≤ 21 * j + 6 * (full A).card := by
  have h := charge_bound_of_cleanBound charge3237 A j (forbidden_translate r.2)
    (retained_vertical3237 hr hs) hA
  rw [charge3237_sizes.1, charge3237_sizes.2] at h
  omega

end ClassicalSchur.RetainedCharge42
