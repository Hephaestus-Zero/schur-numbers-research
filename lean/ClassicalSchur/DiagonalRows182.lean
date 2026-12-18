import ClassicalSchur.ExclusivePalette182

/-!
# Specializing triangular lift rows in the 182-cycle

Task 63 of `docs/classical-schur-s6/universal-obstruction.md` in the main
Schur numbers repository. The tests follow the signed column orders in
`docs/audits/s6-early-witness-2026-12-17/diagonal182.md`.
-/

namespace ClassicalSchur.DiagonalRows182

private abbrev Test := ℕ × ℕ × ℕ

-- A row test uses the three special sites followed by the six row coordinates.
private def rowTests : List Test :=
  [(0, 0, 1), (0, 1, 2), (0, 3, 4), (0, 4, 5), (0, 7, 6), (0, 8, 7),
    (1, 3, 5), (1, 8, 6), (3, 6, 2), (3, 7, 1), (3, 8, 0), (4, 7, 2),
    (4, 8, 1), (5, 8, 2)]

-- Three consecutive blocks of six coordinates encode the two short gaps and their sum.
private def triangleTests : List Test :=
  [(0, 6, 12), (0, 7, 13), (0, 8, 14), (0, 15, 9), (0, 16, 10), (0, 17, 11),
    (1, 6, 13), (1, 7, 14), (1, 16, 9), (1, 17, 10), (2, 6, 14), (2, 17, 9),
    (4, 11, 15), (4, 12, 8), (5, 10, 15), (5, 11, 16), (5, 12, 7), (5, 13, 8),
    (6, 15, 3), (6, 16, 4), (6, 17, 5), (7, 16, 3), (7, 17, 4), (8, 17, 3),
    (10, 12, 2), (11, 12, 1), (11, 13, 2)]

/-- A row is encoded in base three, beginning with the least significant digit. -/
def colour (row i : ℕ) : ℕ := row / 3 ^ i % 3

/-- Every assignment of three colours to six coordinates has a row code. -/
theorem exists_row_code (c : ℕ → Fin 3) :
    ∃ u : Fin 729, ∀ i < 6, colour u i = (c i).val := by
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h2 := (c 2).isLt
  have h3 := (c 3).isLt
  have h4 := (c 4).isLt
  have h5 := (c 5).isLt
  let u := (c 0).val + 3 * (c 1).val + 9 * (c 2).val + 27 * (c 3).val +
    81 * (c 4).val + 243 * (c 5).val
  refine ⟨⟨u, by dsimp [u]; omega⟩, ?_⟩
  intro i hi
  interval_cases i <;> norm_num [colour, u] <;> omega

private def rowColour (a row i : ℕ) : ℕ :=
  if i = 0 then a else if i = 1 then 1 - a else if i = 2 then 0 else colour row (i - 3)

private def triangleColour (u v z i : ℕ) : ℕ :=
  if i < 6 then colour u i else if i < 12 then colour v (i - 6) else colour z (i - 12)

private def avoids (col : ℕ → ℕ) (xs : List Test) : Bool :=
  xs.all fun (x, y, z) => !(col x == col y && col y == col z)

/-- The within-column tests with the special colour at 182 encoded by `a`. -/
def validRow (a u : ℕ) : Bool := avoids (rowColour a u) rowTests

/-- The cross-column tests on the rows of two short gaps and their sum. -/
def validTriangle (u v z : ℕ) : Bool := avoids (triangleColour u v z) triangleTests

/-- The six ordinary sites above a positive gap, in row coordinate order. -/
def lift (d i : ℕ) : ℕ :=
  if i < 3 then d + 182 * i else 546 - (d + 182 * (i - 3))

/-- Row coordinates cover both signs, including when they coincide at 91. -/
theorem lift_mem_palette {w : ℕ → Fin 6} {K : Finset (Fin 6)} {d i : ℕ}
    (hd : 0 < d) (hd' : d < 182) (hi : i < 6)
    (hp : Translated182.LiftPalette w (Translated182.residue d) K) : w (lift d i) ∈ K := by
  apply hp
  · unfold lift
    split <;> omega
  · unfold lift
    split <;> omega
  · unfold lift
    split
    · left
      apply Fin.ext
      change (d + 182 * i) % 182 = d % 182
      omega
    · right
      apply Fin.ext
      have h0 : Translated182.residue d ≠ 0 := by
        intro he
        have hv := congrArg Fin.val he
        change d % 182 = 0 at hv
        omega
      rw [Fin.val_neg, ite_eq_right h0]
      change (546 - (d + 182 * (i - 3))) % 182 = 182 - d % 182
      omega

private def rowSite (d i : ℕ) : ℕ :=
  if i = 0 then 182 else if i = 1 then 364 else if i = 2 then 546 else lift d (i - 3)

private def triangleSite (p q i : ℕ) : ℕ :=
  if i < 6 then lift p i else if i < 12 then lift q (i - 6) else lift (p + q) (i - 12)

private theorem rowTest_sound (d : ℕ) (hd : 0 < d) (hd' : d < 182)
    (t : Test) (ht : t ∈ rowTests) :
    0 < rowSite d t.1 ∧ 0 < rowSite d t.2.1 ∧
      rowSite d t.1 + rowSite d t.2.1 = rowSite d t.2.2 ∧ rowSite d t.2.2 ≤ 546 := by
  simp only [rowTests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rowSite, lift]
  all_goals omega

private theorem triangleTest_sound (p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : p + q < 182) (t : Test) (ht : t ∈ triangleTests) :
    0 < triangleSite p q t.1 ∧ 0 < triangleSite p q t.2.1 ∧
      triangleSite p q t.1 + triangleSite p q t.2.1 = triangleSite p q t.2.2 ∧
      triangleSite p q t.2.2 ≤ 546 := by
  simp only [triangleTests, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [triangleSite, lift]
  all_goals omega

private theorem avoids_of_sums {w : ℕ → Fin 6} (hw : MixedPairCore.Proper 546 w)
    {site col : ℕ → ℕ} {tests : List Test} {n : ℕ} (decode : ℕ → Fin 6)
    (hColour : ∀ i < n, w (site i) = decode (col i))
    (hBounds : ∀ t ∈ tests, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n)
    (hSum : ∀ t ∈ tests, 0 < site t.1 ∧ 0 < site t.2.1 ∧
      site t.1 + site t.2.1 = site t.2.2 ∧ site t.2.2 ≤ 546) :
    avoids col tests = true := by
  apply List.all_eq_true.mpr
  intro t ht
  obtain ⟨hx, hy, hz⟩ := hBounds t ht
  obtain ⟨hpx, hpy, he, hpz⟩ := hSum t ht
  have hn : ¬ (col t.1 = col t.2.1 ∧ col t.2.1 = col t.2.2) := by
    rintro ⟨hab, hbc⟩
    refine hw _ _ hpx hpy (he.le.trans hpz) ⟨?_, ?_⟩
    · rw [hColour _ hx, hColour _ hy, hab]
    · rw [he, hColour _ hy, hColour _ hz, hbc]
  change (!(col t.1 == col t.2.1 && col t.2.1 == col t.2.2)) = true
  by_cases hxy : col t.1 = col t.2.1
  · have hyz : col t.2.1 ≠ col t.2.2 := fun h => hn ⟨hxy, h⟩
    simp [hxy, hyz]
  · simp [hxy]

private theorem rowBounds (t : Test) (ht : t ∈ rowTests) :
    t.1 < 9 ∧ t.2.1 < 9 ∧ t.2.2 < 9 := by
  have h : rowTests.all (fun (x, y, z) => decide (x < 9 ∧ y < 9 ∧ z < 9)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

private theorem triangleBounds (t : Test) (ht : t ∈ triangleTests) :
    t.1 < 18 ∧ t.2.1 < 18 ∧ t.2.2 < 18 := by
  have h : triangleTests.all (fun (x, y, z) => decide (x < 18 ∧ y < 18 ∧ z < 18)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

/-- Specialize the row constraints to the ordinary lifts of any gap below 182. -/
theorem row_of_proper {w : ℕ → Fin 6} (hw : MixedPairCore.Proper 546 w)
    {a u d : ℕ} (hd : 0 < d) (hd' : d < 182) (decode : ℕ → Fin 6)
    (ha : w 182 = decode a) (hb : w 364 = decode (1 - a)) (hL : w 546 = decode 0)
    (hColour : ∀ i < 6, w (lift d i) = decode (colour u i)) : validRow a u = true := by
  refine avoids_of_sums hw decode ?_ rowBounds (rowTest_sound d hd hd')
  intro i hi
  by_cases h0 : i = 0
  · simpa [h0, rowSite, rowColour] using ha
  by_cases h1 : i = 1
  · simpa [h1, rowSite, rowColour] using hb
  by_cases h2 : i = 2
  · simpa [h2, rowSite, rowColour] using hL
  simpa [rowSite, rowColour, h0, h1, h2] using hColour (i - 3) (by omega)

/-- Both triangles specialize whenever the two short gaps are positive and
their ordinary sum is below 182. -/
theorem triangle_of_proper {w : ℕ → Fin 6} (hw : MixedPairCore.Proper 546 w)
    {u v z p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p + q < 182)
    (decode : ℕ → Fin 6)
    (hu : ∀ i < 6, w (lift p i) = decode (colour u i))
    (hv : ∀ i < 6, w (lift q i) = decode (colour v i))
    (hz : ∀ i < 6, w (lift (p + q) i) = decode (colour z i)) :
    validTriangle u v z = true := by
  refine avoids_of_sums hw decode ?_ triangleBounds (triangleTest_sound p q hp hq hpq)
  intro i hi
  by_cases h6 : i < 6
  · simpa [triangleSite, triangleColour, h6] using hu i h6
  by_cases h12 : i < 12
  · simpa [triangleSite, triangleColour, h6, h12] using hv (i - 6) (by omega)
  simpa [triangleSite, triangleColour, h6, h12] using hz (i - 12) (by omega)

/-- The sum and difference triangles use the same rows at the two side
gaps. The upper bound includes the antipodal side at 91. -/
theorem diagonal_triangles_of_proper {w : ℕ → Fin 6} (hw : MixedPairCore.Proper 546 w)
    {u v s t d f : ℕ} (hd : 0 < d) (hdf : d < f) (hf : f ≤ 91)
    (decode : ℕ → Fin 6)
    (hu : ∀ i < 6, w (lift d i) = decode (colour u i))
    (hv : ∀ i < 6, w (lift f i) = decode (colour v i))
    (hs : ∀ i < 6, w (lift (d + f) i) = decode (colour s i))
    (ht : ∀ i < 6, w (lift (f - d) i) = decode (colour t i)) :
    validTriangle u v s = true ∧ validTriangle u t v = true := by
  refine ⟨triangle_of_proper hw hd (by omega) (by omega) decode hu hv hs, ?_⟩
  refine triangle_of_proper hw hd (by omega : 0 < f - d) (by omega) decode hu ht ?_
  simpa only [show d + (f - d) = f by omega] using hv

end ClassicalSchur.DiagonalRows182
