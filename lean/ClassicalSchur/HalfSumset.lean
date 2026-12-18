import ClassicalSchur.SignedResidue13

/-! A finite-group pigeonhole lemma for the large-row addition rule. -/
namespace ClassicalSchur.HalfSumset

/-- Two subsets whose cardinalities sum to more than the group order cover
the whole group by pairwise sums. The subsets may coincide. -/
theorem exists_add_of_card_sum_gt {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G)
    (h : Fintype.card G < A.card + B.card) (z : G) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  let T := B.image (fun b => z + -b)
  have hinj : Function.Injective (fun b : G => z + -b) := by
    intro x y hxy
    exact neg_injective (add_left_cancel hxy)
  have hcard : T.card = B.card := Finset.card_image_iff.mpr (hinj.injOn)
  obtain ⟨a, ha⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (s := Finset.univ) (t := A) (u := T) (Finset.subset_univ _) (Finset.subset_univ _)
    (by simpa [hcard] using h)
  obtain ⟨haA, haT⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hbB, hab⟩ := Finset.mem_image.mp haT
  refine ⟨a, haA, b, hbB, ?_⟩
  rw [← hab]
  simp [add_assoc]

/-- In particular, any two subsets strictly larger than half the group
have pairwise sums covering every element. -/
theorem exists_add_of_both_gt_half {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (A B : Finset G)
    (hA : Fintype.card G < 2 * A.card) (hB : Fintype.card G < 2 * B.card)
    (z : G) : ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  apply exists_add_of_card_sum_gt A B _ z
  omega

/-- If row addition forbids a sum from appearing in the sum-indexed row,
two large rows force that target row to be empty. -/
theorem target_row_empty_of_large {G I : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [Add I] (rows : I → Finset G)
    (hforbid : ∀ i j, ∀ x ∈ rows i, ∀ y ∈ rows j, x + y ∉ rows (i + j))
    {i j : I} (hi : Fintype.card G < 2 * (rows i).card)
    (hj : Fintype.card G < 2 * (rows j).card) : rows (i + j) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_add_of_both_gt_half (rows i) (rows j) hi hj z
  exact hforbid i j x hx y hy (hxy ▸ hz)

/-- For signed large rows, the row-addition rule forces every nonzero
representative in their sumset to have an empty row. -/
theorem forced_signed_rows_empty {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (rows : Fin 13 → Finset G) (large : Finset (Fin 6))
    (hforbid : ∀ i j, ∀ x ∈ rows i, ∀ y ∈ rows j, x + y ∉ rows (i + j))
    (hlarge : ∀ r ∈ SignedResidue13.signed large,
      Fintype.card G < 2 * (rows r).card) :
    ∀ i ∈ SignedResidue13.forced large, rows (SignedResidue13.positive i) = ∅ := by
  intro i hi
  simp only [SignedResidue13.forced, Finset.mem_filter, Finset.mem_univ,
    true_and, SignedResidue13.sums, Finset.mem_biUnion, Finset.mem_image] at hi
  obtain ⟨a, ha, b, hb, hab⟩ := hi
  have h := target_row_empty_of_large rows hforbid (hlarge a ha) (hlarge b hb)
  simpa [hab] using h

/-- Under row addition, signed large rows are disjoint from their sumset. -/
theorem signed_large_disjoint_sums {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (rows : Fin 13 → Finset G) (large : Finset (Fin 6))
    (hforbid : ∀ i j, ∀ x ∈ rows i, ∀ y ∈ rows j, x + y ∉ rows (i + j))
    (hlarge : ∀ r ∈ SignedResidue13.signed large,
      Fintype.card G < 2 * (rows r).card) :
    Disjoint (SignedResidue13.signed large) (SignedResidue13.sums large) := by
  apply Finset.disjoint_left.mpr
  intro r hr hs
  simp only [SignedResidue13.sums, Finset.mem_biUnion, Finset.mem_image] at hs
  obtain ⟨a, ha, b, hb, hab⟩ := hs
  have h := target_row_empty_of_large rows hforbid (hlarge a ha) (hlarge b hb)
  have hbig := hlarge r hr
  rw [← hab, h] at hbig
  simp at hbig

/-- The empty-row bound from the finite signed-residue check follows from
the row-addition rule and the large-row hypotheses. -/
theorem signed_large_empty_rows {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] (rows : Fin 13 → Finset G) (large empty : Finset (Fin 6))
    (hn : large.Nonempty)
    (hforbid : ∀ i j, ∀ x ∈ rows i, ∀ y ∈ rows j, x + y ∉ rows (i + j))
    (hlarge : ∀ r ∈ SignedResidue13.signed large,
      Fintype.card G < 2 * (rows r).card)
    (hempty : ∀ i, rows (SignedResidue13.positive i) = ∅ → i ∈ empty) :
    large.card ≤ 2 ∧ 2 * large.card - 1 ≤ empty.card := by
  apply SignedResidue13.empty_rows_bound large empty hn
    (signed_large_disjoint_sums rows large hforbid hlarge)
  intro i hi
  exact hempty i (forced_signed_rows_empty rows large hforbid hlarge i hi)

end ClassicalSchur.HalfSumset
