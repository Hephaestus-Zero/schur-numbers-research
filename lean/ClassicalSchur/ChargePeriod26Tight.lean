import ClassicalSchur.TranslationChargeMasks

/-! Counting full columns in a period-26 subset of the 78-cycle. -/
namespace ClassicalSchur.ChargePeriod26Tight

open ClassicalSchur.TranslationChargeMasks

/-- Periodicity fills exactly the three sites above every occupied column. -/
theorem period26_card (A : Finset ℕ) (hA : A ⊆ Finset.range 78)
    (hp : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A) :
    A.card = 3 * (fullColumns A).card := by
  classical
  have h01 : ∀ i < 26, i+26 ∈ A ↔ i ∈ A := by
    intro i hi
    simpa [Nat.mod_eq_of_lt (show i + 26 < 78 by omega),
      Nat.mod_eq_of_lt (show i < 78 by omega)] using hp i
  have h02 : ∀ i < 26, i+52 ∈ A ↔ i ∈ A := by
    intro i hi
    have h := hp (i+26)
    simp only [Nat.mod_eq_of_lt (show i+26+26 < 78 by omega),
      Nat.mod_eq_of_lt (show i+26 < 78 by omega)] at h
    have := h01 i hi
    convert h.trans this using 1
  let B := (Finset.range 26).filter (fun i => i ∈ A)
  have hB : fullColumns A = B := by
    ext i
    simp only [fullColumns, B, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h, _, _⟩; exact ⟨hi, h⟩
    · rintro ⟨hi, h⟩; exact ⟨hi, h, (h01 i hi).mpr h, (h02 i hi).mpr h⟩
  have hBlt : ∀ i ∈ B, i < 26 := by
    intro i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hpart : A = B ∪ B.image (fun i => i+26) ∪ B.image (fun i => i+52) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      have hx78 : x < 78 := Finset.mem_range.mp (hA hx)
      by_cases h0 : x < 26
      · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h0, hx⟩))
      · by_cases h1 : x < 52
        · have hi : x-26 < 26 := by omega
          have he : x-26+26 = x := by omega
          have ha : x-26 ∈ A := (h01 (x-26) hi).mp (he ▸ hx)
          exact Or.inl (Or.inr ⟨x-26, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ha⟩, he⟩)
        · have hi : x-52 < 26 := by omega
          have he : x-52+52 = x := by omega
          have ha : x-52 ∈ A := (h02 (x-52) hi).mp (he ▸ hx)
          exact Or.inr ⟨x-52, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ha⟩, he⟩
    · rintro ((hb | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
      · exact (Finset.mem_filter.mp hb).2
      · exact (h01 i (hBlt i hi)).mpr (Finset.mem_filter.mp hi).2
      · exact (h02 i (hBlt i hi)).mpr (Finset.mem_filter.mp hi).2
  have hd1 : Disjoint B (B.image fun i => i+26) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    have := hBlt _ hx
    omega
  have hd2 : Disjoint (B ∪ B.image (fun i => i+26)) (B.image fun i => i+52) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_union.mp hx with hx | hx
    · have := hBlt _ hx; omega
    · obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hx
      have := hBlt k hk
      omega
  rw [hB, hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),
      Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
  omega

/-- A nonempty, tight period-26 row of at most 39 sites has 39 sites,
13 full columns and clean budget 16. -/
theorem tight_period26_classification (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78) (hne : A.Nonempty) (hsize : A.card ≤ 39)
    (hp : ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (htight : 7*A.card = 13*j + 5*(fullColumns A).card) :
    A.card = 39 ∧ (fullColumns A).card = 13 ∧ j = 16 := by
  have hc := period26_card A hA hp
  have hn := Finset.card_pos.mpr hne
  omega

end ClassicalSchur.ChargePeriod26Tight
