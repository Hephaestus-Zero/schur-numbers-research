import ClassicalSchur.Ramsey

/-! Ordinary translated patterns and difference-coloured complete graphs. -/

namespace ClassicalSchur.OrdinaryShift

/-- Every prescribed colour is absent from an edge between matched starts. -/
theorem edge_avoids {n : ℕ} {c : ℕ → ℕ}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    {x y : ℕ} (hxy : x < y) {t : ℤ} {q : ℕ}
    (hxrange : 1 ≤ (x : ℤ) + t ∧ (x : ℤ) + t ≤ n)
    (hyrange : 1 ≤ (y : ℤ) + t ∧ (y : ℤ) + t ≤ n)
    (hx : c (((x : ℤ) + t).toNat) = q)
    (hy : c (((y : ℤ) + t).toNat) = q) : c (y-x) ≠ q := by
  have hs : (y-x) + ((x : ℤ) + t).toNat = ((y : ℤ) + t).toNat := by omega
  intro he
  apply proper (y-x) (((x : ℤ) + t).toNat) (by omega) (by omega) (by omega)
  exact ⟨he.trans hx.symm, by simpa [hs] using hx.trans hy.symm⟩

/-- Matching the prescribed colours leaves a triangle-free edge colouring
using the remaining colours. Starts are natural, and offsets may be integers. -/
theorem card_lt_ramsey {n k R : ℕ} {c : ℕ → ℕ} {V K P : Finset ℕ}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (colour_range : ∀ a, 1 ≤ a → a ≤ n → c a ∈ K)
    (edge_range : ∀ x ∈ V, ∀ y ∈ V, x < y → y-x ≤ n)
    (prescribed : P ⊆ K)
    (matched : ∀ q ∈ P, ∃ t : ℤ, ∀ x ∈ V,
      (1 ≤ (x : ℤ) + t ∧ (x : ℤ) + t ≤ n) ∧
      c (((x : ℤ) + t).toNat) = q)
    (hR : TriangleRamsey k R) (hcard : K.card - P.card ≤ k) : V.card < R := by
  classical
  by_contra h
  have hV : R ≤ V.card := by omega
  have hedge : ∀ x ∈ V, ∀ y ∈ V, x < y → c (y-x) ∈ K \ P := by
    intro x hx y hy hxy
    apply Finset.mem_sdiff.mpr
    refine ⟨colour_range (y-x) (by omega) (edge_range x hx y hy hxy), ?_⟩
    intro hq
    obtain ⟨t, ht⟩ := matched (c (y-x)) hq
    exact edge_avoids proper hxy (ht x hx).1 (ht y hy).1 (ht x hx).2 (ht y hy).2 rfl
  have hc : (K \ P).card ≤ k := by rw [Finset.card_sdiff_of_subset prescribed]; exact hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ := hR V (K \ P) (fun x y => c (y-x)) hc hV hedge
  have hs : (y-x) + (z-y) = z-x := by omega
  exact proper (y-x) (z-y) (by omega) (by omega) (by have := edge_range x hx z hz (by omega); omega)
    ⟨h1, by simpa [hs] using h1.symm.trans h2⟩

/-- With a prescribed colour, the common shift itself bounds every edge. -/
theorem card_lt_ramsey_of_nonempty {n k R : ℕ} {c : ℕ → ℕ} {V K P : Finset ℕ}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (colour_range : ∀ a, 1 ≤ a → a ≤ n → c a ∈ K)
    (prescribed : P ⊆ K) (hne : P.Nonempty)
    (matched : ∀ q ∈ P, ∃ t : ℤ, ∀ x ∈ V,
      (1 ≤ (x : ℤ) + t ∧ (x : ℤ) + t ≤ n) ∧
      c (((x : ℤ) + t).toNat) = q)
    (hR : TriangleRamsey k R) (hcard : K.card - P.card ≤ k) : V.card < R := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨t, ht⟩ := matched q hq
  have edge_range : ∀ x ∈ V, ∀ y ∈ V, x < y → y-x ≤ n := by
    intro x hx y hy hxy
    have hx' := (ht x hx).1
    have hy' := (ht y hy).1
    omega
  exact card_lt_ramsey proper colour_range edge_range prescribed matched hR hcard

/-- Integer starts may be translated into the colouring interval using any matched colour. -/
theorem card_lt_ramsey_int_of_nonempty {n k R : ℕ} {c : ℕ → ℕ} {V : Finset ℤ}
    {K P : Finset ℕ}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (colour_range : ∀ a, 1 ≤ a → a ≤ n → c a ∈ K)
    (prescribed : P ⊆ K) (hne : P.Nonempty)
    (matched : ∀ q ∈ P, ∃ t : ℤ, ∀ x ∈ V,
      (1 ≤ x + t ∧ x + t ≤ n) ∧ c ((x + t).toNat) = q)
    (hR : TriangleRamsey k R) (hcard : K.card - P.card ≤ k) : V.card < R := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨t₀, ht₀⟩ := matched q hq
  let shift : ℤ → ℕ := fun x => (x + t₀).toNat
  have cast_shift : ∀ x ∈ V, (shift x : ℤ) = x + t₀ := by
    intro x hx
    have hx₀ := (ht₀ x hx).1.1
    exact Int.toNat_of_nonneg (by omega)
  have card_shift : (V.image shift).card = V.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' := cast_shift x hx
    have hy' := cast_shift y hy
    omega
  have matched_shift : ∀ p ∈ P, ∃ t : ℤ, ∀ y ∈ V.image shift,
      (1 ≤ (y : ℤ) + t ∧ (y : ℤ) + t ≤ n) ∧ c (((y : ℤ) + t).toNat) = p := by
    intro p hp
    obtain ⟨t, ht⟩ := matched p hp
    refine ⟨t - t₀, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hy' : (shift x : ℤ) + (t - t₀) = x + t := by rw [cast_shift x hx]; omega
    rw [hy']
    exact ht x hx
  rw [← card_shift]
  exact card_lt_ramsey_of_nonempty proper colour_range prescribed ⟨q, hq⟩ matched_shift hR hcard

/-- If all available colours are prescribed, there is at most one start. -/
theorem card_le_one_of_all {n : ℕ} {c : ℕ → ℕ} {V K : Finset ℕ}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (colour_range : ∀ a, 1 ≤ a → a ≤ n → c a ∈ K)
    (edge_range : ∀ x ∈ V, ∀ y ∈ V, x < y → y-x ≤ n)
    (matched : ∀ q ∈ K, ∃ t : ℤ, ∀ x ∈ V,
      (1 ≤ (x : ℤ) + t ∧ (x : ℤ) + t ≤ n) ∧
      c (((x : ℤ) + t).toNat) = q) : V.card ≤ 1 := by
  have h := card_lt_ramsey proper colour_range edge_range (P := K)
    (Finset.Subset.refl K) matched (triangleRamsey_ramseyBound 0) (by omega)
  simp only [ramseyBound] at h
  omega

/-- Matching every colour from a nonempty palette gives at most one integer start. -/
theorem card_le_one_of_all_int {n : ℕ} {c : ℕ → ℕ} {V : Finset ℤ} {K : Finset ℕ}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (colour_range : ∀ a, 1 ≤ a → a ≤ n → c a ∈ K)
    (hne : K.Nonempty)
    (matched : ∀ q ∈ K, ∃ t : ℤ, ∀ x ∈ V,
      (1 ≤ x + t ∧ x + t ≤ n) ∧ c ((x + t).toNat) = q) : V.card ≤ 1 := by
  have h := card_lt_ramsey_int_of_nonempty proper colour_range (Finset.Subset.refl K) hne matched
    (triangleRamsey_ramseyBound 0) (by omega)
  simp only [ramseyBound] at h
  omega

end ClassicalSchur.OrdinaryShift
