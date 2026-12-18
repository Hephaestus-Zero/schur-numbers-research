import Mathlib

/-! A half-sized set on a 26-cycle cannot be disjoint from an even
translate. This is the period-26 obstruction used in the charge argument.
No claim is made for smaller periodic sets. -/
namespace ClassicalSchur.ChargeEvenPeriod

/-- Any even element of the 26-cycle is killed by multiplication by 13. -/
theorem even_thirteen (d : Fin 26) (heven : d.val % 2 = 0) :
    (13 : ℕ) • d = 0 := by
  fin_cases d <;> first | decide | (exfalso; norm_num at heven)

/-- If a 13-element subset avoids its translate, the translate swaps the
set with its complement. -/
theorem half_disjoint_swaps (A : Finset (Fin 26)) (d : Fin 26)
    (hcard : A.card = 13)
    (havoid : ∀ x ∈ A, x + d ∉ A) :
    ∀ x, x + d ∈ A ↔ x ∉ A := by
  classical
  let B := A.image (fun x => x + d)
  have hb : B.card = 13 := by
    change (A.image fun x => x + d).card = 13
    rw [Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h), hcard]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
    exact havoid y hy hx
  have hu : A ∪ B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hd, hcard, hb]
    decide
  intro x
  constructor
  · intro hx hxa
    exact havoid x hxa hx
  · intro hx
    have hcover : x + d ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hcover with h | h
    · exact h
    · obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
      have : y = x := add_right_cancel hxy
      exact False.elim (hx (this ▸ hy))

/-- An even shift has odd order dividing 13, so cannot swap a set and its
complement. -/
theorem even_shift_cannot_swap (A : Finset (Fin 26)) (d : Fin 26)
    (heven : d.val % 2 = 0)
    (hswap : ∀ x, x + d ∈ A ↔ x ∉ A) : False := by
  classical
  have htwo : ∀ x, x + (2 : ℕ) • d ∈ A ↔ x ∈ A := by
    intro x
    have h₁ := hswap x
    have h₂ := hswap (x + d)
    simp only [two_nsmul, ← add_assoc] at h₂ ⊢
    tauto
  have hiter : ∀ k : ℕ, ∀ x, x + k • ((2 : ℕ) • d) ∈ A ↔ x ∈ A := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [succ_nsmul, ← add_assoc, htwo, ih]
  have ht := hiter 6 0
  have h13 := even_thirteen d heven
  have hsum : (0 : Fin 26) + 6 • ((2 : ℕ) • d) + d = 0 := by
    have : (6 : ℕ) • ((2 : ℕ) • d) + d = (13 : ℕ) • d := by
      simp only [smul_smul]
      norm_num
      abel
    simpa using this.trans h13
  have hsw := hswap ((0 : Fin 26) + 6 • ((2 : ℕ) • d))
  rw [hsum] at hsw
  tauto

/-- A half-sized set on the 26-cycle meets every even translate. -/
theorem half_meets_even_translate (A : Finset (Fin 26)) (d : Fin 26)
    (hcard : A.card = 13) (heven : d.val % 2 = 0) :
    ∃ x ∈ A, x + d ∈ A := by
  classical
  by_contra hn
  push Not at hn
  exact even_shift_cannot_swap A d heven (half_disjoint_swaps A d hcard hn)

/-- Avoiding an even translate leaves at most 12 of the 26 positions. -/
theorem avoiding_even_translate_card_le_twelve (A : Finset (Fin 26)) (d : Fin 26)
    (heven : d.val % 2 = 0) (havoid : ∀ x ∈ A, x + d ∉ A) : A.card ≤ 12 := by
  classical
  have hd : Disjoint A (A.image fun x => x + d) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hxB
    exact havoid y hy hx
  have hc := Finset.card_le_univ (A ∪ A.image fun x => x + d)
  rw [Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)] at hc
  simp only [Fintype.card_fin] at hc
  by_contra hn
  have hcard : A.card = 13 := by omega
  obtain ⟨x, hx, hxd⟩ := half_meets_even_translate A d hcard heven
  exact havoid x hx hxd

end ClassicalSchur.ChargeEvenPeriod
