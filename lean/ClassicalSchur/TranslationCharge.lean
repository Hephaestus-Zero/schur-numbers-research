import Mathlib

/-!
Indexed translation counting with a per-translate deletion charge.
The hypotheses separate finite incidence coverage from the geometry of
the particular group action and the clean-set bound.
-/

namespace ClassicalSchur.TranslationCharge

open scoped BigOperators

/-- An indexed incidence count with a variable charge. The local hypothesis
is stated with addition, so no assumption on natural subtraction is hidden. -/
theorem indexed_charge_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (charge : α → ℕ) (r j : ℕ)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = r)
    (hoverlap : ∀ t ∈ translations, (sites ∩ marks t).card ≤ j + charge t) :
    r * sites.card ≤ translations.card * j + ∑ t ∈ translations, charge t := by
  classical
  have hcount :
      (∑ t ∈ translations, (sites ∩ marks t).card) = sites.card * r := by
    have hi : ∀ t, (sites ∩ marks t).card =
        ∑ x ∈ sites, if x ∈ marks t then 1 else 0 := by
      intro t
      rw [← Finset.sum_filter]
      have hs : sites.filter (fun x => x ∈ marks t) = sites ∩ marks t := by
        ext x
        simp
      rw [hs]
      simp
    simp_rw [hi]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _x ∈ sites, r := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter]
        simpa using hcover x hx
      _ = sites.card * r := by simp
  have hb := Finset.sum_le_sum hoverlap
  simpa [hcount, Finset.sum_add_distrib, Nat.mul_comm] using hb

/-- If each pair of full columns is aligned by exactly `k` indexed
translations, the total number of aligned pairs is `k` times their product.
The caller must connect aligned pairs to full columns of the intersection. -/
theorem alignment_count {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (translations : Finset α) (pcols : Finset β) (acols : Finset γ)
    (aligned : α → β → γ → Prop) [∀ t p a, Decidable (aligned t p a)]
    (k : ℕ)
    (halign : ∀ p ∈ pcols, ∀ a ∈ acols,
      (translations.filter fun t => aligned t p a).card = k) :
    (∑ t ∈ translations, ∑ p ∈ pcols, ∑ a ∈ acols,
      if aligned t p a then 1 else 0) = k * pcols.card * acols.card := by
  classical
  calc
    _ = ∑ p ∈ pcols, ∑ a ∈ acols, ∑ t ∈ translations,
        if aligned t p a then 1 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = ∑ _p ∈ pcols, ∑ _a ∈ acols, k := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_filter]
      simpa using halign p hp a ha
    _ = k * pcols.card * acols.card := by simp [Nat.mul_comm, Nat.mul_left_comm]

/-- Translation charge bound. The `k = 3` instance applies when each pair
of full columns aligns at exactly three shifts. `hcharge` must identify the
deletion count with the number of aligned column pairs for each shift. -/
theorem translation_charge_bound {α β γ δ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (pcols : Finset γ) (acols : Finset δ)
    (aligned : α → γ → δ → Prop) [∀ t p a, Decidable (aligned t p a)]
    (charge : α → ℕ) (r j k : ℕ)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = r)
    (hcharge : ∀ t ∈ translations, charge t = ∑ p ∈ pcols, ∑ a ∈ acols,
      if aligned t p a then 1 else 0)
    (halign : ∀ p ∈ pcols, ∀ a ∈ acols,
      (translations.filter fun t => aligned t p a).card = k)
    (hsub : ∀ t ∈ translations, charge t ≤ (sites ∩ marks t).card)
    (hclean : ∀ t ∈ translations, (sites ∩ marks t).card - charge t ≤ j) :
    r * sites.card ≤ translations.card * j + k * pcols.card * acols.card := by
  have hoverlap : ∀ t ∈ translations, (sites ∩ marks t).card ≤ j + charge t := by
    intro t ht
    have := hsub t ht
    have := hclean t ht
    omega
  have hb := indexed_charge_bound translations sites marks charge r j hcover hoverlap
  have hc : (∑ t ∈ translations, charge t) = k * pcols.card * acols.card := by
    calc
      _ = ∑ t ∈ translations, ∑ p ∈ pcols, ∑ a ∈ acols,
          if aligned t p a then 1 else 0 := Finset.sum_congr rfl hcharge
      _ = _ := alignment_count translations pcols acols aligned k halign
  simpa [hc] using hb

/-- For fixed representatives of two cosets, the shifts `a - p + h` for
`h` in an order-three subgroup are distinct. The set of shifts is written
explicitly so the lemma applies to any chosen representatives. -/
theorem three_coset_shifts {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (H : Finset G) (hH : H.card = 3) (p a : G) :
    (Finset.univ.filter fun t : G => t ∈ H.image (fun h => a - p + h)).card = 3 := by
  classical
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.card_image_iff.mpr]
  · exact hH
  · intro x _ y _ hxy
    exact add_left_cancel hxy

/-- If the summed charged bound is attained, every corrected intersection
attains the local cap. The charge cannot exceed the intersection. -/
theorem equality_forces_local {α : Type*} (translations : Finset α)
    (overlap charge : α → ℕ) (j : ℕ)
    (hsub : ∀ t ∈ translations, charge t ≤ overlap t)
    (hclean : ∀ t ∈ translations, overlap t - charge t ≤ j)
    (heq : (∑ t ∈ translations, overlap t) =
      translations.card * j + ∑ t ∈ translations, charge t) :
    ∀ t ∈ translations, overlap t - charge t = j := by
  have hle : ∀ t ∈ translations, overlap t ≤ j + charge t := by
    intro t ht
    have := hsub t ht
    have := hclean t ht
    omega
  have hsum : (∑ t ∈ translations, overlap t) =
      ∑ t ∈ translations, (j + charge t) := by
    simpa [Finset.sum_add_distrib] using heq
  have heach := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  intro t ht
  have := heach t ht
  have := hsub t ht
  omega

/-- The numerical form used by the 78-cycle receipt. -/
theorem charge78_numeric {n f j : ℕ} (h : 42 * n ≤ 78 * j + 3 * 10 * f) :
    7 * n ≤ 13 * j + 5 * f := by omega

/-- The analogous numerical form with 24 marks and 8 full columns. -/
theorem charge42_numeric {n f j : ℕ} (h : 24 * n ≤ 42 * j + 3 * 8 * f) :
    4 * n ≤ 7 * j + 4 * f := by omega

end ClassicalSchur.TranslationCharge
