import Mathlib

/-!
Conditional counting lemmas for the 48-mark argument in
`docs/audits/s6-early-witness-2026-12-17/seven-columns.md` in the main
Schur numbers repository. These lemmas do not establish the mark checks,
the Ramsey hypothesis, or the column inequalities.
-/

namespace ClassicalSchur.SevenColumnCounting

open scoped BigOperators

/-- Double-count an indexed family of marks. Indexing the family rather than
    taking a set of translates also covers periodic masks with repeated
    translates. -/
theorem indexed_incidence_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (r j : ℕ)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = r)
    (hoverlap : ∀ t ∈ translations, (sites ∩ marks t).card ≤ j) :
    r * sites.card ≤ translations.card * j := by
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
  have hbound : (∑ t ∈ translations, (sites ∩ marks t).card) ≤
      ∑ _t ∈ translations, j := Finset.sum_le_sum hoverlap
  simpa [hcount, Nat.mul_comm] using hbound

/-- The count for 48 marks and 78 translations with intersection at most 59. -/
theorem marks48_bound {m : ℕ} (h : 48 * m ≤ 78 * 59) : m ≤ 95 := by omega

/-- The weaker four-colour Ramsey input gives a 61-site intersection cap. -/
theorem marks48_bound_62 {m : ℕ} (h : 48 * m ≤ 78 * 61) : m ≤ 99 := by omega

/-- A family of 78 indexed translations that covers each site 48 times
    and meets the chosen sites at most 59 times per translate has at most
    95 chosen sites. -/
theorem marks48_translate_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (hcount : translations.card = 78)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = 48)
    (hoverlap : ∀ t ∈ translations, (sites ∩ marks t).card ≤ 59) :
    sites.card ≤ 95 := by
  apply marks48_bound
  simpa [hcount] using indexed_incidence_bound translations sites marks 48 59 hcover hoverlap

/-- The translation estimate with an intersection cap of 61. -/
theorem marks48_translate_bound_62 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (hcount : translations.card = 78)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = 48)
    (hoverlap : ∀ t ∈ translations, (sites ∩ marks t).card ≤ 61) :
    sites.card ≤ 99 := by
  apply marks48_bound_62
  simpa [hcount] using indexed_incidence_bound translations sites marks 48 61 hcover hoverlap

/-- Numeric conclusion from the four reduced colour counts and the column
    budget. The natural subtractions are safe without extra side conditions:
    each `m` is at most `(m - f) + f`. -/
theorem matched_sites_bound
    (mC m₁ m₂ m₃ me fC f₁ f₂ f₃ : ℕ)
    (hC : mC - fC ≤ 59)
    (h₁ : m₁ - f₁ ≤ 95) (h₂ : m₂ - f₂ ≤ 95) (h₃ : m₃ - f₃ ≤ 95)
    (hcolumns : me + (fC + f₁ + f₂ + f₃) ≤ 182) :
    mC + m₁ + m₂ + m₃ + me ≤ 526 := by omega

/-- In particular, those conditional bounds cannot coexist with 537 matched
    sites. -/
theorem no_537_matched_sites
    (mC m₁ m₂ m₃ me fC f₁ f₂ f₃ : ℕ)
    (hC : mC - fC ≤ 59)
    (h₁ : m₁ - f₁ ≤ 95) (h₂ : m₂ - f₂ ≤ 95) (h₃ : m₃ - f₃ ≤ 95)
    (hcolumns : me + (fC + f₁ + f₂ + f₃) ≤ 182)
    (hmatched : 537 ≤ mC + m₁ + m₂ + m₃ + me) : False := by
  have h := matched_sites_bound mC m₁ m₂ m₃ me fC f₁ f₂ f₃ hC h₁ h₂ h₃ hcolumns
  omega

/-- Parity refinement: at most one of four odd upper bounds can be attained
    when at most one reduced count is odd. -/
theorem reduced_counts_bound_62
    (a b c d : ℕ) (ha : a ≤ 61) (hb : b ≤ 99) (hc : c ≤ 99) (hd : d ≤ 99)
    (hpar : a % 2 + b % 2 + c % 2 + d % 2 ≤ 1) :
    a + b + c + d ≤ 355 := by
  have ha' : a ≤ 60 + a % 2 := by omega
  have hb' : b ≤ 98 + b % 2 := by omega
  have hc' : c ≤ 98 + c % 2 := by omega
  have hd' : d ≤ 98 + d % 2 := by omega
  omega

/-- Conditional arithmetic for the parity-refined 62-bound lane. -/
theorem matched_sites_bound_62
    (mC m₁ m₂ m₃ me fC f₁ f₂ f₃ : ℕ)
    (hC : mC - fC ≤ 61)
    (h₁ : m₁ - f₁ ≤ 99) (h₂ : m₂ - f₂ ≤ 99) (h₃ : m₃ - f₃ ≤ 99)
    (hcolumns : me + (fC + f₁ + f₂ + f₃) ≤ 181)
    (hpar : (mC - fC) % 2 + (m₁ - f₁) % 2 +
      (m₂ - f₂) % 2 + (m₃ - f₃) % 2 ≤ 1) :
    mC + m₁ + m₂ + m₃ + me ≤ 536 := by
  have h := reduced_counts_bound_62 (mC - fC) (m₁ - f₁) (m₂ - f₂) (m₃ - f₃)
    hC h₁ h₂ h₃ hpar
  clear hpar hC h₁ h₂ h₃
  omega

end ClassicalSchur.SevenColumnCounting
