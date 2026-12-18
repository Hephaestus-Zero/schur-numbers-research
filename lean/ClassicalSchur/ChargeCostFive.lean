import ClassicalSchur.ChargeCorrelationBridge

/-!
The arithmetic of the five-unit loss in the 78-cycle translation bound.
The geometry needed to exclude or classify tight periodic sets is explicit;
this module does not claim the retained partitions or clean bounds hold.
-/
namespace ClassicalSchur.ChargeCostFive

open ClassicalSchur.TranslationChargeMasks

/-- The mask-one charge bound is strict if each of the two periodicity
conclusions of tightness is excluded. -/
theorem strict_of_no_periodic (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j +
        ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (h26 : ¬ ∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A)
    (h3 : ¬ ∀ n : ℕ, (n + 3) % 78 ∈ A ↔ n % 78 ∈ A) :
    7 * A.card + 1 ≤ 13 * j + 5 * (fullColumns A).card := by
  have hb := mask1_charge78 A j hA hclean
  have hn : 7 * A.card ≠ 13 * j + 5 * (fullColumns A).card := by
    intro ht
    rcases ClassicalSchur.ChargeCorrelationBridge.tight_forces_periodic A j hA hclean ht with h | h
    · exact h26 h
    · exact h3 h
  omega

/-- If the period-three alternative is impossible and the period-26
alternative needs at least 16 units, then every tight row needs 16 units. -/
theorem tight_budget_of_periodic (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j +
        ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (h26 : (∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A) → 16 ≤ j)
    (h3 : ¬ ∀ n : ℕ, (n + 3) % 78 ∈ A ↔ n % 78 ∈ A)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) :
    16 ≤ j := by
  rcases ClassicalSchur.ChargeCorrelationBridge.tight_forces_periodic A j hA hclean htight with h | h
  · exact h26 h
  · exact False.elim (h3 h)

/-- A colour with an even forbidden distance loses two units, assuming each
nonempty row has a strict charge bound. The row-size, budget, and strictness
hypotheses are independent of the arithmetic proved here. -/
theorem even_colour_loss
    (n₁ n₂ n₃ f₁ f₂ f₃ j₁ j₂ j₃ b : ℕ)
    (hn₁ : n₁ ≤ 39) (hn₂ : n₂ ≤ 39) (hn₃ : n₃ ≤ 39)
    (hbmin : 22 ≤ b) (hbudget : j₁ + j₂ + j₃ ≤ b)
    (h₁ : 7*n₁ ≤ 13*j₁ + 5*f₁)
    (h₂ : 7*n₂ ≤ 13*j₂ + 5*f₂)
    (h₃ : 7*n₃ ≤ 13*j₃ + 5*f₃)
    (hs₁ : 0 < n₁ → 7*n₁ + 1 ≤ 13*j₁ + 5*f₁)
    (hs₂ : 0 < n₂ → 7*n₂ + 1 ≤ 13*j₂ + 5*f₂)
    (hs₃ : 0 < n₃ → 7*n₃ + 1 ≤ 13*j₃ + 5*f₃) :
    7*(n₁+n₂+n₃) + 2 ≤ 13*b + 5*(f₁+f₂+f₃) := by
  have s₁ : n₁ = 0 ∨ 7*n₁ + 1 ≤ 13*j₁ + 5*f₁ := by
    by_cases h : n₁ = 0
    · exact Or.inl h
    · exact Or.inr (hs₁ (by omega))
  have s₂ : n₂ = 0 ∨ 7*n₂ + 1 ≤ 13*j₂ + 5*f₂ := by
    by_cases h : n₂ = 0
    · exact Or.inl h
    · exact Or.inr (hs₂ (by omega))
  have s₃ : n₃ = 0 ∨ 7*n₃ + 1 ≤ 13*j₃ + 5*f₃ := by
    by_cases h : n₃ = 0
    · exact Or.inl h
    · exact Or.inr (hs₃ (by omega))
  rcases s₁ with s₁ | s₁ <;> rcases s₂ with s₂ | s₂ <;>
    rcases s₃ with s₃ | s₃ <;> omega

/-- Any of the three colours loses one unit if a nonempty tight row has
clean budget at least 16. This is used when the 26-periodic tight case is
not ruled out. -/
theorem colour_loss
    (n₁ n₂ n₃ f₁ f₂ f₃ j₁ j₂ j₃ b : ℕ)
    (hn₁ : n₁ ≤ 39) (hn₂ : n₂ ≤ 39) (hn₃ : n₃ ≤ 39)
    (hbmin : 22 ≤ b) (hbmax : b ≤ 27) (hbudget : j₁ + j₂ + j₃ ≤ b)
    (h₁ : 7*n₁ ≤ 13*j₁ + 5*f₁)
    (h₂ : 7*n₂ ≤ 13*j₂ + 5*f₂)
    (h₃ : 7*n₃ ≤ 13*j₃ + 5*f₃)
    (ht₁ : 0 < n₁ → 7*n₁ = 13*j₁ + 5*f₁ → 16 ≤ j₁)
    (ht₂ : 0 < n₂ → 7*n₂ = 13*j₂ + 5*f₂ → 16 ≤ j₂)
    (ht₃ : 0 < n₃ → 7*n₃ = 13*j₃ + 5*f₃ → 16 ≤ j₃) :
    7*(n₁+n₂+n₃) + 1 ≤ 13*b + 5*(f₁+f₂+f₃) := by
  by_contra h
  have e₁ : 7*n₁ = 13*j₁ + 5*f₁ := by omega
  have e₂ : 7*n₂ = 13*j₂ + 5*f₂ := by omega
  have e₃ : 7*n₃ = 13*j₃ + 5*f₃ := by omega
  have t₁ : n₁ = 0 ∨ 16 ≤ j₁ := by
    by_cases h : n₁ = 0
    · exact Or.inl h
    · exact Or.inr (ht₁ (by omega) e₁)
  have t₂ : n₂ = 0 ∨ 16 ≤ j₂ := by
    by_cases h : n₂ = 0
    · exact Or.inl h
    · exact Or.inr (ht₂ (by omega) e₂)
  have t₃ : n₃ = 0 ∨ 16 ≤ j₃ := by
    by_cases h : n₃ = 0
    · exact Or.inl h
    · exact Or.inr (ht₃ (by omega) e₃)
  rcases t₁ with t₁ | t₁ <;> rcases t₂ with t₂ | t₂ <;>
    rcases t₃ with t₃ | t₃ <;> omega

/-- Summing the two strict-colour bounds and the remaining colour's bound
gives the five-unit saving. -/
theorem three_colour_loss
    (n₁ n₂ n₃ f₁ f₂ f₃ b₁ b₂ b₃ : ℕ)
    (h₁ : 7*n₁ + 2 ≤ 13*b₁ + 5*f₁)
    (h₂ : 7*n₂ + 2 ≤ 13*b₂ + 5*f₂)
    (h₃ : 7*n₃ + 1 ≤ 13*b₃ + 5*f₃) :
    7*(n₁+n₂+n₃) + 5 ≤ 13*(b₁+b₂+b₃) + 5*(f₁+f₂+f₃) := by
  omega

end ClassicalSchur.ChargeCostFive
