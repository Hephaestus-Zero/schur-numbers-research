import ClassicalSchur.ChargePeriodThree
import ClassicalSchur.ChargePeriod26Tight
import ClassicalSchur.ChargeCostFive
import ClassicalSchur.ChargeEvenPeriod
import ClassicalSchur.ChargePeriod26Projection

/-! Consequences of the tight-row periodic alternatives. The step-33
clean-subset cap is an explicit hypothesis, not yet a colouring theorem. -/
namespace ClassicalSchur.ChargePeriodStrict

open ClassicalSchur.TranslationChargeMasks

/-- Every nonempty tight row has budget 16: the period-three case is
ruled out by its clean witness and the period-26 case has budget exactly 16. -/
theorem tight_row_budget_sixteen (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78) (hne : A.Nonempty) (hsize : A.card ≤ 39)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j +
        ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (hcap : (∀ n : ℕ, (n + 3) % 78 ∈ A ↔ n % 78 ∈ A) →
      ∀ w ⊆ A, ClassicalSchur.ChargePeriodThree.StepClean w → w.card ≤ j)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) :
    j = 16 := by
  rcases ClassicalSchur.ChargeCorrelationBridge.tight_forces_periodic A j hA hclean htight with h26 | h3
  · exact (ClassicalSchur.ChargePeriod26Tight.tight_period26_classification A j hA hne hsize h26 htight).2.2
  · exact False.elim (ClassicalSchur.ChargePeriodThree.tight_impossible A j hA h3 hne hsize htight (hcap h3))

/-- A nonempty tight row cannot avoid an even cyclic distance. The clean
cap is needed only in the period-three branch. -/
theorem tight_impossible_even (A : Finset ℕ) (j d : ℕ)
    (hA : A ⊆ Finset.range 78) (hne : A.Nonempty) (hsize : A.card ≤ 39)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j +
        ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (hcap : (∀ n : ℕ, (n + 3) % 78 ∈ A ↔ n % 78 ∈ A) →
      ∀ w ⊆ A, ClassicalSchur.ChargePeriodThree.StepClean w → w.card ≤ j)
    (heven : d % 2 = 0) (havoid : ∀ n ∈ A, (n + d) % 78 ∉ A)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) : False := by
  rcases ClassicalSchur.ChargeCorrelationBridge.tight_forces_periodic A j hA hclean htight with h26 | h3
  · have h39 := (ClassicalSchur.ChargePeriod26Tight.tight_period26_classification A j hA hne hsize h26 htight).1
    have hc := ClassicalSchur.ChargePeriod26Projection.support_card_of_period26 A hA h26 h39
    have ha := ClassicalSchur.ChargePeriod26Projection.avoidance_projects_mod A h26 d havoid
    have he : (⟨d % 26, Nat.mod_lt _ (by decide)⟩ : Fin 26).val % 2 = 0 := by
      simp only
      omega
    have hbound := ClassicalSchur.ChargeEvenPeriod.avoiding_even_translate_card_le_twelve
      (ClassicalSchur.ChargePeriod26Projection.support A) ⟨d % 26, Nat.mod_lt _ (by decide)⟩ he ha
    omega
  · exact ClassicalSchur.ChargePeriodThree.tight_impossible A j hA h3 hne hsize htight (hcap h3)

/-- Thus the 78-cycle charge inequality has at least one unit of slack. -/
theorem strict_of_even_shift (A : Finset ℕ) (j d : ℕ)
    (hA : A ⊆ Finset.range 78) (hne : A.Nonempty) (hsize : A.card ≤ 39)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j +
        ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (hcap : (∀ n : ℕ, (n + 3) % 78 ∈ A ↔ n % 78 ∈ A) →
      ∀ w ⊆ A, ClassicalSchur.ChargePeriodThree.StepClean w → w.card ≤ j)
    (heven : d % 2 = 0) (havoid : ∀ n ∈ A, (n + d) % 78 ∉ A) :
    7 * A.card + 1 ≤ 13 * j + 5 * (fullColumns A).card := by
  have hb := mask1_charge78 A j hA hclean
  have ht : 7 * A.card ≠ 13 * j + 5 * (fullColumns A).card := by
    intro heq
    exact tight_impossible_even A j d hA hne hsize hclean hcap heven havoid heq
  omega

end ClassicalSchur.ChargePeriodStrict
