import Mathlib

/-! Boolean-valued sums on independent coordinates. The characteristic-two
case requires separate treatment: the assertion is false there. -/

namespace ClassicalSchur.ChargeBooleanSeparation

theorem one_factor_constant {I J K : Type*} [Field K] (htwo : (2:K) ≠ 0) (a : I → K) (b : J → K)
    (h : ∀ i j, a i + b j = 0 ∨ a i + b j = 1) :
    (∀ i i', a i = a i') ∨ (∀ j j', b j = b j') := by
  classical
  by_cases ha : ∀ i i', a i = a i'
  · exact Or.inl ha
  · right
    push Not at ha
    obtain ⟨i, i', hne⟩ := ha
    intro j j'
    rcases h i j with h00 | h00 <;>
      rcases h i j' with h01 | h01 <;>
      rcases h i' j with h10 | h10 <;>
      rcases h i' j' with h11 | h11
    all_goals first
      | solve | linear_combination h00 - h01
      | solve | linear_combination h10 - h11
      | solve | (exfalso; apply hne; linear_combination h00 - h10)
      | solve | (exfalso; apply hne; linear_combination h01 - h11)
      | solve | (exfalso; apply htwo; linear_combination h00 - h01 - h10 + h11)
      | solve | (exfalso; apply htwo; linear_combination -h00 + h01 + h10 - h11)

end ClassicalSchur.ChargeBooleanSeparation
