import Conditional.Five

open ClassicalSchur

#check Row.five_le_mixedLabels
#check Row.five_le_word
#print axioms Eser546.CyclicSchur.Four.only18
#print axioms Eser546.CyclicSchur.Four.Low.endpoints
#print axioms Row.all_impossible
#print axioms Row.close
#print axioms Row.not_four
#print axioms Row.five_le_mixedLabels
#print axioms Row.five_le_word

/-- All assumptions and indices are explicit here, including the case a = b. -/
theorem explicit_five
    (five : ∀ g : Nat → Fin 5, ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧ a+b ≤ 161 ∧
        g a = g b ∧ g b = g (a+b))
    (w : Nat → Fin 6)
    (proper : ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ 546 →
      ¬ (w a = w b ∧ w b = w (a+b))) :
    5 ≤ ((List.range' 1 272).filter fun i => decide (w i ≠ w (546-i))).length := by
  apply Row.five_le_mixedLabels _ proper
  intro g h
  obtain ⟨a,b,ha,hb,le,ab,bs⟩ := five g
  exact h a b ha hb le ⟨ab,bs⟩

#print axioms explicit_five
