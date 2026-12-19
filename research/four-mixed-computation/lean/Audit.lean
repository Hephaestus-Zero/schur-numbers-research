import ClassicalSchur.ThreeSplitFour

open ClassicalSchur

#check ThreeSplit.four_le_mixedLabels
#check ThreeSplit.four_le_word
#print axioms ThreeSplit.Cycle.capacities
#print axioms ThreeSplit.Cycle.walk_checked
#print axioms ThreeSplit.Cycle.three_block
#print axioms ThreeSplit.Cycle.projected_frame
#print axioms ThreeSplit.Cycle.palette
#print axioms ThreeSplit.four_le_mixedLabels
#print axioms ThreeSplit.four_le_word

example (w : Nat → Fin 6)
    (h : ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ 546 → ¬ (w a = w b ∧ w b = w (a+b))) :
    4 ≤ ((List.range' 1 272).filter (fun a => decide (w a ≠ w (546-a)))).length :=
  ThreeSplit.four_le_mixedLabels h
