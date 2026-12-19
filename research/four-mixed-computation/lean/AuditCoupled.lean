import Coupled.Distinct

open ClassicalSchur

#check Coupled.repeated_selection
#print axioms Coupled.six
#print axioms Coupled.Pin.inactive
#print axioms Coupled.Valid.pair
#print axioms Coupled.Valid.total
#print axioms Coupled.repeated_selection

theorem explicit_repeat (w g : Nat → Fin 6)
    (proper : ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ 546 →
      ¬ (w a = w b ∧ w b = w (a+b)))
    (len : ((List.range' 1 272).filter fun a => decide (w a ≠ w (546-a))).length = 4)
    (choose : ∀ a, 1 ≤ a → a ≤ 273 → g a ≠ w 546 ∧ (w a = g a ∨ w (546-a) = g a)) :
    ∃ a b, 1 ≤ a ∧ a ≤ 272 ∧ 1 ≤ b ∧ b ≤ 272 ∧ a ≠ b ∧
      w a ≠ w (546-a) ∧ w b ≠ w (546-b) ∧ g a = g b := by
  obtain ⟨a,ha,b,hb,ne,e⟩ := Coupled.repeated_selection (w := w) (g := g)
    proper len (fun a h => choose a h.1 h.2)
  obtain ⟨pa,la,sa⟩ := ObstructionClosure546.mem_mixedLabels.mp ha
  obtain ⟨pb,lb,sb⟩ := ObstructionClosure546.mem_mixedLabels.mp hb
  exact ⟨a,b,pa,la,pb,lb,ne,sa,sb,e⟩

#print axioms explicit_repeat
