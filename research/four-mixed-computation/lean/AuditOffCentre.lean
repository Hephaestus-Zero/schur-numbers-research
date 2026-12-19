import Coupled.OffCentre

open ClassicalSchur

#check Coupled.Growth.off_centre_greedy
#print axioms Coupled.Eight.check
#print axioms Coupled.Eight.table
#print axioms Coupled.Growth.small
#print axioms Coupled.Growth.System.full
#print axioms Coupled.Growth.off_centre_greedy

theorem explicit_off_centre (w : Nat → Fin 6)
    (proper : ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ 546 →
      ¬ (w a = w b ∧ w b = w (a+b)))
    (len : ((List.range' 1 272).filter fun a => decide (w a ≠ w (546-a))).length = 4) :
    ∃ a b, 1 ≤ a ∧ a ≤ 272 ∧ 1 ≤ b ∧ b ≤ 272 ∧ a ≠ b ∧ a ≠ 182 ∧ b ≠ 182 ∧
      w a ≠ w (546-a) ∧ w b ≠ w (546-b) ∧
      (if w a = w 546 then w (546-a) else w a) =
      (if w b = w 546 then w (546-b) else w b) := by
  obtain ⟨a,ha,b,hb,na,nb,ne,e⟩ := Coupled.Growth.off_centre_greedy (w := w) proper len
  obtain ⟨pa,la,sa⟩ := ObstructionClosure546.mem_mixedLabels.mp ha
  obtain ⟨pb,lb,sb⟩ := ObstructionClosure546.mem_mixedLabels.mp hb
  exact ⟨a,b,pa,la,pb,lb,ne,na,nb,sa,sb,e⟩

#print axioms explicit_off_centre
