import Coupled.Multiples

open ClassicalSchur ClassicalSchur.Coupled.Endpoints

#check no_seven
#print axioms order_seven
#print axioms changed
#print axioms holes
#print axioms apart
#print axioms central
#print axioms no_seven

theorem explicit_no_seven (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (length : ((List.range' 1 272).filter fun a => decide (w a ≠ w (546-a))).length ≤ 4) :
    let pick := fun d => if w d = w 546 then w (546-d) else w d
    ¬ (pick 78 = pick 156 ∧ pick 78 = pick 234) :=
  no_seven (w := w) proper length

#print axioms explicit_no_seven
