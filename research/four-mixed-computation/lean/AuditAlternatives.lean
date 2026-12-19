import Coupled.Alternatives

open ClassicalSchur

#check Coupled.Ten.alternatives
#print axioms Coupled.Ten.check
#print axioms Coupled.Ten.small
#print axioms Coupled.Ten.short
#print axioms Coupled.Score.split
#print axioms Coupled.Score.ten
#print axioms Coupled.Score.eight
#print axioms Coupled.Ten.alternatives

theorem explicit_alternatives (w : Nat → Fin 6)
    (proper : ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ 546 → ¬ (w a = w b ∧ w b = w (a+b)))
    (len : ((List.range' 1 272).filter fun a => decide (w a ≠ w (546-a))).length = 4) :
    let L := (List.range' 1 272).filter fun a => decide (w a ≠ w (546-a))
    let pick := fun x => if w x = w 546 then w (546-x) else w x
    let fold := fun n => min n (546-n)
    ∃ x ∈ L, ∃ y ∈ L, x ≠ 182 ∧ y ≠ 182 ∧ x ≠ y ∧ pick x = pick y ∧
      ((y = fold (2*x) ∨ x = fold (2*y) ∨ y = fold ((3*x)%546) ∨
        x = fold ((3*y)%546) ∨ x+y = 273) ∨
       ∃ z ∈ L, z ≠ x ∧ z ≠ y ∧ pick x = pick z) :=
  Coupled.Ten.alternatives (w := w) proper len

#print axioms explicit_alternatives
