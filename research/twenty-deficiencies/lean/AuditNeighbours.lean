import Residues.Neighbours

open ClassicalSchur.Residues
open scoped Classical

#check Neighbours.degree
#check Neighbours.count
#check Neighbours.parallelogram
#print axioms Neighbours.number
#print axioms Neighbours.degree
#print axioms Neighbours.count
#print axioms Neighbours.repeated
#print axioms Neighbours.intersection
#print axioms Neighbours.disjoint
#print axioms Neighbours.parallelogram

theorem explicit_rectangle
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (a b : Fin 6) (ab : a ≠ b) (s : Fin 182)
    (few : (noncentral w).length ≤ 8)
    (big : 12 ≤ size (fun x => good w a x ∧ good w b (x+s))) :
    let X : Fin 182 → Prop := fun x => good w a x ∧ good w b (x+s)
    ∃ d x y : Fin 182, (d ≠ 0 ∧ ¬ ∃ i, good w i d) ∧
      3 ≤ size (fun z => X z ∧ X (z+d)) ∧
      X x ∧ X (x+d) ∧ X y ∧ X (y+d) ∧ x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x := by
  have pr : Proper 546 w := by
    intro i j p q r e f
    exact proper i j p q r ⟨e,e.symm.trans f⟩
  exact Neighbours.parallelogram pr ab s few big

#print axioms explicit_rectangle
