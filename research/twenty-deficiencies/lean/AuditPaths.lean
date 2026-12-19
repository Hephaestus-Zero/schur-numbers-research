import Residues.Paths

open ClassicalSchur.Residues
open scoped Classical

#check Paths.lower
#check Paths.intersection
#print axioms Paths.centre
#print axioms Paths.ends
#print axioms Paths.lower
#print axioms Paths.parity
#print axioms Paths.twenty_six
#print axioms Paths.upper
#print axioms Paths.four_starts
#print axioms Paths.intersection

theorem explicit_paths
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (a b : Fin 6) (ab : a ≠ b) (s : Fin 182)
    (few : (noncentral w).length ≤ 8)
    (big : 12 ≤ size (fun x => good w a x ∧ good w b (x+s))) :
    let X : Fin 182 → Prop := fun x => good w a x ∧ good w b (x+s)
    52 ≤ Paths.directed X (fun d => d ≠ 0 ∧ ¬∃ i, good w i d) ∧
    ∃ d x y : Fin 182, (d ≠ 0 ∧ ¬ ∃ i, good w i d) ∧
      4 ≤ size (fun z => X z ∧ X (z+d)) ∧
      X x ∧ X (x+d) ∧ X y ∧ X (y+d) ∧ x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x := by
  have pr : Proper 546 w := by
    intro i j p q r e f
    exact proper i j p q r ⟨e,e.symm.trans f⟩
  exact Paths.intersection pr ab s few big

#print axioms explicit_paths
