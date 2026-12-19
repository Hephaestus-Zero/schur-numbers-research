import Residues.Involution

open ClassicalSchur.Residues
open scoped Classical

#check Involution.Exclusion
#check Involution.ten
#print axioms Involution.projection
#print axioms Involution.signs
#print axioms Involution.six
#print axioms Involution.frame
#print axioms Involution.ten

theorem explicit_involution
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (a b : Fin 6) (ab : a ≠ b)
    (few : (noncentral w).length ≤ 8)
    (checked : ∀ A B C D H, Involution.Frame A B C D H →
      ∀ L, L.Nodup → short L → L.length = 6 → Involution.projected (signed L) →
        (∀ x, signed L x → A x ∧ B (x+91)) →
        52 ≤ Paths.directed (signed L) H → False) :
    size (fun x => good w a x ∧ good w b (x+91)) ≤ 10 := by
  have pr : Proper 546 w := fun x y p q r e f => proper x y p q r ⟨e,e.symm.trans f⟩
  exact Involution.ten pr ab few checked

#print axioms explicit_involution
