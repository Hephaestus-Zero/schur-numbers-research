import Residues.Tight

open ClassicalSchur.Residues
open scoped Classical

#check Tight.intersections
#print axioms Tight.capacity
#print axioms Tight.period
#print axioms Tight.alternating
#print axioms Tight.equality
#print axioms Tight.intersections

theorem explicit_tight (A B C : Fin 182 → Prop)
    (a : ∀ x, A x → A (-x)) (b : ∀ x, B x → B (-x))
    (ab : ∀ x, A x → ¬B x) (bc : ∀ x, B x → ¬C x) (ca : ∀ x, C x → ¬A x)
    (four : ∀ X : Fin 182 → Prop,
      (∀ d, (∃ x, X x ∧ X (x+d)) → (∃ y, A y ∧ A (y+d))) →
      (∀ d, (∃ x, X x ∧ X (x+d)) → (∃ y, B y ∧ B (y+d))) →
      (∀ d, (∃ x, X x ∧ X (x+d)) → (∃ y, C y ∧ C (y+d))) →
      size X ≤ 4) (s : Fin 182) :
    let k := size (fun x => A x ∧ B (x+s)) * size C
    k ≤ 720 ∧ (k = 720 → s = 91) :=
  Tight.intersections a b ab bc ca four s

#print axioms explicit_tight
