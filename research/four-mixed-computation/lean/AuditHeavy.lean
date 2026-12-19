import Coupled.Heavy

open ClassicalSchur

#check Coupled.Three.heavy_selection
#print axioms Coupled.Three.bounds
#print axioms Coupled.Three.central
#print axioms Coupled.Three.heavy
#print axioms Coupled.Three.heavy_selection

theorem explicit_heavy (w g : Nat → Fin 6) (x y z t : Nat)
    (proper : ∀ a b, 1 ≤ a → 1 ≤ b → a+b ≤ 546 → ¬ (w a = w b ∧ w b = w (a+b)))
    (support : ((List.range' 1 272).filter fun a => decide (w a ≠ w (546-a))) ⊆ [x,y,z,t])
    (choice : ∀ u, (1 ≤ u ∧ u ≤ 273) →
      g u ≠ w 546 ∧ (w u = g u ∨ w (546-u) = g u))
    (hx : 1 ≤ x ∧ x ≤ 272 ∧ x ≠ 182) (hy : 1 ≤ y ∧ y ≤ 272 ∧ y ≠ 182)
    (ht : 1 ≤ t ∧ t ≤ 272) (ne : x ≠ y) (q : z = 182 ∨ t = 182)
    (xy : g x = g y) (xz : g x = g z) :
    let c := fun u => g (min u (546-u))
    ¬ ∃ side : Nat → Bool, ∀ u v, (0 < u ∧ u < 546) → (0 < v ∧ v < 546) → u ≠ v →
      c u = g x → c v = g x → c ((v+546-u)%546) = g x → side u ≠ side v :=
  Coupled.Three.heavy_selection (w := w) (g := g) proper support choice hx hy ht ne q xy xz

#print axioms explicit_heavy
