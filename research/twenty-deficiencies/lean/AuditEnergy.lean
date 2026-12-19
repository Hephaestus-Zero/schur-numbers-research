import Residues.Energy

open ClassicalSchur.Residues
open scoped Classical
#check Energy.sum
#check Energy.all_shifts
#print axioms Energy.by_difference
#print axioms Energy.fixed
#print axioms Energy.sum
#print axioms Energy.square
#print axioms Energy.second
#print axioms Energy.cost
#print axioms Energy.partition
#print axioms Energy.tradeoff
#print axioms Energy.all_shifts
#print axioms Energy.from_word

theorem explicit_energy
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (a b : Fin 6) (ab : a ≠ b) :
    let A := good w a
    let B := good w b
    let H := fun d => d ≠ 0 ∧ ¬∃ c, good w c d
    let G := fun d => ∃ c, good w c d
    (total fun t => Paths.directed (fun x => A x ∧ B (x+t)) H) = Energy.jointMass A B H ∧
    Energy.jointMass A B G * 3 ≤ Energy.jointMass A B H + size A * size B * 16 := by
  have pr : Proper 546 w := fun x y p q r e f => proper x y p q r ⟨e,e.symm.trans f⟩
  exact ⟨(Energy.from_word pr ab).1,Energy.tradeoff pr ab (good_avoids pr a) (good_avoids pr b)⟩

#print axioms explicit_energy
