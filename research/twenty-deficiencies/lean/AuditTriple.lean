import Residues.Triple

open ClassicalSchur.Residues
open scoped Classical
#check Triple.from_word
#print axioms Triple.moments
#print axioms Triple.at_shift
#print axioms Triple.bound
#print axioms Triple.nonzero
#print axioms Triple.from_word

theorem explicit_triple
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (a b c : Fin 6) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let A := good w a
    let B := good w b
    let C := good w c
    let r := fun (S : Family) (d : R) => size fun x => S x ∧ S (x+d)
    (total fun d => hit (d ≠ 0) * (r A d * r B d * r C d)) ≤
      size A * size B * size C * 3 := by
  have pr : Proper 546 w := fun x y p q r e f => proper x y p q r ⟨e,e.symm.trans f⟩
  exact Triple.from_word pr ab ac bc

#print axioms explicit_triple
