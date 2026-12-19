import Residues.Packing

open ClassicalSchur.Residues
open scoped Classical

#check Packing.seven
#check Packing.periodic
#print axioms Packing.no_common
#print axioms Packing.periodic

#check Packing.capacity
#check Packing.fifteen
#print axioms noSix
#print axioms two_left
#print axioms Packing.one
#print axioms Packing.contained
#print axioms Packing.four
#print axioms Packing.seven
#print axioms Packing.intersection
#print axioms Packing.empty
#print axioms Packing.capacity
#print axioms Packing.twelve
#print axioms Packing.fifteen

theorem explicit_packing (w : Nat → Fin 6) (a b c d : Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (u v : Fin 182) :
    let X := fun x => good w a x ∧ good w b (x+u)
    let Y := fun y => good w c y ∧ good w d (y+v)
    (size X * size Y ≤ 180) ∧ (size X * size Y = 180 → u = 91 ∧ v = 91) ∧
      (12 ≤ size X → size Y ≤ 14) ∧ (15 ≤ size X → size Y ≤ 11) := by
  have pr : Proper 546 w := by
    intro i j p q r e f
    exact proper i j p q r ⟨e,e.symm.trans f⟩
  have h : Packing.Four w a b c d := ⟨pr,ab,ac,ad,bc,bd,cd⟩
  have t := Packing.capacity h u v
  exact ⟨t.1,t.2,Packing.twelve h,Packing.fifteen h⟩

#print axioms explicit_packing
