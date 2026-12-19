import Residues.Even

open ClassicalSchur.Residues
open scoped Classical

#check Even.from_word
#check Even.from_differences
#print axioms Even.evenCore
#print axioms Even.small
#print axioms Even.product
#print axioms Even.bound
#print axioms Even.missing
#print axioms Even.seventeen
#print axioms Even.from_differences
#print axioms Even.from_word

theorem explicit_even (w : Nat → Fin 6) (a : Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (absent : ∀ t, 0 < t → t ≤ 546 → t%2 = 0 → w t ≠ a) :
    17 ≤ ((List.range' 1 90).filter fun d =>
      decide (d%2 = 0 ∧ ¬∃ c, two (matched w c d) (matched w c (d+182)) (matched w c (d+364)))).length := by
  have pr : Proper 546 w := by
    intro i j p q r e f
    exact proper i j p q r ⟨e,e.symm.trans f⟩
  have result := Even.from_word pr absent
  unfold Even.defects at result
  have e : (List.range' 1 90).filter (fun d => decide (d%2 = 0 ∧ deficient w d)) =
      (List.range' 1 90).filter (fun d =>
        decide (d%2 = 0 ∧ ¬∃ c, two (matched w c d) (matched w c (d+182)) (matched w c (d+364)))) := by
    apply List.filter_congr
    intro d hd
    obtain ⟨i,s,r⟩ := List.mem_range'.mp hd
    have val : (res d).val = d := Nat.mod_eq_of_lt (by omega)
    have nz : res d ≠ 0 := fun h => by rw [h,Fin.val_zero] at val; omega
    simp only [deficient,good,Ne,nz,not_false_eq_true,true_and,val]
  rwa [← e]

#print axioms explicit_even
