import Residues.Twenty

open ClassicalSchur.Residues
open scoped Classical

#check twenty_of_checks
#print axioms noFifteen
#print axioms good_avoids
#print axioms pair_capacity
#print axioms sign_count
#print axioms trim
#print axioms Geometry.has_even
#print axioms representations
#print axioms gap_rule
#print axioms Geometry.large_gap
#print axioms double_cover
#print axioms lower_product
#print axioms small_second
#print axioms lost_hits
#print axioms forced_difference
#print axioms Geometry.two_cosets
#print axioms Geometry.coset
#print axioms Geometry.seven
#print axioms Geometry.row_loss
#print axioms Geometry.weighted
#print axioms finish
#print axioms twenty_of_checks

theorem explicit_twenty (covers_ok : CoverCheck) (balanced_ok : BalancedCheck)
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    20 ≤ ((List.range' 1 90).filter fun d =>
      decide (¬∃ c, two (matched w c d) (matched w c (d+182)) (matched w c (d+364)))).length := by
  have pr : Proper 546 w := by
    intro a b p q r e f
    exact proper a b p q r ⟨e,e.symm.trans f⟩
  have result := twenty_of_checks covers_ok balanced_ok pr ha hb
  unfold noncentral at result
  have e : (List.range' 1 90).filter (fun d => decide (deficient w d)) =
      (List.range' 1 90).filter (fun d =>
        decide (¬∃ c, two (matched w c d) (matched w c (d+182)) (matched w c (d+364)))) := by
    apply List.filter_congr
    intro d hd
    obtain ⟨i,s,r⟩ := List.mem_range'.mp hd
    have val : (res d).val = d := Nat.mod_eq_of_lt (by omega)
    have nz : res d ≠ 0 := fun h => by rw [h,Fin.val_zero] at val; omega
    simp only [deficient,good,Ne,nz,not_false_eq_true,true_and,val]
  rwa [← e]

#print axioms explicit_twenty
