import Residues.Threshold

open ClassicalSchur.Residues
open scoped Classical

#check Threshold.twenty_one
#check Threshold.twenty_two
#print axioms trim_to
#print axioms Threshold.intersection
#print axioms Threshold.holes
#print axioms Threshold.large_gap
#print axioms Threshold.product
#print axioms Threshold.small_second
#print axioms Threshold.finish
#print axioms Threshold.deficit
#print axioms Threshold.twenty_one
#print axioms Threshold.twenty_two

theorem explicit_twenty_one (covers_ok : Threshold.LargeCover) (balanced_ok : Threshold.Balanced 70)
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    21 ≤ ((List.range' 1 90).filter fun d =>
      decide (¬∃ c, two (matched w c d) (matched w c (d+182)) (matched w c (d+364)))).length := by
  have pr : Proper 546 w := by
    intro a b p q r e f
    exact proper a b p q r ⟨e,e.symm.trans f⟩
  have result := Threshold.twenty_one covers_ok balanced_ok pr ha hb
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

#print axioms explicit_twenty_one

theorem explicit_twenty_two (covers_ok : Threshold.LargeCover) (balanced_ok : Threshold.Balanced 69)
    (w : Nat → Fin 6)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (w x = w y ∧ w y = w (x+y)))
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    22 ≤ ((List.range' 1 90).filter fun d =>
      decide (¬∃ c, two (matched w c d) (matched w c (d+182)) (matched w c (d+364)))).length := by
  have pr : Proper 546 w := by
    intro a b p q r e f
    exact proper a b p q r ⟨e,e.symm.trans f⟩
  have result := Threshold.twenty_two covers_ok balanced_ok pr ha hb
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

#print axioms explicit_twenty_two
