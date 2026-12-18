/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Data

namespace ClassicalSchur.Reflection546

theorem row_bits {r : MaskRow} (hr : r ∈ rows) {c : Nat} (hc : 1 ≤ c ∧ c ≤ 272) :
    (r.multiplier*r.inverse%546=1 ∧ p r.multiplier 182=182) ∧
    r.early.testBit c = decide (p r.multiplier c ≤ 80) ∧
    r.visible.testBit c = decide (p r.multiplier c ≤ 161) := by
  have h := List.all_eq_true.mp verified_rows r hr
  simp only [rowOK,Bool.and_eq_true, decide_eq_true_eq] at h
  have hm : c ∈ List.range' 1 272 := List.mem_range'.mpr ⟨c-1,by omega,by omega⟩
  have hh := List.all_eq_true.mp h.2 c hm
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  exact ⟨h.1,hh⟩

private theorem narrow_preserves {a b c mask : Nat} {r : MaskRow}
    (hc : 1 ≤ c ∧ c ≤ 272) (hr : r ∈ rows) (hm : mask.testBit c = true)
    (hnot : ¬ Clean ([182,a,b,c].map (p r.multiplier))) :
    (narrow a b mask r).testBit c = true := by
  let x := p r.multiplier a
  let y := p r.multiplier b
  let z := p r.multiplier c
  let q := (if x≤161 then 1 else 0)+(if y≤161 then 1 else 0)
  have hbits := row_bits hr hc
  change ¬ Clean [p r.multiplier 182,x,y,z] at hnot
  rw [hbits.1.2] at hnot
  change (if min x y≤80 then mask
    else if 2≤q then mask else mask &&& (if q=1 then r.visible else r.early)).testBit c = true
  by_cases he : min x y ≤ 80
  · simpa only [he, ↓reduceIte] using hm
  by_cases hq : 2 ≤ q
  · simpa only [he,hq, ↓reduceIte] using hm
  simp only [he,hq, ↓reduceIte,Nat.testBit_and,hm,Bool.true_and]
  have hxy : 80 < x ∧ 80 < y := by omega
  by_cases h1 : q = 1
  · simp only [h1, ↓reduceIte,hbits.2.2]
    apply decide_eq_true
    change z ≤ 161
    apply Classical.byContradiction
    intro hz
    apply hnot
    apply clean_of_misses
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · intro i hi j hj hi' hj'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
      dsimp only [q] at h1
      by_cases ex : x ≤ 161 <;> by_cases ey : y ≤ 161 <;>
        simp only [ex,ey,ite_true,ite_false] at h1 <;>
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;> omega
  · simp only [h1, ↓reduceIte,hbits.2.1]
    apply decide_eq_true
    change z ≤ 80
    apply Classical.byContradiction
    intro hz
    have hzero : q = 0 := by omega
    apply hnot
    apply clean_of_misses
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      omega
    · intro i hi j hj hi' hj'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
      dsimp only [q] at hzero
      by_cases ex : x ≤ 161 <;> by_cases ey : y ≤ 161 <;>
        simp only [ex,ey,ite_true,ite_false] at hzero <;>
      rcases hi with rfl | rfl | rfl | rfl <;>
        rcases hj with rfl | rfl | rfl | rfl <;> omega

private theorem scan_preserves {a b c : Nat} (hc : 1 ≤ c ∧ c ≤ 272)
    (hnot : ∀ r ∈ rows, ¬ Clean ([182,a,b,c].map (p r.multiplier))) :
    ∀ rs, rs ⊆ rows → ∀ mask, mask.testBit c = true → (scan a b mask rs).testBit c = true := by
  intro rs
  induction rs with
  | nil => intro _ mask h; cases mask <;> exact h
  | cons r rs ih =>
    intro hr mask hm
    cases mask with
    | zero => exact hm
    | succ mask =>
      have hr' := hr List.mem_cons_self
      exact ih (fun x hx => hr (List.mem_cons_of_mem _ hx)) _
        (narrow_preserves hc hr' hm (hnot _ hr'))

private theorem initial_bit {b c : Nat} (hbc : b < c) (hc : c ≤ 272) :
    (2^273-2^(b+1)).testBit c = true := by
  have eq : 273 = b+1+(273-(b+1)) := by omega
  have h : 2^273 - 2^(b+1) = 2^(b+1)*(2^(273-(b+1))-1) := by
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,← Nat.pow_add,← eq]
  rw [h,Nat.testBit_two_pow_mul,Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem bit_in_group {a b c : Nat} (h : (survivingMask a b).testBit c = true) :
    ∃ mask, (b,mask) ∈ (groups[a]?.getD []) ∧ mask.testBit c = true := by
  have haux (acc : Nat) (l : List (Nat × Nat)) :
      (l.foldl (fun m pair => if pair.1=b then m ||| pair.2 else m) acc).testBit c = true →
        acc.testBit c = true ∨ ∃ mask, (b,mask) ∈ l ∧ mask.testBit c = true := by
    induction l generalizing acc with
    | nil => exact fun h => Or.inl h
    | cons t ts ih =>
      rcases t with ⟨x,mask⟩
      intro h
      simp only [List.foldl_cons] at h
      rcases ih _ h with ha | ha
      · by_cases he : x=b
        · simp only [he, ↓reduceIte,Nat.testBit_or,Bool.or_eq_true] at ha
          rcases ha with hm | hm
          · exact Or.inl hm
          · exact Or.inr ⟨mask,List.mem_cons.mpr (Or.inl (by rw [he])),hm⟩
        · exact Or.inl (by simpa only [he, ↓reduceIte] using ha)
      · obtain ⟨mask,hm,he⟩ := ha
        exact Or.inr ⟨mask,List.mem_cons_of_mem _ hm,he⟩
  exact (haux 0 _ h).resolve_left (by simp)

set_option exponentiation.threshold 273 in
theorem checked_survivor {a b c : Nat} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c ≤ 272) (ha' : a ≠ 182) (hb' : b ≠ 182)
    (hn : ∀ r ∈ rows, ¬ Clean ([182,a,b,c].map (p r.multiplier))) :
    ∃ mask, (b,mask) ∈ (groups[a]?.getD []) ∧ mask.testBit c = true := by
  let k := (a-1)/8
  have hk : k < 34 := by dsimp [k]; omega
  have ha'': a ∈ List.range' (1+8*k) 8 :=
    List.mem_range'.mpr ⟨a-(1+8*k),by dsimp [k]; omega,by dsimp [k]; omega⟩
  have hb'' : b ∈ List.range' (a+1) (272-a) :=
    List.mem_range'.mpr ⟨b-(a+1),by omega,by omega⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp (all_blocks k hk) a ha'') b hb''
  simp only [ha',hb',or_false, ↓reduceIte,beq_iff_eq] at h
  apply bit_in_group
  rw [← h]
  exact scan_preserves ⟨by omega,hc⟩ hn rows (fun _ h => h) _ (initial_bit hbc hc)

end ClassicalSchur.Reflection546
