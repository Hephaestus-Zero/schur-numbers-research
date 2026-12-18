/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Orient

/-! Arithmetic and necessary tests for the 162-site multiplier calculation. -/

namespace ClassicalSchur.Threshold162

open MixedPairCore Reflection546

/-- Every five-colour word through 162 has a monochromatic Schur triple. -/
def NoFive162 : Prop := ∀ f : Nat → Fin 5, ¬ Proper 162 f

def slopeOrder (u : Nat) : Nat := 546 / Nat.gcd 546 u

def slopes : List Nat := labels.filter fun u => decide (161 < slopeOrder u)

theorem mem_slopes {u : Nat} : u ∈ slopes ↔ 1 ≤ u ∧ u ≤ 273 ∧ 161 < slopeOrder u := by
  simp only [slopes, List.mem_filter, decide_eq_true_eq, mem_labels, and_assoc]

set_option maxRecDepth 4096 in
theorem slopes_length : slopes.length = 180 := by decide

theorem slopes_order {u : Nat} (hu : u ∈ slopes) :
    slopeOrder u = 182 ∨ slopeOrder u = 273 ∨ slopeOrder u = 546 := by
  have h : slopes.all (fun v =>
      decide (slopeOrder v = 182 ∨ slopeOrder v = 273 ∨ slopeOrder v = 546)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp h u hu)

theorem slopeOrder_compl {u : Nat} (hu : u ≤ 546) :
    slopeOrder (546-u) = slopeOrder u := by
  unfold slopeOrder
  rw [Nat.gcd_self_sub_right hu]

/-- Taking slopes modulo sign retains every eligible additive order. -/
theorem folded_slope_mem {u : Nat} (hu : 0 < u) (hu' : u < 546)
    (horder : 161 < slopeOrder u) : rep 546 u ∈ slopes := by
  by_cases h : u ≤ 273
  · have he : rep 546 u = u := Nat.min_eq_left (by omega)
    rw [he]
    exact mem_slopes.mpr ⟨hu,h,horder⟩
  · have he : rep 546 u = 546-u := Nat.min_eq_right (by omega)
    rw [he,mem_slopes,slopeOrder_compl (by omega)]
    exact ⟨by omega,by omega,horder⟩

theorem pull_compl {u : Nat} (hu : u ≤ 546) (i : Nat) : p (546-u) i = p u i := by
  have hmul : (546-u)*i + u*i = 546*i := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hu]
  have hsum : ((546-u)*i % 546 + u*i % 546) % 546 = 0 := by
    rw [← Nat.add_mod, hmul, Nat.mul_mod_right]
  have h₁ := Nat.mod_lt ((546-u)*i) (by decide : 0 < 546)
  have h₂ := Nat.mod_lt (u*i) (by decide : 0 < 546)
  unfold p pull rep
  omega

theorem slope_residue_pos {u i : Nat} (hu : u ∈ slopes) (hi : 0 < i) (hi' : i ≤ 162) :
    0 < u*i % 546 := by
  let g := Nat.gcd 546 u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by decide)
  have hn : 546/g*g = 546 := Nat.div_mul_cancel (Nat.gcd_dvd_left 546 u)
  have hv : u/g*g = u := Nat.div_mul_cancel (Nat.gcd_dvd_right 546 u)
  apply Classical.byContradiction
  intro h
  have hd : 546 ∣ u*i := Nat.dvd_of_mod_eq_zero (by omega)
  have hscaled : (546/g)*g ∣ (u/g*i)*g := by
    rw [hn, Nat.mul_right_comm (u/g) i g, hv]
    exact hd
  have hdiv := Nat.dvd_of_mul_dvd_mul_right hg hscaled
  have hgcd : Nat.gcd (546/g*i) (u/g*i) = i := by
    rw [Nat.gcd_mul_right, Nat.gcd_div_gcd_div_gcd_of_pos_left (by decide : 0 < 546),
      Nat.one_mul]
  have hdvd : 546/g ∣ i :=
    hgcd ▸ Nat.dvd_gcd (Nat.dvd_mul_right (546/g) i) hdiv
  have hle : slopeOrder u ≤ i := Nat.le_of_dvd hi hdvd
  rcases slopes_order hu with h | h | h <;> omega

theorem slope_label {u i : Nat} (hu : u ∈ slopes) (hi : 0 < i) (hi' : i ≤ 162) :
    p u i ∈ labels :=
  mem_labels.mpr ⟨(rep_bounds (slope_residue_pos hu hi hi') (Nat.mod_lt _ (by decide))).1,
    p_le u i⟩

/-- All the unordered positive summand pairs through the chosen cutoff. -/
def progressionPairs (k : Nat) : List (Nat × Nat) :=
  (List.range' 1 (k/2)).flatMap fun a =>
    (List.range' a (k+1-(a+a))).map fun b => (a,b)

theorem mem_progressionPairs {k a b : Nat} :
    (a,b) ∈ progressionPairs k ↔ 0 < a ∧ a ≤ b ∧ a+b ≤ k := by
  simp only [progressionPairs, List.mem_flatMap, List.mem_map, List.mem_range',
    Prod.mk.injEq]
  constructor
  · rintro ⟨x, ⟨j, hj, rfl⟩, y, ⟨i, hi, rfl⟩, ⟨rfl,rfl⟩⟩
    omega
  · rintro ⟨ha, hab, hk⟩
    exact ⟨a, ⟨a-1, by omega, by omega⟩, b, ⟨b-a, by omega, by omega⟩, rfl, rfl⟩

def triangleType (u a b : Nat) : List Nat :=
  [p u a, p u b, p u (a+b)].mergeSort (fun a b => a ≤ b)

theorem triangleType_compl {u : Nat} (hu : u ≤ 546) (a b : Nat) :
    triangleType (546-u) a b = triangleType u a b := by
  simp only [triangleType, pull_compl hu]

def Hits (k u : Nat) (t : List Nat) : Prop :=
  ∃ a b, (a,b) ∈ progressionPairs k ∧ triangleType u a b = t

/-- The only hits added when extending a slope's progression by one site. -/
theorem new_hit {u : Nat} {t : List Nat} (hlong : Hits 162 u t) (hshort : ¬ Hits 161 u t) :
    ∃ a, 1 ≤ a ∧ a ≤ 81 ∧ triangleType u a (162-a) = t := by
  obtain ⟨a,b,hab,ht⟩ := hlong
  have ⟨ha,hle,hsum⟩ := mem_progressionPairs.mp hab
  have he : a+b = 162 := by
    apply Classical.byContradiction
    intro h
    exact hshort ⟨a,b,mem_progressionPairs.mpr ⟨ha,hle,by omega⟩,ht⟩
  refine ⟨a,ha,by omega,?_⟩
  rwa [show 162-a = b by omega]

/-- Every eligible endpoint assignment supplies a monochromatic pair of
summands through 162, under the five-colour hypothesis. -/
theorem progression_mono (hfive : NoFive162) {L : Fin 6} {d : Nat → Fin 6}
    (hd : ∀ i, 0 < i → i ≤ 162 → d i ≠ L) :
    ∃ a b, (a,b) ∈ progressionPairs 162 ∧ d a = d b ∧ d b = d (a+b) := by
  classical
  apply Classical.byContradiction
  intro h
  apply hfive (fun i => ColourPresence.encode L (d i))
  intro a b ha hb hab ⟨e₁,e₂⟩
  have h₁ := ColourPresence.encode_injective (hd a ha (by omega)) (hd b hb (by omega)) e₁
  have h₂ := ColourPresence.encode_injective (hd b hb (by omega)) (hd (a+b) (by omega) hab) e₂
  by_cases hle : a ≤ b
  · exact h ⟨a,b,mem_progressionPairs.mpr ⟨ha,hle,hab⟩,h₁,h₂⟩
  · exact h ⟨b,a,mem_progressionPairs.mpr ⟨hb,by omega,by omega⟩,
      h₁.symm,by simpa [Nat.add_comm b a] using h₁.trans h₂⟩

end ClassicalSchur.Threshold162
