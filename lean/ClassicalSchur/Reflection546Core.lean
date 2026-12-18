/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.MixedPairCore

namespace ClassicalSchur.Reflection546
open MixedPairCore

abbrev p (u i : Nat) := pull 546 u i

theorem p_le (u i : Nat) : p u i ≤ 273 := by
  unfold p pull rep
  omega

theorem p_mul (u v i : Nat) : p u (p v i) = p (u*v) i := by
  have hr : v*i%546 < 546 := Nat.mod_lt _ (by decide)
  unfold p pull
  have h1 : u*(v*i%546)%546 = (u*v)*i%546 := by
    rw [Nat.mul_mod_mod, Nat.mul_assoc]
  by_cases h : v*i%546 ≤ 546-v*i%546
  · simp only [rep, Nat.min_eq_left h, h1]
  have hd : rep 546 (v*i%546) = 546-v*i%546 := Nat.min_eq_right (by omega)
  rw [hd]
  have hsum : u*(546-v*i%546) + u*(v*i%546) = u*546 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hmod := congrArg (fun x => x%546) hsum
  rw [Nat.add_mod, Nat.mul_mod_left] at hmod
  have ha : u*(546-v*i%546)%546 < 546 := Nat.mod_lt _ (by decide)
  have hb : u*(v*i%546)%546 < 546 := Nat.mod_lt _ (by decide)
  rw [← h1]
  by_cases he : u*(v*i%546)%546 = 0
  · rw [he, Nat.add_zero, Nat.mod_eq_of_lt ha] at hmod
    rw [he,hmod]
  · have hs : u*(546-v*i%546)%546 + u*(v*i%546)%546 = 546 := by
      have hk := Nat.mod_add_div (u*(546-v*i%546)%546 + u*(v*i%546)%546) 546
      rw [hmod] at hk
      omega
    unfold rep
    have eq1 : 546-u*(546-v*i%546)%546 = u*(v*i%546)%546 := by omega
    have eq2 : 546-u*(v*i%546)%546 = u*(546-v*i%546)%546 := by omega
    rw [eq1,eq2,Nat.min_comm]

theorem inverse {u v i : Nat} (h : u*v%546 = 1) (hi : i ≤ 273) : p u (p v i) = i := by
  rw [p_mul]
  unfold p pull rep
  have h1 : (u*v)*i%546 = i := by
    rw [← Nat.mod_mul_mod, h,Nat.one_mul,Nat.mod_eq_of_lt (by omega : i < 546)]
  rw [h1,Nat.min_eq_left (by omega)]

theorem positive {u v i : Nat} (h : u*v%546=1) (hi : 0 < i) (hi' : i ≤ 273) :
    0 < u*i%546 := by
  by_cases hp : 0 < u*i%546
  · exact hp
  have hn : u*i%546=0 := by omega
  have hv : v*u%546=1 := by rwa [Nat.mul_comm]
  have hh := inverse hv hi'
  have hp : p u i = 0 := by simp [pull,rep,hn]
  rw [hp] at hh
  simp [pull,rep] at hh
  omega

def labels : List Nat := List.range' 1 273

theorem mem_labels {x : Nat} : x ∈ labels ↔ 1 ≤ x ∧ x ≤ 273 := by
  rw [labels,List.mem_range']
  constructor
  · rintro ⟨j,hj,rfl⟩
    omega
  · intro h
    exact ⟨x-1,by omega,by omega⟩

def Clean (I : List Nat) : Prop :=
  ∀ x y, 0 < x → 0 < y → x+y ≤ 161 →
    (x ∉ I ∧ y ∉ I) ∨ (x ∉ I ∧ x+y ∉ I) ∨ (y ∉ I ∧ x+y ∉ I)

theorem clean_of_misses {I : List Nat}
    (hEarly : ∀ i ∈ I, 80 < i)
    (hOne : ∀ i ∈ I, ∀ j ∈ I, i ≤ 161 → j ≤ 161 → i=j) :
    Clean I := by
  intro x y hx hy hxy
  by_cases ex : x ∈ I
  · by_cases ey : y ∈ I
    · have := hEarly x ex
      have := hEarly y ey
      omega
    · by_cases ez : x+y ∈ I
      · have := hOne x ex (x+y) ez (by omega) hxy
        omega
      · exact Or.inr (Or.inr ⟨ey,ez⟩)
  · by_cases ey : y ∈ I
    · by_cases ez : x+y ∈ I
      · have := hOne y ey (x+y) ez (by omega) hxy
        omega
      · exact Or.inr (Or.inl ⟨ex,ez⟩)
    · exact Or.inl ⟨ex,ey⟩

theorem forbid_clean {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {S : List Nat} (hs : ∀ a ∈ labels, Mixed 546 c a → a ∈ S)
    {u v : Nat} (huv : v*u%546=1) (hclean : Clean (S.map (p v))) : False := by
  have hpos (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : 0 < u*i%546 :=
    positive (by rwa [Nat.mul_comm]) hi (by omega)
  apply no_clean_pull hc hfive (by decide) hpos
  intro x y hx hy hxy
  have intact (i : Nat) (hi : 0 < i) (hi' : i≤161) (hn : i ∉ S.map (p v)) :
      c (p u i) = c (546-p u i) := by
    apply Classical.byContradiction
    intro hh
    have ham := rep_bounds (hpos i hi hi') (Nat.mod_lt _ (by decide : 0 < 546))
    have ha := hs _ (mem_labels.mpr ⟨ham.1,p_le u i⟩) hh
    exact hn (List.mem_map.mpr ⟨_,ha,inverse huv (by omega)⟩)
  rcases hclean x y hx hy hxy with h | h | h
  · exact Or.inl ⟨intact x hx (by omega) h.1,intact y hy (by omega) h.2⟩
  · exact Or.inr (Or.inl ⟨intact x hx (by omega) h.1,intact _ (by omega) hxy h.2⟩)
  · exact Or.inr (Or.inr ⟨intact y hy (by omega) h.1,intact _ (by omega) hxy h.2⟩)

end ClassicalSchur.Reflection546
