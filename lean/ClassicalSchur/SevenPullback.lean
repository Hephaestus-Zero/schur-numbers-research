/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Reflection546Core
import ClassicalSchur.SevenColumnMarks

/-! Pullback clauses for the two multiples-of-seven supports. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

/-- A monochromatic selected pullback triple must contain at least two
occurrences whose folded labels are in the mixed-support list. -/
theorem mono_two_support {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) {D : List Nat} {u : Nat} {d : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    (hd : ∀ i, 0 < i → i ≤ 161 → Available 546 c (p u i) (d i)) :
    ∃ x y, 0<x ∧ 0<y ∧ x+y≤161 ∧ d x=d y ∧ d y=d (x+y) ∧
      ((p u x∈D ∧ p u y∈D) ∨ (p u x∈D ∧ p u (x+y)∈D) ∨
       (p u y∈D ∧ p u (x+y)∈D)) := by
  obtain ⟨x,y,hx,hy,hxy,exy,eyz⟩ := pull_mono hfive hd
  refine ⟨x,y,hx,hy,hxy,exy,eyz,?_⟩
  have intact (i : Nat) (hi : 0 < i) (hib : i ≤ 161)
      (hn : p u i ∉ D) : c (u*i%546) = c (546-u*i%546) := by
    apply Classical.byContradiction
    intro hm
    have hr := Nat.mod_lt (u*i) (by decide : 0 < 546)
    have hl : p u i ∈ labels := by
      have hb := rep_bounds (hpos i hi hib) hr
      exact mem_labels.mpr ⟨hb.1,p_le u i⟩
    exact hn (hD _ hl ((mixed_rep hr).mpr hm))
  apply Classical.byContradiction
  intro hn
  have hx' : x ≤ 161 := by omega
  have hy' : y ≤ 161 := by omega
  have px := available_unfold (Nat.mod_lt (u*x) (by decide)) (hd x hx hx')
  have py := available_unfold (Nat.mod_lt (u*y) (by decide)) (hd y hy hy')
  have pz := available_unfold (Nat.mod_lt (u*(x+y)) (by decide)) (hd (x+y) (by omega) hxy)
  rw [← exy] at py
  rw [← eyz, ← exy] at pz
  apply no_lifted hc ⟨hpos x hx hx',Nat.mod_lt _ (by decide)⟩
    ⟨hpos y hy hy',Nat.mod_lt _ (by decide)⟩
    ⟨hpos _ (by omega) hxy,Nat.mod_lt _ (by decide)⟩ pull_triple_residue px py pz
  by_cases hxx : p u x∈D
  · have hyy : p u y∉D := fun h => hn (Or.inl ⟨hxx,h⟩)
    have hzz : p u (x+y)∉D := fun h => hn (Or.inr (Or.inl ⟨hxx,h⟩))
    exact Or.inr (Or.inr ⟨intact y hy hy' hyy,intact (x+y) (by omega) hxy hzz⟩)
  · by_cases hyy : p u y∈D
    · have hzz : p u (x+y)∉D := fun h => hn (Or.inr (Or.inr ⟨hyy,h⟩))
      exact Or.inr (Or.inl ⟨intact x hx hx' hxx,intact (x+y) (by omega) hxy hzz⟩)
    · exact Or.inl ⟨intact x hx hx' hxx,intact y hy hy' hyy⟩

/-- If the only potentially mixed pullback indices through 161 are 140 and
147, every selected five-colour pullback has the monochromatic sum
7 + 140 = 147. Each occurrence is counted separately. -/
theorem two_preimages_clause {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) {D : List Nat} {u : Nat} {d : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    (hd : ∀ i, 0 < i → i ≤ 161 → Available 546 c (p u i) (d i))
    (hindices : ∀ i, 0 < i → i ≤ 161 → p u i ∈ D → i=140 ∨ i=147) :
    d 7 = d 140 ∧ d 140 = d 147 := by
  obtain ⟨x,y,hx,hy,hxy,exy,eyz⟩ := pull_mono hfive hd
  have intact (i : Nat) (hi : 0 < i) (hib : i ≤ 161)
      (hn : i ≠ 140 ∧ i ≠ 147) : c (u*i%546) = c (546-u*i%546) := by
    apply Classical.byContradiction
    intro hm
    have hr := Nat.mod_lt (u*i) (by decide : 0 < 546)
    have hl : p u i ∈ labels := by
      have hb := rep_bounds (hpos i hi hib) hr
      exact mem_labels.mpr ⟨hb.1,p_le u i⟩
    have hm' : Mixed 546 c (p u i) := (mixed_rep hr).mpr hm
    rcases hindices i hi hib (hD _ hl hm') with h | h <;> omega
  have two : (x=140 ∨ x=147) ∧ (y=140 ∨ y=147) ∨
      (x=140 ∨ x=147) ∧ (x+y=140 ∨ x+y=147) ∨
      (y=140 ∨ y=147) ∧ (x+y=140 ∨ x+y=147) := by
    apply Classical.byContradiction
    intro hn
    have hx' : x ≤ 161 := by omega
    have hy' : y ≤ 161 := by omega
    have px := available_unfold (Nat.mod_lt (u*x) (by decide)) (hd x hx hx')
    have py := available_unfold (Nat.mod_lt (u*y) (by decide)) (hd y hy hy')
    have pz := available_unfold (Nat.mod_lt (u*(x+y)) (by decide)) (hd (x+y) (by omega) hxy)
    rw [← exy] at py
    rw [← eyz, ← exy] at pz
    apply no_lifted hc ⟨hpos x hx hx',Nat.mod_lt _ (by decide)⟩
      ⟨hpos y hy hy',Nat.mod_lt _ (by decide)⟩
      ⟨hpos _ (by omega) hxy,Nat.mod_lt _ (by decide)⟩ pull_triple_residue px py pz
    have hin : (x≠140 ∧ x≠147) ∧ (y≠140 ∧ y≠147) ∨
        (x≠140 ∧ x≠147) ∧ (x+y≠140 ∧ x+y≠147) ∨
        (y≠140 ∧ y≠147) ∧ (x+y≠140 ∧ x+y≠147) := by omega
    rcases hin with h | h | h
    · exact Or.inl ⟨intact x hx hx' h.1,intact y hy hy' h.2⟩
    · exact Or.inr (Or.inl ⟨intact x hx hx' h.1,intact (x+y) (by omega) hxy h.2⟩)
    · exact Or.inr (Or.inr ⟨intact y hy hy' h.1,intact (x+y) (by omega) hxy h.2⟩)
  have cases : (x=7 ∧ y=140) ∨ (x=140 ∧ y=7) := by rcases two with h | h | h <;> rcases h with ⟨h₁,h₂⟩ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨exy,eyz⟩
  · exact ⟨exy.symm,by simpa [Nat.add_comm] using exy.trans eyz⟩

def sevenSupport0 : List Nat := [182,14,196,231]
def sevenSupport1 : List Nat := [182,56,105,238]

private theorem checked_indices (u : Nat) (D : List Nat)
    (h : (List.range' 1 161).all (fun i => !(decide (p u i ∈ D)) || decide (i=140 ∨ i=147)) = true) :
    ∀ i, 0 < i → i ≤ 161 → p u i ∈ D → i=140 ∨ i=147 := by
  intro i hi hb hmem
  have hh := List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
  simpa [hmem] using hh

private theorem colour_of_selected {c : Nat → Fin 6} {r : Nat}
    (h : c r = c (546-r)) : c (selected (n := 546) c r) = c r := by
  unfold selected
  split <;> simp_all

private theorem matched_outside_support {c : Nat → Fin 6} {D : List Nat} {r : Nat}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hr : r ∈ labels) (hrD : r ∉ D) : c r = c (546-r) := by
  apply Classical.byContradiction
  intro h
  exact hrD (hD r hr h)

/-- A checked shape restriction on all pullback triples transfers an
endpoint-selected colour from one folded label to another. -/
theorem forced_selected {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D : List Nat} {u r s : Nat}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    (hshape : ∀ x y, 0<x → 0<y → x+y≤161 →
      ((p u x∈D ∧ p u y∈D) ∨ (p u x∈D ∧ p u (x+y)∈D) ∨
       (p u y∈D ∧ p u (x+y)∈D)) →
      (p u x=r ∨ p u y=r ∨ p u (x+y)=r) ∧
      (p u x=s ∨ p u y=s ∨ p u (x+y)=s)) :
    c (selected (n := 546) c r) = c (selected (n := 546) c s) := by
  let d (i : Nat) := c (selected (n := 546) c (p u i))
  have hd (i : Nat) (hi : 0 < i) (hb : i≤161) : Available 546 c (p u i) (d i) := by
    have hp := rep_bounds (hpos i hi hb) (Nat.mod_lt (u*i) (by decide))
    exact selected_available hc hp.1 hp.2
  obtain ⟨x,y,hx,hy,hxy,he₁,he₂,hm⟩ := mono_two_support hc hfive hD hpos hd
  obtain ⟨hr,hs⟩ := hshape x y hx hy hxy hm
  have all (t : Nat) (ht : p u x=t ∨ p u y=t ∨ p u (x+y)=t) :
      c (selected (n := 546) c t) = d x := by
    rcases ht with ht | ht | ht
    · simp [d,ht]
    · simpa [d,ht] using he₁.symm
    · simpa [d,ht] using he₂.symm.trans he₁.symm
  exact (all r hr).trans (all s hs).symm

set_option maxRecDepth 10000 in
private theorem indices0a : ∀ i, 0 < i → i ≤ 161 → p 17 i ∈ sevenSupport0 → i=140 ∨ i=147 :=
  checked_indices _ _ (by decide)
set_option maxRecDepth 10000 in
private theorem indices0b : ∀ i, 0 < i → i ≤ 161 → p 113 i ∈ sevenSupport0 → i=140 ∨ i=147 :=
  checked_indices _ _ (by decide)
set_option maxRecDepth 10000 in
private theorem indices1a : ∀ i, 0 < i → i ≤ 161 → p 23 i ∈ sevenSupport1 → i=140 ∨ i=147 :=
  checked_indices _ _ (by decide)
set_option maxRecDepth 10000 in
private theorem indices1b : ∀ i, 0 < i → i ≤ 161 → p 29 i ∈ sevenSupport1 → i=140 ∨ i=147 :=
  checked_indices _ _ (by decide)

private theorem small_indices (u : Nat) (D : List Nat) (I : List Nat)
    (h : (List.range' 1 161).all (fun i => !(decide (p u i ∈ D)) || decide (i∈I)) = true) :
    ∀ i, 0 < i → i ≤ 161 → p u i∈D → i∈I := by
  intro i hi hb hm
  have hh := List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
  simpa [hm] using hh

private theorem forced_matched {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D : List Nat} {u r s : Nat}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hr : r ∈ labels) (hrD : r ∉ D) (hs : c s = c 546)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    (hshape : ∀ x y, 0<x → 0<y → x+y≤161 →
      ((p u x∈D ∧ p u y∈D) ∨ (p u x∈D ∧ p u (x+y)∈D) ∨
       (p u y∈D ∧ p u (x+y)∈D)) →
      (p u x=r ∨ p u y=r ∨ p u (x+y)=r) ∧
      (p u x=s ∨ p u y=s ∨ p u (x+y)=s)) :
    c r = c (546-s) := by
  have heq : c r = c (546-r) := by
    apply Classical.byContradiction
    intro h
    exact hrD (hD r hr h)
  have hforce := forced_selected hc hfive hD hpos hshape
  rw [colour_of_selected heq] at hforce
  simpa [selected,hs] using hforce

set_option maxRecDepth 10000 in
private theorem shape_a01 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 1 x∈sevenSupport0 ∧ p 1 y∈sevenSupport0) ∨ (p 1 x∈sevenSupport0 ∧ p 1 (x+y)∈sevenSupport0) ∨ (p 1 y∈sevenSupport0 ∧ p 1 (x+y)∈sevenSupport0)) →
    (p 1 x=28 ∨ p 1 y=28 ∨ p 1 (x+y)=28) ∧
    (p 1 x=14 ∨ p 1 y=14 ∨ p 1 (x+y)=14) := by
  have idx := small_indices 1 sevenSupport0 [14] (by decide)
  intro x y hx hy hz hm
  have hc : (x=14 ∧ y=14) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a03 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 3 x∈sevenSupport0 ∧ p 3 y∈sevenSupport0) ∨ (p 3 x∈sevenSupport0 ∧ p 3 (x+y)∈sevenSupport0) ∨ (p 3 y∈sevenSupport0 ∧ p 3 (x+y)∈sevenSupport0)) →
    (p 3 x=84 ∨ p 3 y=84 ∨ p 3 (x+y)=84) ∧
    (p 3 x=231 ∨ p 3 y=231 ∨ p 3 (x+y)=231) := by
  have idx := small_indices 3 sevenSupport0 [77,105] (by decide)
  intro x y hx hy hz hm
  have hc : (x=28 ∧ y=77) ∨ (x=77 ∧ y=28) ∨ (x=77 ∧ y=77) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a017 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 17 x∈sevenSupport0 ∧ p 17 y∈sevenSupport0) ∨ (p 17 x∈sevenSupport0 ∧ p 17 (x+y)∈sevenSupport0) ∨ (p 17 y∈sevenSupport0 ∧ p 17 (x+y)∈sevenSupport0)) →
    (p 17 x=119 ∨ p 17 y=119 ∨ p 17 (x+y)=119) ∧
    (p 17 x=231 ∨ p 17 y=231 ∨ p 17 (x+y)=231) := by
  have idx := small_indices 17 sevenSupport0 [140,147] (by decide)
  intro x y hx hy hz hm
  have hc : (x=7 ∧ y=140) ∨ (x=140 ∧ y=7) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a025 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 25 x∈sevenSupport0 ∧ p 25 y∈sevenSupport0) ∨ (p 25 x∈sevenSupport0 ∧ p 25 (x+y)∈sevenSupport0) ∨ (p 25 y∈sevenSupport0 ∧ p 25 (x+y)∈sevenSupport0)) →
    (p 25 x=154 ∨ p 25 y=154 ∨ p 25 (x+y)=154) ∧
    (p 25 x=196 ∨ p 25 y=196 ∨ p 25 (x+y)=196) := by
  have idx := small_indices 25 sevenSupport0 [14] (by decide)
  intro x y hx hy hz hm
  have hc : (x=14 ∧ y=14) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a0113 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 113 x∈sevenSupport0 ∧ p 113 y∈sevenSupport0) ∨ (p 113 x∈sevenSupport0 ∧ p 113 (x+y)∈sevenSupport0) ∨ (p 113 y∈sevenSupport0 ∧ p 113 (x+y)∈sevenSupport0)) →
    (p 113 x=245 ∨ p 113 y=245 ∨ p 113 (x+y)=245) ∧
    (p 113 x=231 ∨ p 113 y=231 ∨ p 113 (x+y)=231) := by
  have idx := small_indices 113 sevenSupport0 [140,147] (by decide)
  intro x y hx hy hz hm
  have hc : (x=7 ∧ y=140) ∨ (x=140 ∧ y=7) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a13 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 3 x∈sevenSupport1 ∧ p 3 y∈sevenSupport1) ∨ (p 3 x∈sevenSupport1 ∧ p 3 (x+y)∈sevenSupport1) ∨ (p 3 y∈sevenSupport1 ∧ p 3 (x+y)∈sevenSupport1)) →
    (p 3 x=210 ∨ p 3 y=210 ∨ p 3 (x+y)=210) ∧
    (p 3 x=105 ∨ p 3 y=105 ∨ p 3 (x+y)=105) := by
  have idx := small_indices 3 sevenSupport1 [35,147] (by decide)
  intro x y hx hy hz hm
  have hc : (x=35 ∧ y=35) ∨ (x=35 ∧ y=112) ∨ (x=112 ∧ y=35) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a117 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 17 x∈sevenSupport1 ∧ p 17 y∈sevenSupport1) ∨ (p 17 x∈sevenSupport1 ∧ p 17 (x+y)∈sevenSupport1) ∨ (p 17 y∈sevenSupport1 ∧ p 17 (x+y)∈sevenSupport1)) →
    (p 17 x=70 ∨ p 17 y=70 ∨ p 17 (x+y)=70) ∧
    (p 17 x=238 ∨ p 17 y=238 ∨ p 17 (x+y)=238) := by
  have idx := small_indices 17 sevenSupport1 [14] (by decide)
  intro x y hx hy hz hm
  have hc : (x=14 ∧ y=14) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a123 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 23 x∈sevenSupport1 ∧ p 23 y∈sevenSupport1) ∨ (p 23 x∈sevenSupport1 ∧ p 23 (x+y)∈sevenSupport1) ∨ (p 23 y∈sevenSupport1 ∧ p 23 (x+y)∈sevenSupport1)) →
    (p 23 x=161 ∨ p 23 y=161 ∨ p 23 (x+y)=161) ∧
    (p 23 x=105 ∨ p 23 y=105 ∨ p 23 (x+y)=105) := by
  have idx := small_indices 23 sevenSupport1 [140,147] (by decide)
  intro x y hx hy hz hm
  have hc : (x=7 ∧ y=140) ∨ (x=140 ∧ y=7) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a129 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 29 x∈sevenSupport1 ∧ p 29 y∈sevenSupport1) ∨ (p 29 x∈sevenSupport1 ∧ p 29 (x+y)∈sevenSupport1) ∨ (p 29 y∈sevenSupport1 ∧ p 29 (x+y)∈sevenSupport1)) →
    (p 29 x=203 ∨ p 29 y=203 ∨ p 29 (x+y)=203) ∧
    (p 29 x=105 ∨ p 29 y=105 ∨ p 29 (x+y)=105) := by
  have idx := small_indices 29 sevenSupport1 [140,147] (by decide)
  intro x y hx hy hz hm
  have hc : (x=7 ∧ y=140) ∨ (x=140 ∧ y=7) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

set_option maxRecDepth 10000 in
private theorem shape_a1113 : ∀ x y, 0<x → 0<y → x+y≤161 →
    ((p 113 x∈sevenSupport1 ∧ p 113 y∈sevenSupport1) ∨ (p 113 x∈sevenSupport1 ∧ p 113 (x+y)∈sevenSupport1) ∨ (p 113 y∈sevenSupport1 ∧ p 113 (x+y)∈sevenSupport1)) →
    (p 113 x=112 ∨ p 113 y=112 ∨ p 113 (x+y)=112) ∧
    (p 113 x=56 ∨ p 113 y=56 ∨ p 113 (x+y)=56) := by
  have idx := small_indices 113 sevenSupport1 [14] (by decide)
  intro x y hx hy hz hm
  have hc : (x=14 ∧ y=14) := by
    rcases hm with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x+y) (by omega) hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      omega
  rcases hc with ⟨rfl,rfl⟩ <;> decide


/-- Under the support and low-terminal hypotheses, the three high endpoints
of support 0 have a common colour. -/
theorem seven_support0_high {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546) :
    c 532 = c 350 ∧ c 350 = c 315 := by
  let d (u i : Nat) := c (selected (n := 546) c (p u i))
  have avail (u i : Nat) (hi : 0 < u*i%546) : Available 546 c (p u i) (d u i) := by
    have hb := rep_bounds hi (Nat.mod_lt (u*i) (by decide))
    exact selected_available hc hb.1 hb.2
  have h17 := two_preimages_clause hc hfive hD
    (u := 17) (d := d 17) (fun i hi hb => positive (v := 257) (by decide) hi (by omega))
    (fun i hi hb => avail 17 i (positive (v := 257) (by decide) hi (by omega))) indices0a
  have h113 := two_preimages_clause hc hfive hD
    (u := 113) (d := d 113) (fun i hi hb => positive (v := 29) (by decide) hi (by omega))
    (fun i hi hb => avail 113 i (positive (v := 29) (by decide) hi (by omega))) indices0b
  simp [d,selected,p,pull,rep,h14,h196,h231] at h17 h113
  exact ⟨h113.2.trans h17.2.symm,h17.2⟩

/-- Under the analogous hypotheses, the high endpoints of support 1 have
a common colour. -/
theorem seven_support1_high {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546) :
    c 490 = c 441 ∧ c 308 = c 441 := by
  let d (u i : Nat) := c (selected (n := 546) c (p u i))
  have avail (u i : Nat) (hi : 0 < u*i%546) : Available 546 c (p u i) (d u i) := by
    have hb := rep_bounds hi (Nat.mod_lt (u*i) (by decide))
    exact selected_available hc hb.1 hb.2
  have h23 := two_preimages_clause hc hfive hD
    (u := 23) (d := d 23) (fun i hi hb => positive (v := 95) (by decide) hi (by omega))
    (fun i hi hb => avail 23 i (positive (v := 95) (by decide) hi (by omega))) indices1a
  have h29 := two_preimages_clause hc hfive hD
    (u := 29) (d := d 29) (fun i hi hb => positive (v := 113) (by decide) hi (by omega))
    (fun i hi hb => avail 29 i (positive (v := 113) (by decide) hi (by omega))) indices1b
  simp [d,selected,p,pull,rep,h56,h105,h238] at h23 h29
  exact ⟨h23.2,h29.2⟩


/-- The five matched folded labels forced by the pullback certificates. -/
theorem seven_support0_matched {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546) :
    c 28 = c 315 ∧ c 84 = c 315 ∧ c 119 = c 315 ∧ c 154 = c 315 ∧ c 245 = c 315 := by
  have high := seven_support0_high hc hfive hD h14 h196 h231
  have h28 := forced_matched hc hfive (u := 1) (r := 28) (s := 14) hD (by decide) (by decide) h14 (fun i hi hb => positive (v := 1) (by decide) hi (by omega)) shape_a01
  have hm28 : c 28 = c 315 := h28.trans (high.1.trans high.2)
  have h84 := forced_matched hc hfive (u := 3) (r := 84) (s := 231) hD (by decide) (by decide) h231 (fun i hi hb => by rw [Nat.mod_eq_of_lt (by omega : 3*i<546)]; omega) shape_a03
  have hm84 : c 84 = c 315 := h84.trans rfl
  have h119 := forced_matched hc hfive (u := 17) (r := 119) (s := 231) hD (by decide) (by decide) h231 (fun i hi hb => positive (v := 257) (by decide) hi (by omega)) shape_a017
  have hm119 : c 119 = c 315 := h119.trans rfl
  have h154 := forced_matched hc hfive (u := 25) (r := 154) (s := 196) hD (by decide) (by decide) h196 (fun i hi hb => positive (v := 415) (by decide) hi (by omega)) shape_a025
  have hm154 : c 154 = c 315 := h154.trans high.2
  have h245 := forced_matched hc hfive (u := 113) (r := 245) (s := 231) hD (by decide) (by decide) h231 (fun i hi hb => positive (v := 29) (by decide) hi (by omega)) shape_a0113
  have hm245 : c 245 = c 315 := h245.trans rfl
  exact ⟨hm28,hm84,hm119,hm154,hm245⟩

/-- The five matched folded labels forced by the pullback certificates. -/
theorem seven_support1_matched {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546) :
    c 70 = c 441 ∧ c 112 = c 441 ∧ c 161 = c 441 ∧ c 203 = c 441 ∧ c 210 = c 441 := by
  have high := seven_support1_high hc hfive hD h56 h105 h238
  have h70 := forced_matched hc hfive (u := 17) (r := 70) (s := 238) hD (by decide) (by decide) h238 (fun i hi hb => positive (v := 257) (by decide) hi (by omega)) shape_a117
  have hm70 : c 70 = c 441 := h70.trans high.2
  have h112 := forced_matched hc hfive (u := 113) (r := 112) (s := 56) hD (by decide) (by decide) h56 (fun i hi hb => positive (v := 29) (by decide) hi (by omega)) shape_a1113
  have hm112 : c 112 = c 441 := h112.trans high.1
  have h161 := forced_matched hc hfive (u := 23) (r := 161) (s := 105) hD (by decide) (by decide) h105 (fun i hi hb => positive (v := 95) (by decide) hi (by omega)) shape_a123
  have hm161 : c 161 = c 441 := h161.trans rfl
  have h203 := forced_matched hc hfive (u := 29) (r := 203) (s := 105) hD (by decide) (by decide) h105 (fun i hi hb => positive (v := 113) (by decide) hi (by omega)) shape_a129
  have hm203 : c 203 = c 441 := h203.trans rfl
  have h210 := forced_matched hc hfive (u := 3) (r := 210) (s := 105) hD (by decide) (by decide) h105 (fun i hi hb => by rw [Nat.mod_eq_of_lt (by omega : 3*i<546)]; omega) shape_a13
  have hm210 : c 210 = c 441 := h210.trans rfl
  exact ⟨hm70,hm112,hm161,hm203,hm210⟩


/-- The five forced labels are matched, and both endpoints have colour C. -/
theorem seven_support0_pairs {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546) :
    (c 28 = c 518 ∧ c 28 = c 315) ∧ (c 84 = c 462 ∧ c 84 = c 315) ∧ (c 119 = c 427 ∧ c 119 = c 315) ∧ (c 154 = c 392 ∧ c 154 = c 315) ∧ (c 245 = c 301 ∧ c 245 = c 315) := by
  obtain ⟨h28,h84,h119,h154,h245⟩ := seven_support0_matched hc hfive hD h14 h196 h231
  exact ⟨⟨matched_outside_support hD (by decide) (by decide),h28⟩,⟨matched_outside_support hD (by decide) (by decide),h84⟩,⟨matched_outside_support hD (by decide) (by decide),h119⟩,⟨matched_outside_support hD (by decide) (by decide),h154⟩,⟨matched_outside_support hD (by decide) (by decide),h245⟩⟩

/-- The five forced labels are matched, and both endpoints have colour C. -/
theorem seven_support1_pairs {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546) :
    (c 70 = c 476 ∧ c 70 = c 441) ∧ (c 112 = c 434 ∧ c 112 = c 441) ∧ (c 161 = c 385 ∧ c 161 = c 441) ∧ (c 203 = c 343 ∧ c 203 = c 441) ∧ (c 210 = c 336 ∧ c 210 = c 441) := by
  obtain ⟨h70,h112,h161,h203,h210⟩ := seven_support1_matched hc hfive hD h56 h105 h238
  exact ⟨⟨matched_outside_support hD (by decide) (by decide),h70⟩,⟨matched_outside_support hD (by decide) (by decide),h112⟩,⟨matched_outside_support hD (by decide) (by decide),h161⟩,⟨matched_outside_support hD (by decide) (by decide),h203⟩,⟨matched_outside_support hD (by decide) (by decide),h210⟩⟩

/-- Every site in the first mark check's forced list has the common high
colour. The list is in units of seven. -/
theorem seven_support0_forced {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546) :
    ∀ i ∈ SevenColumnMarks.forced0, c (7*i) = c 315 := by
  obtain ⟨hh1,hh2⟩ := seven_support0_high hc hfive hD h14 h196 h231
  obtain ⟨⟨hp28,h28⟩,⟨hp84,h84⟩,⟨hp119,h119⟩,⟨hp154,h154⟩,⟨hp245,h245⟩⟩ :=
    seven_support0_pairs hc hfive hD h14 h196 h231
  intro i hi
  simp only [SevenColumnMarks.forced0,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- The corresponding forced-site list for the second support. -/
theorem seven_support1_forced {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546) :
    ∀ i ∈ SevenColumnMarks.forced1, c (7*i) = c 441 := by
  obtain ⟨hh1,hh2⟩ := seven_support1_high hc hfive hD h56 h105 h238
  obtain ⟨⟨hp70,h70⟩,⟨hp112,h112⟩,⟨hp161,h161⟩,⟨hp203,h203⟩,⟨hp210,h210⟩⟩ :=
    seven_support1_pairs hc hfive hD h56 h105 h238
  intro i hi
  simp only [SevenColumnMarks.forced1,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- The three colours C, c 182, and c 546 are distinct in the
central orientation c 364 = c 546, for the first support. -/
theorem seven_support0_distinct {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (h364 : c 364 = c 546) :
    c 315 ≠ c 182 ∧ c 182 ≠ c 546 ∧ c 315 ≠ c 546 := by
  obtain ⟨h28,_,_,h154,_⟩ := seven_support0_matched hc hfive hD h14 h196 h231
  refine ⟨?_,?_,?_⟩
  · intro h
    exact hc 28 154 (by decide) (by decide) (by decide) ⟨h28.trans h154.symm,by simpa using h154.trans h⟩
  · intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,by simpa using h.trans h364.symm⟩
  · intro h
    exact hc 231 315 (by decide) (by decide) (by decide) ⟨h231.trans h.symm,by simpa using h⟩

/-- The same colour distinction for the second support. -/
theorem seven_support1_distinct {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (h364 : c 364 = c 546) :
    c 441 ≠ c 182 ∧ c 182 ≠ c 546 ∧ c 441 ≠ c 546 := by
  obtain ⟨h70,h112,_,_,_⟩ := seven_support1_matched hc hfive hD h56 h105 h238
  refine ⟨?_,?_,?_⟩
  · intro h
    exact hc 70 112 (by decide) (by decide) (by decide) ⟨h70.trans h112.symm,by simpa using h112.trans h⟩
  · intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,by simpa using h.trans h364.symm⟩
  · intro h
    exact hc 105 441 (by decide) (by decide) (by decide) ⟨h105.trans h.symm,by simpa using h⟩

/-- Colour distinctions for support 0 without a central-orientation
assumption. The two central endpoints themselves have different colours. -/
theorem seven_support0_colour_constraints {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546) :
    c 315 ≠ c 182 ∧ c 315 ≠ c 364 ∧ c 182 ≠ c 546 ∧
      c 315 ≠ c 546 ∧ c 182 ≠ c 364 := by
  obtain ⟨h28,_,h119,h154,h245⟩ := seven_support0_matched hc hfive hD h14 h196 h231
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    exact hc 28 154 (by decide) (by decide) (by decide)
      ⟨h28.trans h154.symm,by simpa using h154.trans h⟩
  · intro h
    exact hc 119 245 (by decide) (by decide) (by decide)
      ⟨h119.trans h245.symm,by simpa using h245.trans h⟩
  · intro h
    exact hc 14 182 (by decide) (by decide) (by decide)
      ⟨h14.trans h.symm,by simpa using h.trans h196.symm⟩
  · intro h
    exact hc 231 315 (by decide) (by decide) (by decide)
      ⟨h231.trans h.symm,by simpa using h⟩
  · intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,by simpa using h⟩

/-- The analogous orientation-independent inequalities for support 1. -/
theorem seven_support1_colour_constraints {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546) :
    c 441 ≠ c 182 ∧ c 441 ≠ c 364 ∧ c 182 ≠ c 546 ∧
      c 441 ≠ c 546 ∧ c 182 ≠ c 364 := by
  obtain ⟨h70,h112,h161,h203,_⟩ := seven_support1_matched hc hfive hD h56 h105 h238
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    exact hc 70 112 (by decide) (by decide) (by decide)
      ⟨h70.trans h112.symm,by simpa using h112.trans h⟩
  · intro h
    exact hc 161 203 (by decide) (by decide) (by decide)
      ⟨h161.trans h203.symm,by simpa using h203.trans h⟩
  · intro h
    exact hc 56 182 (by decide) (by decide) (by decide)
      ⟨h56.trans h.symm,by simpa using h.trans h238.symm⟩
  · intro h
    exact hc 105 441 (by decide) (by decide) (by decide)
      ⟨h105.trans h.symm,by simpa using h⟩
  · intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,by simpa using h⟩

end ClassicalSchur.Reflection546
