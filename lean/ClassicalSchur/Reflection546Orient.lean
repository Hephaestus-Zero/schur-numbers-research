/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Core

namespace ClassicalSchur.Reflection546
open MixedPairCore

private theorem ite_when {p : Prop} [Decidable p] (h : p) {α : Sort _} {x y : α} :
    (if p then x else y) = x := by
  simp [h]


def options (D : List Nat) : List (List Nat) :=
  match D with
  | [] => [[]]
  | a :: rest => (options rest).map (a :: ·) ++ (options rest).map ((546-a) :: ·)

def sites (S : List Nat) (a : Nat) : List Nat :=
  if a ∈ S then [a] else if 546-a ∈ S then [546-a] else [a,546-a]

def containsSum (S : List Nat) : Bool :=
  S.any fun a => S.any fun b => S.contains (a+b)

def checkTriple (S : List Nat) (u x y z : Nat) : Bool :=
  if 0 < x ∧ 0 < y ∧ x+y=z ∧ z≤161 then
    containsSum (sites S (p u x) ++ sites S (p u y) ++ sites S (p u z))
  else true

def orientOK (S : List Nat) (v u : Nat) : Bool :=
  let I := S.map (p v)
  I.all fun i => I.all fun j =>
    checkTriple S u i j (i+j) && checkTriple S u (j-i) i j

theorem nonendpoint_selection {c : Nat → Fin 6} (hc : Proper 546 c) :
    ∀ D : List Nat, D ⊆ labels → ∃ S ∈ options D,
      (∀ s ∈ S, c s ≠ c 546) ∧ (∀ a ∈ D, a ∈ S ∨ 546-a ∈ S) := by
  intro D
  induction D with
  | nil => exact fun _ => ⟨[],by simp [options],by simp,by simp⟩
  | cons a D ih =>
    intro hD
    obtain ⟨S,hS,hE,hcover⟩ := ih (fun x hx => hD (List.mem_cons_of_mem a hx))
    have ha := mem_labels.mp (hD (List.mem_cons_self))
    by_cases h : c a = c 546
    · have h' : c (546-a) ≠ c 546 := by
        intro he
        have hs : a+(546-a)=546 := by omega
        exact hc a (546-a) (by omega) (by omega) (by omega)
          ⟨h.trans he.symm,by simpa [hs] using he⟩
      refine ⟨(546-a)::S, ?_, ?_, ?_⟩
      · simp only [options,List.mem_append,List.mem_map]
        exact Or.inr ⟨S,hS,rfl⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | he
        · exact h'
        · exact hE s he
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | he
        · exact Or.inr List.mem_cons_self
        · exact (hcover b he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · refine ⟨a::S, ?_, ?_, ?_⟩
      · simp only [options,List.mem_append,List.mem_map]
        exact Or.inl ⟨S,hS,rfl⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | he
        · exact h
        · exact hE s he
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | he
        · exact Or.inl List.mem_cons_self
        · exact (hcover b he).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

private theorem sites_bounds {a : Nat} (ha : a ∈ labels) (S : List Nat) :
    ∀ s ∈ sites S a, 0 < s ∧ s < 546 := by
  have he := mem_labels.mp ha
  intro s hs
  have hs' : s=a ∨ s=546-a := by
    unfold sites at hs
    by_cases h : a ∈ S
    · simp [h] at hs
      exact Or.inl hs
    · by_cases h' : 546-a ∈ S
      · exact Or.inr (by simpa [h,h'] using hs)
      · simpa [h,h'] using hs
  omega

/-- If every triple with at least two selected labels contains an ordinary
sum among retained sites, this orientation cannot occur. -/
theorem forbid_orientation {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {v u : Nat} (huv : v*u%546=1) (hok : orientOK S v u = true) : False := by
  classical
  have hpos (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : 0 < u*i%546 := by
    apply positive (v := v) (by rwa [Nat.mul_comm]) hi
    omega
  have hl (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : p u i ∈ labels := by
    have h := rep_bounds (hpos i hi hi') (Nat.mod_lt _ (by decide : 0 < 546))
    exact mem_labels.mpr ⟨h.1,p_le u i⟩
  let I := S.map (p v)
  let s (a : Nat) := if a ∈ S then a else if 546-a ∈ S then 546-a else a
  let d (i : Nat) := c (s (p u i))
  have information (a : Nat) (ha : a ∈ labels) :
      Available 546 c a (c (s a)) ∧ ∀ z ∈ sites S a, c z = c (s a) := by
    by_cases h : a ∈ S
    · simp [h,sites,s,Available,hE]
    by_cases h' : 546-a ∈ S
    · simp [h,h',sites,s,Available,hE]
    have hclean : c a = c (546-a) := by
      apply Classical.byContradiction
      intro hmix
      exact (hcover a (hD a ha hmix)).elim h h'
    have hne : c a ≠ c 546 := by
      intro he
      have hh := mem_labels.mp ha
      have hsum : a+(546-a)=546 := by omega
      exact hc a (546-a) (by omega) (by omega) (by omega)
        ⟨hclean,by rw [hsum,← hclean,he]⟩
    simp [sites,s,h,h',Available,hne,hclean.symm]
  have hd (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : Available 546 c (p u i) (d i) :=
    (information _ (hl i hi hi')).1
  obtain ⟨x,y,hx,hy,hxy,exy,eyz⟩ := pull_mono hfive hd
  have hz : 0 < x+y := by omega
  have hxi : x ≤ 161 := by omega
  have hyi : y ≤ 161 := by omega
  have lowInfo (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) (hm : i ∉ I) :
      c (u*i%546) = c (546-u*i%546) := by
    have hh : u*i%546 < 546 := Nat.mod_lt _ (by decide)
    apply Classical.byContradiction
    intro he
    have hD' := hD (p u i) (hl i hi hi') ((mixed_rep hh).mpr he)
    have ev := inverse huv (i := i) (by omega)
    rcases hcover (p u i) hD' with ea | ea
    · exact hm (List.mem_map.mpr ⟨p u i,ea,ev⟩)
    · have ha := mem_labels.mp (hl i hi hi')
      have hneg : p v (546-p u i) = p v (p u i) := by
        have hfold : p 1 (546-p u i) = p u i := by
          change min (1 * (546-p u i) % 546) (546 - 1 * (546-p u i) % 546) = p u i
          have h1 := p_le u i
          have h2 := (mem_labels.mp (hl i hi hi')).1
          rw [Nat.one_mul,Nat.mod_eq_of_lt (by omega), Nat.min_eq_right (by omega)]
          omega
        calc
          _ = p v (p 1 (546-p u i)) := by rw [p_mul,Nat.mul_one]
          _ = _ := by rw [hfold]
      exact hm (List.mem_map.mpr ⟨546-p u i,ea,hneg.trans ev⟩)
  have useTriple (ht : checkTriple S u x y (x+y) = true) : False := by
    have ok : 0 < x ∧ 0 < y ∧ x+y=x+y ∧ x+y≤161 := ⟨hx,hy,rfl,hxy⟩
    rw [checkTriple,ite_when ok] at ht
    simp only [containsSum,List.any_eq_true,List.contains_iff_mem] at ht
    let W := sites S (p u x) ++ sites S (p u y) ++ sites S (p u (x+y))
    obtain ⟨a,ha,b,hb,hab⟩ := ht
    have allW (j : Nat) (hj : j ∈ W) : 0 < j ∧ j < 546 ∧ c j = d x := by
      simp only [W,List.mem_append] at hj
      rcases hj with (h | h) | h
      · exact ⟨(sites_bounds (hl x hx hxi) S j h).1,(sites_bounds (hl x hx hxi) S j h).2,
          (information _ (hl x hx hxi)).2 j h⟩
      · exact ⟨(sites_bounds (hl y hy hyi) S j h).1,(sites_bounds (hl y hy hyi) S j h).2,
          ((information _ (hl y hy hyi)).2 j h).trans exy.symm⟩
      · exact ⟨(sites_bounds (hl _ hz hxy) S j h).1,(sites_bounds (hl _ hz hxy) S j h).2,
          ((information _ (hl _ hz hxy)).2 j h).trans (exy.trans eyz).symm⟩
    have ha' := allW a ha
    have hb' := allW b hb
    have hz' := allW (a+b) hab
    exact hc a b ha'.1 hb'.1 (by omega) ⟨ha'.2.2.trans hb'.2.2.symm,hb'.2.2.trans hz'.2.2.symm⟩
  have find (i j : Nat) (hi : i ∈ I) (hj : j ∈ I) :
      checkTriple S u i j (i+j) = true ∧ checkTriple S u (j-i) i j = true := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp hok i hi) j hj
    simpa using h
  have twoIntact (h :
      (x ∉ I ∧ y ∉ I) ∨ (x ∉ I ∧ x+y ∉ I) ∨ (y ∉ I ∧ x+y ∉ I)) : False := by
    have xa : 0 < u*x%546 ∧ u*x%546 < 546 := ⟨hpos x hx hxi,Nat.mod_lt _ (by decide)⟩
    have ya : 0 < u*y%546 ∧ u*y%546 < 546 := ⟨hpos y hy hyi,Nat.mod_lt _ (by decide)⟩
    have za : 0 < u*(x+y)%546 ∧ u*(x+y)%546 < 546 := ⟨hpos _ hz hxy,Nat.mod_lt _ (by decide)⟩
    have px := available_unfold xa.2 (hd x hx hxi)
    have py := available_unfold ya.2 (hd y hy hyi)
    have pz := available_unfold za.2 (hd _ hz hxy)
    rw [← exy] at py
    rw [← eyz,← exy] at pz
    apply no_lifted hc xa ya za pull_triple_residue px py pz
    rcases h with h | h | h
    · exact Or.inl ⟨lowInfo x hx hxi h.1,lowInfo y hy hyi h.2⟩
    · exact Or.inr (Or.inl ⟨lowInfo x hx hxi h.1,lowInfo _ hz hxy h.2⟩)
    · exact Or.inr (Or.inr ⟨lowInfo y hy hyi h.1,lowInfo _ hz hxy h.2⟩)
  by_cases hxI : x ∈ I
  · by_cases hyI : y ∈ I
    · exact useTriple (find x y hxI hyI).1
    · by_cases hzI : x+y ∈ I
      · have h := (find x (x+y) hxI hzI).2
        rw [show x+y-x=y by omega] at h
        apply useTriple
        have ok₁ : 0 < y ∧ 0 < x ∧ y+x=x+y ∧ x+y≤161 := ⟨hy,hx,Nat.add_comm y x,hxy⟩
        have ok₂ : 0 < x ∧ 0 < y ∧ x+y=x+y ∧ x+y≤161 := ⟨hx,hy,rfl,hxy⟩
        rw [checkTriple,ite_when ok₁] at h
        rw [checkTriple,ite_when ok₂]
        simp only [containsSum, List.any_eq_true, List.contains_iff_mem, List.mem_append] at h ⊢
        obtain ⟨a,ha,b,hb,hab⟩ := h
        exact ⟨a,ha.imp Or.symm id,b,hb.imp Or.symm id,hab.imp Or.symm id⟩
      · exact twoIntact (Or.inr (Or.inr ⟨hyI,hzI⟩))
  · by_cases hyI : y ∈ I
    · by_cases hzI : x+y ∈ I
      · exact useTriple (by simpa only [show x+y-y=x by omega] using (find y (x+y) hyI hzI).2)
      · exact twoIntact (Or.inr (Or.inl ⟨hxI,hzI⟩))
    · exact twoIntact (Or.inl ⟨hxI,hyI⟩)

end ClassicalSchur.Reflection546
