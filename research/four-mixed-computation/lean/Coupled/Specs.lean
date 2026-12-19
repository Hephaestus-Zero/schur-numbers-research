/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Palette

/-! # Three kinds of neighbourhood for the four-split calculation -/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit.Cycle Eight

variable {c : Colouring} {i j : Colour} {x d h : Nat} {A : List Colour} {X : List Nat}

theorem clean_spec (p : Clean c i) : Has c i free := by
  constructor
  · exact one_bound p
  · exact fun _ => p
  · intro j q X cl
    by_cases z : X = []
    · simp [z]
    obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ z
    have a : (nbr c X h i).length ≤ 2 :=
      (covered_degree cl hh p (by simp_all) (one_bound q)).1
    have b : (nbr c X h j).length ≤ 2 :=
      (covered_degree cl hh q (by simp_all) (one_bound p)).1
    exact Nat.le_trans (both cl hh) (by change _ ≤ 5; omega)
  · intro A X cl _ h hh
    refine ⟨0,0,?_⟩
    intro u hu v hv ne e
    have := p _ _ (link_of_nbr cl hh hu hv ne e)
    simp at this
  · exact fun _ _ _ _ _ cl hh rest b => (covered_degree cl hh p rest b).1
  · intro A X B n cl rest b stiff _
    contradiction

theorem pin_spec (s : Symmetric c) (p : Pin c i d) (ne : d ≠ 182) :
    Has c i (single (otherColour c i (triple d))) := by
  let t := otherColour c i (triple d)
  have inactive (A : List Colour) (X : List Nat) (cl : Clique c A X) (off : t ∉ A) :
      Disjoint c i X := by
    apply p.inactive s cl
    rw [target,ite_eq_right ne]
    rintro ⟨e,h⟩
    apply off
    rwa [show t = c (triple d) by unfold t otherColour; rw [ite_eq_right e]]
  constructor
  · exact p.mono
  · intro hf; contradiction
  · intro j q X cl
    by_cases z : X = []
    · simp [z]
    obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ z
    have a : (nbr c X h i).length ≤ 4 :=
      (covered_degree cl hh p.cut (by simp_all) (one_bound q)).1
    have b : (nbr c X h j).length ≤ 3 :=
      (covered_degree cl hh q (by simp_all) p.mono).1
    exact Nat.le_trans (both cl hh) (by change _ ≤ 8; omega)
  · intro A X cl off
    exact inactive A X cl (by simpa [t,single] using off)
  · intro A X h B n cl hh rest b
    change _ ≤ (if A.contains t then 2 else 1) + n
    split
    · exact (covered_degree cl hh p.cut rest b).1
    next off => exact (inactive _ _ cl (by simpa using off)).degree s cl hh rest b
  · intro A X B n cl rest b stiff all
    have hd : extra d := by
      have := p.low
      have := p.high
      unfold extra pos
      omega
    apply period hd
    apply card_step cl.nd cl.small
    intro h hh
    apply (covered_degree cl hh p.cut rest b).2 _ d (by simp)
    have hh' := all _ hh
    change (if A.contains t then 2 else 1) + n ≤ _ at hh'
    change A.contains t = true at stiff
    rw [ite_eq_left stiff] at hh'
    exact hh'

theorem joined_spec (p : Joined c i x) : Has c i (joint (signals c i x)) := by
  constructor
  · exact p.parts.mono
  · intro hc; contradiction
  · exact fun _ b => p.parts.pair b
  · exact fun _ _ cl m => p.sparse cl m
  · intro A X h B n cl hh rest b
    obtain ⟨D,cut,le,_⟩ := p.localCover cl hh
    exact Nat.le_trans (localDegree cl hh cut rest b) (Nat.add_le_add_right le n)
  intro A X B n cl rest b stiff all
  apply period p.step
  apply card_step cl.nd cl.small
  intro h hh
  obtain ⟨D,cut,_,sat⟩ := p.localCover cl hh
  apply sat stiff
  exact Nat.le_of_add_le_add_right (Nat.le_trans (all _ hh) (localDegree cl hh cut rest b))

end ClassicalSchur.Coupled.Growth
