/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Picture

/-!
# All possible cores for a fixed partition of the four holes

Include the mandatory labels. Every other active distance is the fold of
a sum of two holes in the same block. Optional labels are chosen separately
for each colour. In the actual graph their membership is determined by
the colour at that distance.
-/

namespace ClassicalSchur.Row
open ThreeSplit.Cycle Eser546.CyclicSchur.Transfer

variable {c : Colouring} {S W : List Nat} {i : Colour} {x y z : Nat}

def slots (S : List Nat) (p : List Colour) (i : Colour) :=
  ((S.zip p).filter (fun q => q.2 == i)).map Prod.fst

theorem slot : x ∈ slots S (S.map c) i ↔ x ∈ S ∧ c x = i := by
  induction S with
  | nil => simp [slots]
  | cons y S ih =>
    unfold slots at *
    simp only [List.map_cons,List.zip_cons_cons,List.filter_cons,beq_iff_eq]
    split
    · rw [List.map_cons,List.mem_cons,ih]
      simp only [List.mem_cons]
      grind
    · rw [ih]
      simp only [List.mem_cons]
      grind

def sums (W : List Nat) :=
  (W.flatMap fun x => (W.filter (fun y => decide (x+y < 546))).map
    (fun y => fold (x+y))).eraseDups

def optional (S W : List Nat) :=
  (sums W).filter (fun d => !(S.map fold).contains d)

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (choices xs).map (x :: ·) ++ choices xs

def possible (S : List Nat) (p : List Colour) (i : Colour) : List (List Nat) :=
  let W := slots S p i
  (choices (optional S W)).map fun L => W.map fold ++ L

def select (S : List Nat) (c : Colouring) (i : Colour) : List Nat :=
  let W := slots S (S.map c) i
  W.map fold ++ (optional S W).filter (fun d => c d == i)

def distributions (S : List Nat) (p : List Colour) : List Colour → List Form
  | [] => [[]]
  | i::is => (possible S p i).flatMap fun F =>
      (distributions S p is).map (F :: ·)

def selected (S : List Nat) (c : Colouring) : Form :=
  (List.finRange 5).map (select S c)

private theorem choose_filter (L : List Nat) (q : Nat → Bool) :
    L.filter q ∈ choices L := by
  induction L with
  | nil => simp [choices]
  | cons x xs ih =>
    rw [choices,List.filter_cons,List.mem_append]
    split
    · exact .inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact .inr ih

theorem selected_mem (S : List Nat) (c : Colouring) :
    selected S c ∈ distributions S (S.map c) (List.finRange 5) := by
  suffices ∀ is, is.map (select S c) ∈ distributions S (S.map c) is from this _
  intro is
  induction is with
  | nil => simp [distributions]
  | cons i is ih =>
    rw [List.map_cons,distributions,List.mem_flatMap]
    exact ⟨_,List.mem_map.mpr ⟨_,choose_filter _ _,rfl⟩,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

@[simp] theorem selected_part : part (selected S c) i = select S c i := by
  simp [part,selected,i.isLt]

def Admissible (S : List Nat) : Prop := ∀ x ∈ S, 0 < x ∧ x < 546

instance (S : List Nat) : Decidable (Admissible S) := by unfold Admissible; infer_instance

theorem fold_pos (h : pos x) : pos (fold x) := by unfold pos fold at *; omega

theorem fold_opp (h : pos x) : fold (opposite x) = fold x := by
  unfold pos fold opposite at *
  omega

theorem at_fold (s : Symmetric c) (h : pos x) : c (fold x) = c x := by
  unfold fold
  by_cases le : x ≤ 546-x
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega)]
    exact s _ h

theorem select_live (p : Picture S c) (sm : Admissible S)
    (h : x ∈ select S c i) : pos x ∧ c x = i := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨d,m,rfl⟩ := List.mem_map.mp h
    have e := slot.mp m
    exact ⟨fold_pos (sm _ e.1),(at_fold p.sym (sm _ e.1)).trans e.2⟩
  obtain ⟨mem,col⟩ := List.mem_filter.mp h
  refine ⟨?_,beq_iff_eq.mp col⟩
  have g := (List.mem_filter.mp mem).1
  obtain ⟨u,hu,t⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp g)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp t
  have posu := (sm u (slot.mp hu).1).1
  exact fold_pos ⟨by omega,of_decide_eq_true (List.mem_filter.mp hv).2⟩

theorem select_hit (p : Picture S c) (sm : Admissible S)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (eq : x+y+z = 546)
    (cx : c x = i) (cy : c y = i) (cz : c z = i) :
    fold x ∈ select S c i := by
  have px : pos x := ⟨hx,by omega⟩
  have col := (at_fold p.sym px).trans cx
  apply List.mem_append.mpr
  by_cases known : fold x ∈ S.map fold
  · obtain ⟨d,hd,e⟩ := List.mem_map.mp known
    have k : c d = i := by rw [← at_fold p.sym (sm d hd),e,col]
    exact .inl (List.mem_map.mpr ⟨_,slot.mpr ⟨hd,k⟩,e⟩)
  have nx : x ∉ S := fun h => known (List.mem_map.mpr ⟨_,h,rfl⟩)
  have no : 546-x ∉ S := fun h => known (List.mem_map.mpr ⟨_,h,fold_opp px⟩)
  have ok := p.allowedGap x y z hx hy hz eq (cx.trans cy.symm) (cx.trans cz.symm)
  have both : y ∈ S ∧ z ∈ S := by unfold allowed at ok; grind
  right
  refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr col⟩
  refine List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ?_,by simp [known]⟩
  refine List.mem_flatMap.mpr ⟨_,slot.mpr ⟨both.1,cy⟩,?_⟩
  refine List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨slot.mpr ⟨both.2,cz⟩,
    decide_eq_true (by omega)⟩,?_⟩
  change fold (y+z) = fold x
  rw [show y+z = opposite x by unfold opposite; omega,fold_opp px]

theorem signed_of_fold (hx : pos x) (h : fold x ∈ W) : x ∈ signed W := by
  by_cases le : x ≤ 546-x
  · rw [fold,Nat.min_eq_left le] at h
    exact List.mem_append.mpr (.inl h)
  apply List.mem_append.mpr
  right
  exact List.mem_map.mpr ⟨_,h,by unfold opposite fold pos at *; omega⟩

theorem Picture.model (p : Picture S c) (sm : Admissible S) :
    Model c (selected S c) := by
  refine ⟨p.sym,?_⟩
  intro i
  rw [selected_part]
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact select_live p sm h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨py,cy⟩ := select_live p sm hy
    exact ⟨py.opp,(p.sym _ py).trans cy⟩
  intro x y ln
  obtain ⟨px,py,ne,cx,cy,e⟩ := ln
  apply signed_of_fold px
  by_cases lt : x < y
  · have de : x + gap x y + opposite y = 546 := by
      unfold gap opposite pos at *
      omega
    exact select_hit p sm px.1 (gap_pos px.2 py.2 ne).1 py.opp.1 de cx e
      ((p.sym _ py).trans cy)
  have pg := gap_pos px.2 py.2 ne
  have de : opposite x + y + opposite (gap x y) = 546 := by
    unfold gap opposite pos at *
    omega
  rw [← fold_opp px]
  exact select_hit p sm px.opp.1 py.1 pg.opp.1 de
    ((p.sym _ px).trans cx) cy ((p.sym _ pg).trans e)

end ClassicalSchur.Row
