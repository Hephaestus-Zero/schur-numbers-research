/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Choices

/-!
# Necessary conditions on a core distribution

Known classes must be disjoint. A monochromatic sum on three unomitted
sites is impossible. Finally every unit multiplier forces a triangle on
the corresponding progression of length 161. Each shortlist of possible
triangles is checked against all allowed circular gaps.
-/

namespace ClassicalSchur.Row

open ThreeSplit.Cycle Eser546.CyclicSchur.Transfer
open Eser546.CyclicSchur.Obstruction Eser546.CyclicSchur.Four

variable {c : Colouring} {S : List Nat} {B : Form} {i : Colour} {x y z : Nat}

def separate (B : Form) : Bool :=
  (List.finRange 5).all fun i =>
    (part B i).all fun d =>
      (List.finRange 5).all fun j => i == j || !(part B j).contains d

theorem Model.separate (m : Model c B) : Row.separate B = true := by
  simp only [Row.separate,List.all_eq_true]
  intro i _ d hd j _
  by_cases e : i = j
  · simp [e]
  have no : d ∉ part B j := by
    intro hj
    have a := (m.core i).known d (List.mem_append.mpr (.inl hd))
    have b := (m.core j).known d (List.mem_append.mpr (.inl hj))
    exact e (a.2.symm.trans b.2)
  simp [no]

def noSums (S : List Nat) (B : Form) : Bool :=
  (List.finRange 5).all fun i =>
    let W := (signed (part B i)).filter fun d => !S.contains d
    W.all fun x => W.all fun y => !W.contains (x+y)

theorem Picture.noSums (p : Picture S c) (m : Model c B) : Row.noSums S B = true := by
  unfold Row.noSums
  apply List.all_eq_true.mpr
  intro i _
  let W := (signed (part B i)).filter fun d => !S.contains d
  have info (d : Nat) (hd : d ∈ W) : pos d ∧ c d = i ∧ d ∉ S := by
    have e : d ∈ signed (part B i) ∧ d ∉ S := by simpa [W] using hd
    have o := (m.core i).known _ e.1
    exact ⟨o.1,o.2,e.2⟩
  apply List.all_eq_true.mpr
  intro a ha
  apply List.all_eq_true.mpr
  intro b hb
  have no : a+b ∉ W := by
    intro h
    obtain ⟨pa,ca,na⟩ := info a ha
    obtain ⟨pb,cb,nb⟩ := info b hb
    obtain ⟨ps,cs,ns⟩ := info _ h
    have cc := (p.sym _ ps).trans cs
    have nz : 0 < opposite (a+b) := ps.opp.1
    have ok := p.allowedGap _ _ _ pa.1 pb.1 nz (by unfold pos opposite at *; omega)
      (ca.trans cb.symm) (ca.trans cc.symm)
    unfold allowed at ok
    rw [show 546-opposite (a+b) = a+b by unfold pos opposite at *; omega] at ok
    grind
  change (!W.contains (a+b)) = true
  simp [no]

structure Demand where
  u : Nat
  v : Nat
  options : List Trio

def Demand.correct (d : Demand) (S : List Nat) : Bool :=
  d.v*d.u % 546 == 1 &&
  scan S fun x y z => decide (visible d.v x y z → captures d.options x y z)

def Demand.met (d : Demand) (B : Form) : Bool :=
  B.any fun F => d.options.any fun t =>
    F.contains t.1 && F.contains t.2.1 && F.contains t.2.2

theorem Picture.meets (p : Picture S c) (sm : Admissible S)
    (d : Demand) (ok : d.correct S = true) : d.met (selected S c) = true := by
  rw [Demand.correct,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨a,b,e,ha,hb,he,sum,ab,ae,vis⟩ := p.required _ _ ok.1
  have h := every ok.2 ha hb he sum (p.allowedGap _ _ _ ha hb he sum ab ae)
  obtain ⟨t,ht,x,y,z⟩ := of_decide_eq_true h vis
  let F := select S c (c a)
  have hit (i : Nat) (k : seen [i] a b e) : i ∈ F := by
    simp only [seen,List.mem_singleton] at k
    rcases k with rfl|rfl|rfl
    · exact select_hit p sm ha hb he sum rfl ab.symm ae.symm
    · exact select_hit p sm hb he ha (by omega) ab.symm ae.symm rfl
    · exact select_hit p sm he ha hb (by omega) ae.symm rfl ab.symm
  have member : F ∈ selected S c :=
    List.mem_map.mpr ⟨c a,List.mem_finRange _,rfl⟩
  exact List.any_eq_true.mpr ⟨_,member,List.any_eq_true.mpr ⟨_,ht,
    by simp [hit _ x, hit _ y, hit _ z]⟩⟩

def pass (S : List Nat) (R : List Demand) (B : Form) : Bool :=
  R.all (fun d => d.met B) && separate B && noSums S B

theorem Picture.passes {R : List Demand} (p : Picture S c) (sm : Admissible S)
    (ok : R.all (fun d => d.correct S) = true) :
    pass S R (selected S c) = true := by
  have m := p.model sm
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun d hd => p.meets sm d (List.all_eq_true.mp ok d hd)),m.separate⟩,
    p.noSums m⟩

end ClassicalSchur.Row
