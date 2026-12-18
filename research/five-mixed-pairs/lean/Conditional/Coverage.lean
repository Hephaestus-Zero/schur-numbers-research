/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Filter
import Conditional.Shapes

/-!
# Covering every distribution by the checked catalogue

An image consists of a catalogue index, a unit with its inverse and a
renaming of the five colours. The map is applied to the symmetric graph
only, after using all the information about the omitted sites.
-/

namespace ClassicalSchur.Row

open ThreeSplit.Cycle Eser546.CyclicSchur.Transfer
open Eser546.CyclicSchur.Obstruction

structure Image where
  index : Nat
  u : Nat
  v : Nat
  perm : List Colour

def Image.rename (w : Image) (i : Colour) := w.perm[i.val]?.getD 0

def Relates (B C : Form) (w : Image) : Prop :=
  Inverse w.u w.v ∧ Injects w.rename ∧
    ∀ j ∈ List.finRange 5, ∃ i ∈ List.finRange 5,
      w.rename i = j ∧ Matches w.u w.v (part B i) (part C j)

instance (B C : Form) (w : Image) : Decidable (Relates B C w) := by
  unfold Relates
  infer_instance

def Image.maps (w : Image) (B : Form) : Bool :=
  match catalogue[w.index]? with
  | none => false
  | some C => decide (Relates B C w)

theorem Model.contra {c : Colouring} {B : Form} {w : Image}
    (m : Model c B) (h : w.maps B = true) : False := by
  unfold Image.maps at h
  split at h
  · contradiction
  next C get =>
    obtain ⟨inv,inj,eq⟩ := of_decide_eq_true h
    apply all_impossible C (List.mem_of_getElem? get) (fun x => w.rename (liftColour c w.v x))
    constructor
    · exact fun x hx => congrArg _ (symm_lift inv m.sym x hx)
    intro j
    obtain ⟨i,_,rfl,matchAt⟩ := eq j (List.mem_finRange _)
    have k := (m.core i).lift inv matchAt
    constructor
    · intro d hd
      have a := k.known _ hd
      exact ⟨a.1,congrArg _ a.2⟩
    intro x y lnk
    obtain ⟨px,py,ne,cx,cy,e⟩ := lnk
    exact k.first x y ⟨px,py,ne,inj _ _ cx,inj _ _ cy,inj _ _ e⟩

def closed (S : List Nat) (R : List Demand) (W : List Image) : Bool :=
  decide (Admissible S ∧ S.length = 4) && R.all (fun d => d.correct S) &&
    patterns.all fun p =>
      (distributions S p (List.finRange 5)).all fun B =>
        !(pass S R B) || W.any (fun w => w.maps B)

theorem close {S : List Nat} {R : List Demand} {W : List Image}
    (ck : closed S R W = true) (five : FiveBound) : ¬graph S := by
  rintro ⟨f,L,proj⟩
  simp only [closed,Bool.and_eq_true,decide_eq_true_eq] at ck
  obtain ⟨⟨⟨sm,len⟩,ok⟩,all⟩ := ck
  obtain ⟨c,p,mem⟩ := (picture proj five).normal len
  have h := List.all_eq_true.mp (List.all_eq_true.mp all _ mem) _ (selected_mem S c)
  rw [p.passes sm ok] at h
  have images : W.any (fun w => w.maps (selected S c)) = true := by simpa using h
  obtain ⟨w,_,yes⟩ := List.any_eq_true.mp images
  exact (p.model sm).contra yes

end ClassicalSchur.Row
