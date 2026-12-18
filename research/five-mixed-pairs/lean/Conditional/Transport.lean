/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Model

/-!
# Moving a bound along a unit of the cyclic group

This operation acts only on the projected colouring. The unit and
its inverse are explicit. Reflecting a unit if needed makes it fix 182.
-/

namespace ClassicalSchur.Row
open ThreeSplit.Cycle

variable {u v x y n a b : Nat} {i j : Colour} {c : Colouring} {A B : Form}
    {F G H : List Nat}

def Inverse (u v : Nat) : Prop :=
  scale v u = 1 ∧ scale u 182 = 182 ∧ scale v 182 = 182

instance (u v : Nat) : Decidable (Inverse u v) := by unfold Inverse; infer_instance

theorem Inverse.fwd (p : Inverse u v) : ThreeSplit.Cycle.Unit u := ⟨⟨v,p.1⟩,p.2.1⟩

theorem Inverse.swap (p : Inverse u v) : Inverse v u :=
  ⟨by rw [show scale u v = scale v u by unfold scale; rw [Nat.mul_comm]]; exact p.1,
    p.2.2,p.2.1⟩

theorem Inverse.back (p : Inverse u v) (x : Nat) (h : x < 546) :
    scale v (scale u x) = x := by
  have e := p.1
  unfold scale at *
  rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_mod,e,Nat.one_mul,
    Nat.mod_mod,Nat.mod_eq_of_lt h]

def liftColour (c : Colouring) (v : Nat) : Colouring := fun d => c (scale v d)

theorem symm_lift (p : Inverse u v) (sym : Symmetric c) :
    Symmetric (liftColour c v) := by
  intro d hd
  unfold liftColour
  rw [p.swap.fwd.opp hd,sym _ (p.swap.fwd.positive hd)]

def Matches (u v : Nat) (F G : List Nat) : Prop :=
  (∀ d ∈ signed F, scale u d ∈ signed G) ∧
  (∀ d ∈ signed G, 0 < d ∧ d < 546 ∧ scale v d ∈ signed F)

instance (u v : Nat) (F G : List Nat) : Decidable (Matches u v F G) := by
  unfold Matches
  infer_instance

theorem Core.lift (k : Core c i (signed F)) (p : Inverse u v) (h : Matches u v F G) :
    Core (liftColour c v) i (signed G) := by
  constructor
  · intro d hd
    have m := h.2 _ hd
    exact ⟨⟨m.1,m.2.1⟩,(k.known _ m.2.2).2⟩
  · intro x y lnk
    have scaled := scale_link p.swap.fwd lnk
    have res := h.1 _ (k.first _ _ scaled)
    rwa [p.swap.back x lnk.1.2] at res

def FromOthers (A : Form) (v : Nat) (i : Colour) (F H : List Nat) : Prop :=
  ∀ d ∈ H, d ∈ F ∨ ∃ t ∈ List.finRange 5, t ≠ i ∧ scale v d ∈ signed (part A t)

instance (A : Form) (v : Nat) (i : Colour) (F H : List Nat) :
    Decidable (FromOthers A v i F H) := by unfold FromOthers; infer_instance

theorem Model.others (m : Model c A) (p : FromOthers A v i F H) :
    Respects (liftColour c v) i F H := by
  intro d hd e
  rcases p d hd with h|⟨t,_,ne,mem⟩
  · exact h
  exact False.elim (ne (((m.core t).known _ mem).2.symm.trans e))

def Move (A : Form) (i j : Colour) (F G H : List Nat) (u v : Nat) : Prop :=
  Inverse u v ∧ Matches u v (part A i) F ∧ Matches u v (part A j) G ∧
    FromOthers A v i F H ∧ FromOthers A v j G H

instance (A : Form) (i j : Colour) (F G H : List Nat) (u v : Nat) :
    Decidable (Move A i j F G H u v) := by unfold Move; infer_instance

theorem Model.applyPair (m : Model c A) (pair : PairLimit F G H n)
    (move : Move A i j F G H u v) (ma : Bound c [i] a) (mb : Bound c [j] b)
    (size : 2 ≤ a ∧ 2 ≤ b ∧ 2*a ≤ n ∧ 2*b ≤ n ∧ 1+a+b ≤ n) :
    Bound c [i,j] n := by
  obtain ⟨p,h,k,fi,gj⟩ := move
  obtain ⟨la,lb,aa,bb,ab⟩ := size
  have lift {t : Colour} {z : Nat} (bnd : Bound c [t] z) :
      Bound (liftColour c v) [t] z := by
    intro X cl
    suffices (X.map (scale v)).length ≤ z by simpa using this
    apply bnd
    refine ⟨mapND cl.nd _ (fun x hx y hy => p.swap.fwd.inj (cl.small _ hx) (cl.small _ hy)),
      ?_,?_⟩
    · intro x hx
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
      exact scale_lt _ _
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    rw [← scale_gap v (cl.small _ ha) (cl.small _ hb)]
    exact cl.edge _ ha _ hb (fun e => ne (e ▸ rfl))
  apply scale_bound p.fwd p.back
  exact pair (symm_lift p m.sym) ((m.core i).lift p h) ((m.core j).lift p k)
    (m.others fi) (m.others gj) (lift ma) (lift mb) la lb aa bb ab

end ClassicalSchur.Row
