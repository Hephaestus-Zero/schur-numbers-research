/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Model
import Conditional.Outside18

/-!
# The five surviving colours and their order of first occurrence

The assumptions are invariant under a permutation of colours. We may
renumber the colours of the four omitted endpoints in order of first
occurrence, leaving just the fifteen partitions of four positions.
-/

namespace ClassicalSchur.Row

open ThreeSplit.Cycle Eser546.CyclicSchur.Transfer Eser546.CyclicSchur.Obstruction

structure Picture (S : List Nat) (c : Colouring) : Prop where
  sym : Symmetric c
  allowedGap : ∀ x y z, 0 < x → 0 < y → 0 < z → x+y+z = 546 →
    c x = c y → c x = c z → allowed S x y z
  required : ∀ u v : Nat, v*u%546 = 1 →
    ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ x+y+z = 546 ∧
      c x = c y ∧ c x = c z ∧ visible v x y z

variable {S : List Nat} {c : Colouring} {L : Ink} {f : Paint}

theorem picture (p : Projection S f L) (five : FiveBound) :
    Picture S (fun d => without L (f d)) := by
  constructor
  · intro d hd
    exact congrArg (without L) (p.mirror _ hd).symm
  · intro x y z hx hy hz eq xy xz
    have ne := p.avoids x ⟨hx,by omega⟩
    exact p.triangles x y z hx hy hz eq
      (inj _ _ _ ne (p.avoids y ⟨hy,by omega⟩) xy)
      (inj _ _ _ ne (p.avoids z ⟨hz,by omega⟩) xz)
  intro u v inv
  obtain ⟨x,y,z,hx,hy,hz,e,xy,xz,g⟩ := slope p five inv
  exact ⟨_,_,_,hx,hy,hz,e,congrArg _ xy,congrArg _ xz,g⟩

def Injects (ρ : Colour → Colour) :=
  ∀ i j, ρ i = ρ j → i = j

instance (ρ : Colour → Colour) : Decidable (Injects ρ) := by unfold Injects; infer_instance

theorem Picture.relabel (p : Picture S c) (ρ : Colour → Colour) (h : Injects ρ) :
    Picture S (fun d => ρ (c d)) := by
  constructor
  · exact fun d hd => congrArg _ (p.sym d hd)
  · exact fun x y z a b d eq j k => p.allowedGap x y z a b d eq (h _ _ j) (h _ _ k)
  intro u v inv
  obtain ⟨x,y,z,hx,hy,hz,e,xy,xz,g⟩ := p.required u v inv
  exact ⟨_,_,_,hx,hy,hz,e,congrArg _ xy,congrArg _ xz,g⟩

def patterns : List (List Colour) :=
  [[0,0,0,0], [0,0,0,1], [0,0,1,0], [0,0,1,1], [0,0,1,2],
   [0,1,0,0], [0,1,0,1], [0,1,0,2], [0,1,1,0], [0,1,1,1],
   [0,1,1,2], [0,1,2,0], [0,1,2,1], [0,1,2,2], [0,1,2,3]]

def order (a b d e : Colour) := ([a,b,d,e] ++ List.finRange 5).eraseDups

def name (a b d e : Colour) (x : Colour) : Colour :=
  ⟨(order a b d e).idxOf x % 5,by omega⟩

set_option maxHeartbeats 4000000 in
theorem names : ∀ a b d e : Colour,
    [a,b,d,e].map (name a b d e) ∈ patterns ∧ (order a b d e).length = 5 := by
  decide +kernel

theorem inject_names (a b d e : Colour) : Injects (name a b d e) := by
  have low (x : Colour) : (order a b d e).idxOf x < (order a b d e).length :=
    List.idxOf_lt_length_iff.mpr (by simp [order])
  have less (x : Colour) : (order a b d e).idxOf x < 5 := by
    have h := low x
    rwa [(names a b d e).2] at h
  intro i j eq
  have v := congrArg Fin.val eq
  simp only [name,Nat.mod_eq_of_lt (less _)] at v
  have e1 := List.getElem_idxOf (low i)
  have e2 := List.getElem_idxOf (low j)
  rw [← e1,← e2]
  simp only [v]

theorem Picture.normal (p : Picture S c) (four : S.length = 4) :
    ∃ h, Picture S h ∧ S.map h ∈ patterns := by
  match S with
  | [a,b,d,e] =>
    let ρ := name (c a) (c b) (c d) (c e)
    refine ⟨_,p.relabel ρ (inject_names _ _ _ _),?_⟩
    exact (names (c a) (c b) (c d) (c e)).1
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at four

end ClassicalSchur.Row
