/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.FiveMarks

/-! # A triangle obstruction for arbitrary five-colourings of cyclic distances

Either a monochromatic triangle uses three distinct unsigned distances,
or two different steps d of one colour have that colour also at 2d.
There are no hypotheses on the original word or on the number of splits.
-/

namespace ClassicalSchur.Coupled.FiveMarks
open ThreeSplit ThreeSplit.Cycle

variable {f : Nat → Colour} {a b : Nat}

def doubles (f : Nat → Colour) :=
  (List.range' 1 272).filter fun d => decide (f d = f (fold (2*d)))

theorem double_iff : a ∈ doubles f ↔ 1 ≤ a ∧ a ≤ 272 ∧ f a = f (fold (2*a)) := by
  rw [doubles,List.mem_filter,List.mem_range',decide_eq_true_eq]
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨⟨v,hv,e⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨l,r,h⟩
    exact ⟨⟨a-1,by omega,by omega⟩,h⟩

def Scalene (f : Nat → Colour) :=
  ∃ x y z, Label x ∧ Label y ∧ Label z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    f x = f y ∧ f y = f z ∧ Tri x y z

private theorem double_edge (ha : Label a) (hb : Label b)
    (col : f a = f b) (tr : Tri a a b) : a ∈ doubles f := by
  rw [double_iff]
  have := ha.1
  unfold Tri Label at *
  have eq : fold (2*a) = b := by unfold fold MixedPairCore.rep; omega
  exact ⟨this,by omega,by rw [eq,col]⟩

theorem covering (no : ¬ Scalene f) : Covers f (doubles f) := by
  intro x y z hx hy hz xy yz tr
  by_cases a : x = y
  · subst y
    exact .inl (double_edge hx hz yz tr)
  by_cases b : y = z
  · subst z
    exact .inr (double_edge hy hx xy.symm (by unfold Tri at *; omega))
  by_cases d : x = z
  · subst z
    exact .inl (double_edge hx hy xy (by unfold Tri at *; omega))
  exact (no ⟨x,y,z,hx,hy,hz,a,b,d,xy,yz,tr⟩).elim

theorem obstruction (f : Nat → Colour) :
    Scalene f ∨ ∃ a ∈ doubles f, ∃ b ∈ doubles f, a ≠ b ∧ f a = f b := by
  by_cases sc : Scalene f
  · exact .inl sc
  right
  by_cases n : (doubles f).length ≤ 5
  · exact collision_small (covering sc)
      (fun _ h => ⟨(double_iff.mp h).1,(double_iff.mp h).2.1⟩)
      (double_iff.mpr ⟨by decide,by decide,rfl⟩) n
  apply Classical.byContradiction
  intro no
  have nd : (doubles f).Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  have img := mapND nd f (fun a ha b hb e =>
    Classical.byContradiction (fun ne => no ⟨a,ha,b,hb,ne,e⟩))
  have le := img.length_le_of_subset (show (doubles f).map f ⊆ List.finRange 5
    from fun {_} _ => List.mem_finRange _)
  rw [List.length_finRange,List.length_map] at le
  exact n le

end ClassicalSchur.Coupled.FiveMarks
