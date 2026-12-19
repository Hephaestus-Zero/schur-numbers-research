/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.TenModel
import ClassicalSchur.ThreeSplitProjection

/-! # Number the ten offsets when all are distinct -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit.Cycle

def offsets (a b : Nat) := (List.range 10).map (val a b)
def index (a b u : Nat) := (offsets a b).idxOf u

variable {a b x y : Nat} {c : Colouring} {i : Colour}

theorem index_val (nd : (offsets a b).Nodup) (k : Nat) (h : k < 10) :
    index a b (val a b k) = k := by
  have g := nd.idxOf_getElem k (by simpa [offsets] using h)
  simpa [offsets,index] using g

def Chart (a b u v : Nat) : Prop :=
  ∃ e ∈ red, (val a b e.1 = u ∧ val a b e.2 = v) ∨ (val a b e.2 = u ∧ val a b e.1 = v)

theorem Chart.swap (p : Chart a b x y) : Chart a b y x := by
  obtain ⟨e,m,h|h⟩ := p
  · exact ⟨e,m,.inr h.symm⟩
  · exact ⟨e,m,.inl h.symm⟩

theorem Chart.at_index (nd : (offsets a b).Nodup) (p : Chart a b x y) :
    val a b (index a b x) = x ∧ val a b (index a b y) = y ∧
      leg (index a b x) (index a b y) := by
  obtain ⟨e,m,g⟩ := p
  obtain ⟨l,r,_⟩ := cross e m
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [index_val nd _ l,index_val nd _ r]
  · exact ⟨rfl,rfl,.inl m⟩
  · exact ⟨rfl,rfl,.inr m⟩

theorem of_arc {u v : Nat} (m : u ∈ [a,b]) (n : v ∈ [a,b]) (p : Arc x y u v) :
    Chart a b x y := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  rcases m with rfl|rfl <;> rcases n with rfl|rfl <;>
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(0,1),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(0,4),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(1,5),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(0,3),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(0,6),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(1,7),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(1,2),by decide,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨(2,6),by decide,.inl ⟨rfl,by simp [val,shift,Nat.add_comm]⟩⟩
  · exact ⟨(3,7),by decide,.inl ⟨rfl,by simp [val,shift,Nat.add_comm]⟩⟩
  · exact ⟨(2,3),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(2,8),by decide,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨(3,9),by decide,.inl ⟨rfl,rfl⟩⟩

theorem regular (s : Symmetric c) (ha : pos a) (hb : pos b) (nd : (offsets a b).Nodup)
    (arcs : ∀ x y, Link c i x y → ∃ u ∈ [a,b], ∃ v ∈ [a,b], Arc x y u v ∨ Arc y x u v) :
    Model c i a b (index a b) := by
  refine ⟨s,ha,hb,?_⟩
  intro x y ln
  obtain ⟨u,m,v,n,p⟩ := arcs _ _ ln
  apply Chart.at_index nd
  exact p.elim (of_arc m n) (fun h => (of_arc m n h).swap)

end ClassicalSchur.Coupled.Ten
