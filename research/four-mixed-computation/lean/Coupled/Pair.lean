/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Target

/-!
# Count only the target colours present in a palette

A marked colour costs one deletion. A second deletion is needed only
if its target is a different colour of the current palette. For two
colours the corresponding clique bounds are 6, 9 and 12.
-/

namespace ClassicalSchur.Coupled
open ThreeSplit.Cycle

structure Plan where
  fee : Colour → Nat
  dest : Colour → Colour

def Plan.on (p : Plan) (A : List Colour) (i : Colour) :=
  if p.dest i ≠ i ∧ p.dest i ∈ A then 1 else 0

def Plan.marks (p : Plan) (A : List Colour) := (A.map p.fee).sum
def Plan.arrows (p : Plan) (A : List Colour) := (A.map (p.on A)).sum

structure Valid (c : Colouring) (p : Plan) : Prop where
  sym : Symmetric c
  info : ∀ i, (p.fee i = 0 ∧ p.dest i = i ∧ Clean c i) ∨
    (p.fee i = 1 ∧ ∃ d, Pin c i d ∧ p.dest i = target c i d)

variable {c : Colouring} {p : Plan} {A B : List Colour} {X : List Nat}
    {i j : Colour} {h n : Nat}

theorem Valid.mono (v : Valid c p) (i : Colour) : Bound c [i] 3 := by
  rcases v.info i with ⟨_,_,clean⟩|⟨_,d,pin,_⟩
  · exact fun X cl => Nat.le_trans (one_bound clean X cl) (by decide)
  · exact pin.mono

theorem Valid.low (v : Valid c p) (cl : Clique c A X) (off : p.on A i = 0) :
    Disjoint c i X := by
  rcases v.info i with ⟨_,_,clean⟩|⟨_,d,pin,e⟩
  · intro h hh
    refine ⟨0,0,?_⟩
    intro x hx y hy ne e
    have z := clean _ _ (link_of_nbr cl hh hx hy ne e)
    simp at z
  · apply pin.inactive v.sym cl
    simpa [Plan.on,e] using off

theorem Valid.high (v : Valid c p) (on : p.on A i ≠ 0) :
    p.fee i = 1 ∧ p.on A i = 1 ∧ ∃ d, Pin c i d := by
  rcases v.info i with ⟨_,e,_⟩|⟨f,d,pin,_⟩
  · simp [Plan.on,e] at on
  · exact ⟨f,by unfold Plan.on at *; split <;> simp_all,d,pin⟩

theorem Valid.degree (v : Valid c p) (cl : Clique c A X) (hh : h ∈ X)
    (rest : ∀ j ∈ A, j ≠ i → j ∈ B) (bound : Bound c B n) :
    (nbr c X h i).length ≤ p.fee i + p.on A i + n := by
  by_cases off : p.on A i = 0
  · rw [off,Nat.add_zero]
    rcases v.info i with ⟨e,_,clean⟩|⟨e,_⟩
    · rw [e]
      exact (covered_degree cl hh clean rest bound).1
    rw [e]
    exact (v.low cl off).degree v.sym cl hh rest bound
  obtain ⟨f,t,_,pin⟩ := v.high off
  rw [f,t]
  exact (covered_degree cl hh pin.cut rest bound).1

private theorem nine (v : Valid c p) (cl : Clique c [i,j] X)
    (lo : Disjoint c i X) {d : Nat} (hi : Pin c j d) : X.length ≤ 9 := by
  have data (h : Nat) (hh : h ∈ X) :
      X.length ≤ 10 ∧ (10 ≤ X.length → shift h d ∈ X) := by
    have b := both cl hh
    have a := lo.degree v.sym cl hh (by simp_all) (v.mono j)
    have k := covered_degree cl hh hi.cut (by simp_all) (v.mono i)
    have left : (nbr c X h j).length ≤ 5 := k.1
    refine ⟨by omega,fun he => k.2 ?_ d (by simp)⟩
    change 5 ≤ _
    omega
  by_cases big : 10 ≤ X.length
  · obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X (fun e => by simp [e] at big)
    have e := card_step (d := d) cl.nd cl.small (fun a ha => (data a ha).2 big)
    rw [Nat.le_antisymm (data h hh).1 big] at e
    have := hi.high
    have := hi.low
    omega
  omega

theorem Valid.pair (v : Valid c p) (i j : Colour) :
    Bound c [i,j] (6 + 3*p.arrows [i,j]) := by
  intro X cl
  simp only [Plan.arrows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  by_cases a : p.on [i,j] i = 0
  · by_cases b : p.on [i,j] j = 0
    · rw [a,b]
      exact six v.sym (v.low cl a) (v.low cl b) cl
    obtain ⟨_,t,_,pin⟩ := v.high b
    rw [a,t]
    exact nine v cl (v.low cl a) pin
  obtain ⟨_,t,_,pin⟩ := v.high a
  rw [t]
  by_cases b : p.on [i,j] j = 0
  · rw [b]
    exact nine v (swap cl) (v.low cl b) pin
  obtain ⟨_,u,_,pin'⟩ := v.high b
  rw [u]
  by_cases e : X = []
  · simp [e]
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X e
  have l : (nbr c X h i).length ≤ 5 := (covered_degree cl hh pin.cut (by simp_all) (v.mono j)).1
  have r : (nbr c X h j).length ≤ 5 := (covered_degree cl hh pin'.cut (by simp_all) (v.mono i)).1
  have k := both cl hh
  omega

end ClassicalSchur.Coupled
