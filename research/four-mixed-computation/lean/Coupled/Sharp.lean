/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Distinct

/-! # A sharper two-colour estimate for singleton marks

If red can have intersecting triangles but blue cannot, four red
neighbours force the step d to be present. Nine vertices would then be
closed under this step, and 9d cannot vanish at an active mark.
-/
namespace ClassicalSchur.Coupled

open ThreeSplit.Cycle

variable {c : Colouring} {i j : Colour} {X : List Nat} {d h : Nat} {p : Plan}
  {A : List Colour}

theorem Valid.active_pin (v : Valid c p) (on : p.on A i ≠ 0) :
    ∃ d, Pin c i d ∧ d ≠ 182 := by
  rcases v.info i with ⟨_,e,_⟩|⟨_,d,g,e⟩
  · simp [Plan.on,e] at on
  refine ⟨d,g,?_⟩
  intro eq
  simp [Plan.on,e,target,eq] at on

private theorem forced_step (s : Symmetric c) (live : Pin c i d) (quiet : Disjoint c j X)
    (cl : Clique c [i,j] X) (hh : h ∈ X) (big : 4 ≤ (nbr c X h i).length) :
    shift h d ∈ X := by
  apply Classical.byContradiction
  intro absent
  apply Nat.not_le_of_gt big
  refine three_at s quiet cl ⟨shift h (546-d),shift h (546-2*d),?_⟩
  intro x hx y hy ne e
  have t := live.path s (link_of_nbr cl hh hx hy ne e)
  have fit (z : Nat) (m : z ∈ nbr c X h i) :
      shift h (gap h z) = z ∧ gap h z ≠ d := by
    have mz := ((mem_nbr cl.nd).mp m).1
    have eq := shift_gap (cl.small h hh) (cl.small z mz)
    exact ⟨eq,fun g => absent (by rw [← g,eq]; exact mz)⟩
  obtain ⟨u,a⟩ := fit _ hx
  have b := (fit _ hy).2
  have k : gap h x = 546-d ∨ gap h x = 546-2*d := by
    unfold Path Near at t; grind
  rcases k with k|k
  · left; rw [← k,u]
  · right; rw [← k,u]

private theorem eight_one (v : Valid c p) (cl : Clique c [i,j] X)
    (live : p.on [i,j] i ≠ 0) (off : p.on [i,j] j = 0) : X.length ≤ 8 := by
  obtain ⟨d,g,ne⟩ := v.active_pin live
  have quiet := v.low cl off
  have high := v.pair i j X cl
  have e := (v.high live).2.1
  simp only [Plan.arrows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,e,off] at high
  apply Nat.le_of_not_lt
  intro big
  have sz : X.length = 9 := by omega
  have step := card_step (d := d) cl.nd cl.small (by
    intro h hh
    have k := quiet.degree v.sym cl hh (by simp_all) (v.mono i)
    have := both cl hh
    exact forced_step v.sym g quiet cl hh (by omega))
  rw [sz] at step
  have := g.low
  have := g.high
  omega

private theorem ten_both (v : Valid c p) (cl : Clique c [i,j] X)
    (a : p.on [i,j] i ≠ 0) (b : p.on [i,j] j ≠ 0) : X.length ≤ 10 := by
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨d,pin,_⟩ := v.active_pin a
  obtain ⟨e,pin',_⟩ := v.active_pin b
  have point (h : Nat) (hh : h ∈ X) : X.length = 11 ∧ shift h d ∈ X := by
    have l := covered_degree cl hh pin.cut (by simp_all) (v.mono j)
    have r : (nbr c X h j).length ≤ 5 :=
      (covered_degree cl hh pin'.cut (by simp_all) (v.mono i)).1
    have := both cl hh
    have m : (nbr c X h i).length ≤ 5 := l.1
    exact ⟨by omega,l.2 (by change 5 ≤ _; omega) d (by simp)⟩
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X (fun z => by simp [z] at big)
  have step := card_step (d := d) cl.nd cl.small (fun h hh => (point h hh).2)
  rw [(point h hh).1] at step
  have := pin.low
  have := pin.high
  omega

theorem Valid.sharp (v : Valid c p) (i j : Colour) :
    Bound c [i,j] (6 + 2*p.arrows [i,j]) := by
  intro X cl
  simp only [Plan.arrows,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  by_cases a : p.on [i,j] i = 0
  · by_cases b : p.on [i,j] j = 0
    · rw [a,b]
      exact six v.sym (v.low cl a) (v.low cl b) cl
    have same (k : Colour) : p.on [j,i] k = p.on [i,j] k := by
      simp [Plan.on,or_comm]
    rw [a,(v.high b).2.1]
    exact eight_one v (swap cl) (by rwa [same]) (by rwa [same])
  rw [(v.high a).2.1]
  by_cases b : p.on [i,j] j = 0
  · rw [b]
    exact eight_one v cl a b
  rw [(v.high b).2.1]
  exact ten_both v cl a b

end ClassicalSchur.Coupled
