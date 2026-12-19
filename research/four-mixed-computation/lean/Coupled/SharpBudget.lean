/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Sharp
import Coupled.Partition

/-! # Eliminate equality at three colours

A passive colour would tile a set of size 22 + 3e by triangles.
If all colours are active, the 31 points are closed under a nonzero
step in a circle of order 546.
-/
namespace ClassicalSchur.Coupled
open ThreeSplit.Cycle

variable {c : Colouring} {p : Plan} {A : List Colour}

theorem Valid.tight_three (v : Valid c p) : Limit c p 3 21 0 3 := by
  intro A nd len X cl
  simp only [Nat.zero_mul,Nat.add_zero]
  let B (i : Colour) := 6 + 2*p.arrows (A.erase i)
  let cost (i : Colour) := 1 + p.on A i + B i
  have rest (i : Colour) : ∀ j ∈ A, j ≠ i → j ∈ A.erase i :=
    fun _ hj ne => (List.mem_erase_of_ne ne).mpr hj
  have pair (i : Colour) (hi : i ∈ A) : Bound c (A.erase i) (B i) := by
    have hl : (A.erase i).length = 2 := by rw [List.length_erase_of_mem hi,len]
    unfold B
    generalize A.erase i = L at *
    match L with
    | [j,k] => exact v.sharp j k
    | [] | [_] | _::_::_::_ => simp at hl
  have sum : Coupled.total A cost = 21 + 3*p.arrows A := by
    unfold cost B
    rw [total.add,total.add,total.add,total.fixed,total.fixed,total.mul,repeat_arrows nd,len]
    change 3*1 + p.arrows A + (3*6 + 2*((3-2)*p.arrows A)) = _
    omega
  apply Nat.le_of_not_lt
  intro gt
  have tight (h : Nat) (hh : h ∈ X) : X.length = 22 + 3*p.arrows A ∧
      ∀ i ∈ A, cost i ≤ (nbr c X h i).length := by
    have top := count_cover A (X.erase h) (fun i x => decide (c (gap h x) = i)) cost
      (by
        intro x hx
        have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
        exact ⟨_,cl.edge _ hh _ (List.mem_of_mem_erase hx) ne,decide_eq_true rfl⟩)
      (by
        intro i hi
        have e := v.degree cl hh (rest i) (pair i hi)
        have one : p.fee i ≤ 1 := by
          rcases v.info i with ⟨f,_⟩|⟨f,_⟩ <;> omega
        change (nbr c X h i).length ≤ 1 + p.on A i + B i
        omega)
    have le : (X.erase h).length ≤ Coupled.total A cost := top.1
    rw [List.length_erase_of_mem hh] at le
    refine ⟨by omega,top.2 ?_⟩
    change Coupled.total A cost ≤ _
    rw [List.length_erase_of_mem hh]
    omega
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X (fun nil => by simp [nil] at gt)
  have size := (tight h hh).1
  have on (i : Colour) (hi : i ∈ A) : p.on A i ≠ 0 := by
    intro off
    have tile := (v.low cl off).tiles v.sym cl (rest i) (pair i hi) (by
      intro x hx
      have := (tight x hx).2 i hi
      unfold cost at this
      omega)
    omega
  have all : p.arrows A = 3 := by
    change Coupled.total A (p.on A) = 3
    rw [total.congr (g := fun _ => 1) (fun i hi => (v.high (on i hi)).2.1),total.fixed,len]
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil A (fun nil => by simp [nil] at len)
  obtain ⟨d,pin,_⟩ := v.active_pin (on i hi)
  have step := card_step (d := d) cl.nd cl.small (by
    intro x hx
    have e := (tight x hx).2 i hi
    unfold cost at e
    rw [(v.high (on i hi)).2.1] at e
    exact (covered_degree cl hx pin.cut (rest i) (pair i hi)).2 e d (by simp))
  rw [show X.length = 31 by omega] at step
  have := pin.low
  have := pin.high
  omega

theorem Valid.tight_five (v : Valid c p) : Limit c p 5 426 5 22 :=
  v.raise (v.raise v.tight_three)

theorem Valid.tight_total (v : Valid c p) :
    546 ≤ 426 + 5*p.marks (List.finRange 5) + 22*p.arrows (List.finRange 5) := by
  have all := v.tight_five (List.finRange 5) (List.nodup_finRange _) (by simp)
    (List.range 546) ⟨List.nodup_range,fun _ h => List.mem_range.mp h,
      fun _ _ _ _ _ => List.mem_finRange _⟩
  simpa only [List.length_range] using all

end ClassicalSchur.Coupled
