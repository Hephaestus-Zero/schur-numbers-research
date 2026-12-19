/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.TenWord
import Coupled.OffCentre

/-! # A short additive relation if three colours were used -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit ThreeSplit.Cycle Growth GreedyEndpoint ObstructionClosure546

variable {x y a b z : Nat} {w : Nat → Fin 6}

def Related (x y : Nat) :=
  y = fold (2*x) ∨ x = fold (2*y) ∨ y = fold (triple x) ∨
    x = fold (triple y) ∨ x+y = 273

def Short (a b : Nat) :=
  Eight.twins b (shift a a) ∨ Eight.twins a (shift b b) ∨
    b = opposite (triple a) ∨ a = opposite (triple b) ∨
    a = shift b 273 ∨ shift a b = 273


instance (a b : Nat) : Decidable (Short a b) := by unfold Short; infer_instance

set_option Elab.async false
set_option maxHeartbeats 2000000

private def Line (a : Nat) := ∀ b ∈ List.range 546,
    extra b → a ≠ b → a + b ≠ 546 → ¬(offsets a b).Nodup → Short a b

private instance (a : Nat) : Decidable (Line a) := by unfold Line; infer_instance

private theorem at1 : Line 1 := by decide +kernel
private theorem at14 : Line 14 := by decide +kernel
private theorem at78 : Line 78 := by decide +kernel
private theorem at91 : Line 91 := by decide +kernel
private theorem at92 : Line 92 := by decide +kernel
private theorem at105 : Line 105 := by decide +kernel
private theorem at169 : Line 169 := by decide +kernel
private theorem at183 : Line 183 := by decide +kernel
private theorem at196 : Line 196 := by decide +kernel
private theorem at260 : Line 260 := by decide +kernel
private theorem at274 : Line 274 := by decide +kernel
private theorem at287 : Line 287 := by decide +kernel
private theorem at351 : Line 351 := by decide +kernel
private theorem at365 : Line 365 := by decide +kernel
private theorem at378 : Line 378 := by decide +kernel
private theorem at442 : Line 442 := by decide +kernel
private theorem at455 : Line 455 := by decide +kernel
private theorem at456 : Line 456 := by decide +kernel
private theorem at469 : Line 469 := by decide +kernel
private theorem at533 : Line 533 := by decide +kernel

theorem reduced : ∀ a ∈ reps, ∀ b ∈ List.range 546,
    extra b → a ≠ b → a + b ≠ 546 → ¬(offsets a b).Nodup → Short a b := by
  intro a h
  change Line a
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at1
  · exact at14
  · exact at78
  · exact at91
  · exact at92
  · exact at105
  · exact at169
  · exact at183
  · exact at196
  · exact at260
  · exact at274
  · exact at287
  · exact at351
  · exact at365
  · exact at378
  · exact at442
  · exact at455
  · exact at456
  · exact at469
  · exact at533

private theorem reflect_nd (f : Nat → Nat) {L : List Nat} (h : (L.map f).Nodup) :
    L.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x L ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun e => h.1 (List.mem_map_of_mem e),ih h.2⟩

private theorem twice (ha : extra a) : pos (shift a a) := by
  unfold extra pos at ha
  unfold pos shift
  omega

private theorem thrice (ha : extra a) : pos (triple a) := by
  unfold extra pos at ha
  unfold pos triple
  omega

private theorem times_three (u a : Nat) : scale u (triple a) = triple (scale u a) := by
  unfold scale triple
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm u 3,Nat.mul_assoc]

theorem transfer {u : Nat} (hu : ThreeSplit.Cycle.Unit u) (ha : extra a) (hb : extra b)
    (op : a + b ≠ 546) :
    (offsets a b).map (scale u) = offsets (scale u a) (scale u b) := by
  have sum : pos (shift a b) := by
    have f := ha.1
    have g := hb.1
    unfold pos shift at *
    omega
  have ids : List.range 10 = [0,1,2,3,4,5,6,7,8,9] := by decide
  simp only [offsets,ids,List.map_cons,List.map_nil,val,hu.opp (twice ha),
    hu.opp (twice hb),hu.opp sum,hu.opp ha.1,hu.opp hb.1,scale_shift]

theorem transport {u : Nat} (hu : ThreeSplit.Cycle.Unit u) (ha : extra a) (hb : extra b)
    (s : Short a b) : Short (scale u a) (scale u b) := by
  unfold Short Eight.twins at *
  rcases s with (e|e)|(e|e)|e|e|e|e <;>
    have h := congrArg (scale u) e <;>
    simp only [hu.opp (twice ha),hu.opp (twice hb),hu.opp (thrice ha),hu.opp (thrice hb),
      scale_shift,times_three,hu.fixed.2] at h <;> simp only [h,true_or,or_true]

theorem short (ha : extra a) (hb : extra b) (ne : a ≠ b) (op : a + b ≠ 546)
    (bad : ¬(offsets a b).Nodup) : Short a b := by
  obtain ⟨u,hu,m⟩ := normalize ha
  have nop : scale u a + scale u b ≠ 546 := by
    intro e
    have g : scale u a = scale u (opposite b) := by
      rw [hu.opp hb.1]; unfold opposite; omega
    have eq := hu.inj ha.1.2 hb.1.opp.2 g
    have := hb.1.2
    unfold opposite at eq; omega
  obtain ⟨v,hv,inv⟩ := hu.back
  have s := reduced _ m _ (List.mem_range.mpr (scale_lt _ _)) (hu.extra hb)
    (fun e => ne (hu.inj ha.1.2 hb.1.2 e)) nop
    (by rw [← transfer hu ha hb op]; exact fun h => bad (reflect_nd _ h))
  have t := transport hv (hu.extra ha) (hu.extra hb) s
  rwa [inv _ ha.1.2,inv _ hb.1.2] at t


end ClassicalSchur.Coupled.Ten
