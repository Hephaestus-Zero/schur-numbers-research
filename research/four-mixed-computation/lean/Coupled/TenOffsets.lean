/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Ten

/-! # The five differences in the ten-slot template -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit.Cycle
open Eight (Edge twins)

def val (a b : Nat) : Nat → Nat
  | 0 => a
  | 1 => opposite a
  | 2 => b
  | 3 => opposite b
  | 4 => shift a a
  | 5 => opposite (shift a a)
  | 6 => shift a b
  | 7 => opposite (shift a b)
  | 8 => shift b b
  | 9 => opposite (shift b b)
  | _ => 0

def leg (i j : Nat) := (i,j) ∈ red ∨ (j,i) ∈ red
instance (i j : Nat) : Decidable (leg i j) := by unfold leg; infer_instance

def side (k : Nat) := [0,2,5,7,9].contains k

theorem cross : ∀ e ∈ red, e.1 < 10 ∧ e.2 < 10 ∧ side e.1 ≠ side e.2 := by decide +kernel

def test (a b : Nat) (L : List Edge) (d : Nat) : Prop :=
  ∀ e ∈ L, e.1 ≠ e.2 ∧ ¬leg e.1 e.2 ∧
    (val a b e.1 ≠ val a b e.2 →
      pos d ∧ twins (gap (val a b e.1) (val a b e.2)) d)

set_option maxHeartbeats 2000000 in
theorem tests {a b : Nat} (ha : pos a) (hb : pos b) :
    test a b diff (gap b a) ∧ test a b left (shift (shift a a) b) ∧
    test a b right (shift a (shift b b)) ∧ test a b cubeA (triple a) ∧
    test a b cubeB (triple b) := by
  have run (L : List Edge) (d : Nat)
      (h : ∀ e ∈ L, e.1 ≠ e.2 ∧ ¬leg e.1 e.2)
      (ar : ∀ e ∈ L, val a b e.1 ≠ val a b e.2 →
        pos d ∧ twins (gap (val a b e.1) (val a b e.2)) d) : test a b L d :=
    fun e he => ⟨(h e he).1,(h e he).2,ar e he⟩
  unfold pos at ha hb
  refine ⟨run _ _ (by decide) ?_,run _ _ (by decide) ?_,run _ _ (by decide) ?_,
    run _ _ (by decide) ?_,run _ _ (by decide) ?_⟩
  all_goals
    simp only [diff,left,right,cubeA,cubeB,List.forall_mem_cons,List.not_mem_nil,
      false_implies,implies_true,and_true,val,shift,opposite,twins,gap,triple,pos]
    repeat' first | apply And.intro | omega

end ClassicalSchur.Coupled.Ten
