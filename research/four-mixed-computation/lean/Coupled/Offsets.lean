/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Eight

/-!
# Realise the eight-offset template

Write q = 182. Choose the sign of x so that q-x is not red. A red
triangle has two occurrences of the steps ±q and ±x. Its other step
therefore belongs to ±2x or ±(q+x) unless already among those four.
If x = 455 the latter offsets repeat the original four.
-/

namespace ClassicalSchur.Coupled.Eight
open ThreeSplit.Cycle

def steps (x : Nat) := [182,364,x,546-x]
def slots (x : Nat) := List.range (if x = 455 then 4 else 8)

def val (x : Nat) : Nat → Nat
  | 0 => 182
  | 1 => 364
  | 2 => x
  | 3 => 546-x
  | 4 => shift x x
  | 5 => opposite (shift x x)
  | 6 => shift 182 x
  | 7 => opposite (shift 182 x)
  | _ => 0

def alpha (x : Nat) := gap x 182
def beta (x : Nat) := shift 182 (shift x x)
def gamma (x : Nat) := triple x

def twins (d e : Nat) := d = e ∨ d = opposite e

instance (d e : Nat) : Decidable (twins d e) := by unfold twins; infer_instance

def eligible (x u v : Nat) := u ≠ v ∧ (u ∈ steps x ∨ v ∈ steps x) ∧
  (u ∈ steps x ∨ gap v u ∈ steps x) ∧ (v ∈ steps x ∨ gap u v ∈ steps x) ∧
  ¬twins (gap u v) (alpha x)

instance (x u v : Nat) : Decidable (eligible x u v) := by unfold eligible; infer_instance

def Listed (x : Nat) :=
  (∀ u ∈ steps x, ∃ k ∈ slots x, val x k = u) ∧
    (∀ u ∈ steps x, ∀ v ∈ steps x,
      shift u v ≠ 0 → ¬twins (shift u v) (alpha x) → ∃ k ∈ slots x, val x k = shift u v)

instance (x : Nat) : Decidable (Listed x) := by unfold Listed; infer_instance

def Edges (x : Nat) : Bool := (slots x).all fun a => (slots x).all fun b =>
  decide (eligible x (val x a) (val x b) → (a,b) ∈ red ∨ (b,a) ∈ red)

def Tests (x : Nat) (L : List Edge) (d : Nat) :=
  ∀ e ∈ L, e.1 ∈ slots x → e.2 ∈ slots x →
    let u := val x e.1
    let v := val x e.2
    u ≠ v ∧ (e.1,e.2) ∉ red ∧ (e.2,e.1) ∉ red ∧
      0 < d ∧ d < 546 ∧ twins (gap u v) d

instance (x : Nat) (L : List Edge) (d : Nat) : Decidable (Tests x L d) := by
  unfold Tests
  infer_instance

def Fine (x : Nat) := Listed x ∧ Edges x = true ∧ Tests x first (alpha x) ∧
  Tests x second (beta x) ∧ Tests x third (gamma x)

instance (x : Nat) : Decidable (Fine x) := by unfold Fine; infer_instance

set_option maxHeartbeats 6000000 in
theorem table : ∀ x ∈ List.range 546, extra x → x ≠ 91 → Fine x := by
  decide +kernel

end ClassicalSchur.Coupled.Eight
