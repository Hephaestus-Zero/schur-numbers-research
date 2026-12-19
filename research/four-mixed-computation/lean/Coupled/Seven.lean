/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Lazy

/-! # Seven out of eight signed steps require at least 34 vertices -/

namespace ClassicalSchur.Coupled.Lazy.Seven
open ThreeSplit.Cycle

def steps : List Nat := [7,539,28,518,49,497,182,364]
def loop := 0 :: steps

-- Entry j counts walks ending at 7*j. The permutation below checks every entry.
def table : List Nat :=
  [27,27,12,13,30,9,9,27,9,6,9,6,10,3,3,12,0,0,12,9,6,7,9,12,3,9,
    27,9,3,12,9,6,6,9,9,0,0,6,3,0,3,6,0,0,9,9,6,6,9,12,3,9,
    27,9,3,12,9,7,6,9,12,0,0,12,3,3,10,6,9,6,9,27,9,9,30,13,12,27]

def layers : List (List Nat) := (List.range 9).map fun k =>
  (table.zipIdx.filter (fun p => k < p.1)).map (fun p => p.2 * 7)

def rest : List Nat := table.zipIdx.flatMap fun p => List.replicate (p.1-9) (p.2 * 7)

set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

theorem safe : ∀ D ∈ layers, Layer D := by decide +kernel

-- Seven low bits separate the 78 possible residues. Only the permutation
-- property of this reordering is needed, independently of how it sorts.
def radix : Nat → List Nat → List Nat
  | 0,X => X
  | n+1,X =>
    let p := fun x : Nat => Nat.testBit x n
    radix n (X.filter p) ++ radix n (X.filter (fun x => !p x))

theorem perm (n : Nat) (X : List Nat) : (radix n X).Perm X := by
  induction n generalizing X with
  | zero => exact List.Perm.refl X
  | succ n ih =>
    exact ((ih _).append (ih _)).trans (List.filter_append_perm (fun x => Nat.testBit x n) X)

def order (X : List Nat) := radix 7 X

theorem certificate : (moves loop 3).Perm (layers.flatten ++ rest) := by
  have h : order (moves loop 3) = order (layers.flatten ++ rest) := by decide +kernel
  have a : (order (moves loop 3)).Perm (moves loop 3) := perm 7 _
  rw [h] at a
  exact a.symm.trans (perm 7 _)

theorem large {X : List Nat} {h : Nat} (sm : ∀ x ∈ X, x < 546) (hh : h ∈ X)
    (dense : ∀ x ∈ X, 7 ≤ inside X x steps) : 34 ≤ X.length := by
  have hi (x : Nat) (m : x ∈ X) : 8 ≤ inside X x loop := by
    have e : shift x 0 = x := by simp [shift,Nat.mod_eq_of_lt (sm x m)]
    rw [loop,head,e,ite_eq_left m]
    have := dense x m
    omega
  have h := bound sm hh hi certificate safe
  rw [show layers.length = 9 from by decide +kernel,show rest.length = 208 from by decide +kernel,
    show 8^3 = 512 from rfl] at h
  omega

end ClassicalSchur.Coupled.Lazy.Seven
