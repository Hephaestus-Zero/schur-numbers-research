/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Growth

/-!
# Two directed steps away from the order-three subgroup

Use the ten slots a, -a, b, -b, 2a, -2a, a+b, -a-b, 2b, -2b.
A repeated occurrence is allowed only if the transfer lemma justifies
it. The five tests record the colours of a-b, 2a+b, a+2b, 3a and 3b.
-/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit.Cycle Growth
open Eight (Edge clear touch subsets)

def red : List Edge :=
  [(0,1),(0,3),(0,4),(0,6),(1,2),(1,5),(1,7),(2,3),(2,6),(2,8),(3,7),(3,9)]

def diff : List Edge := [(0,2),(1,3),(4,6),(5,7),(6,8),(7,9)]
def left : List Edge := [(0,7),(1,6),(2,5),(3,4)]
def right : List Edge := [(0,9),(1,8),(2,7),(3,6)]
def cubeA : List Edge := [(0,5),(1,4)]
def cubeB : List Edge := [(2,9),(3,8)]

def silent (a b c d e : Bool) := !(a || b || c || d || e)

def rate (a b c d e : Bool) : Nat :=
  if a && b && c && (d || e) then 4
  else if a && ((b && c) || (b && d) || (c && e)) then 3
  else if silent a b c d e then 1 else 2

def covers : List (List Nat) :=
  [[0,1,2,3],[0,2],[1,3],[0,1,2],[0,2,3],[0,7],[2,7],[0],[2],
   [1,3,6],[1],[3],[0,1],[0,3],[1,2],[2,3],[0,1,3],[1,2,3]]

def Works (S : List Nat) (a b c d e : Bool) : Prop :=
  let L := red.filter (touch S)
  (silent a b c d e = true → L.length ≤ 1) ∧
    ∃ D ∈ covers, D.length ≤ rate a b c d e ∧ ∀ u ∈ L, u.1 ∈ D ∨ u.2 ∈ D

instance (S : List Nat) (a b c d e : Bool) : Decidable (Works S a b c d e) := by
  unfold Works
  infer_instance

set_option maxHeartbeats 5000000 in
theorem check : ∀ S ∈ subsets (List.range 10), Works S
    (!clear S diff) (!clear S left) (!clear S right) (!clear S cubeA) (!clear S cubeB) := by
  decide +kernel

theorem raise : ∀ a b c d e f g h i j : Bool,
    (f = true ∨ a = false) → (g = true ∨ b = false) →
    (h = true ∨ c = false) → (i = true ∨ d = false) → (j = true ∨ e = false) →
    (silent f g h i j = true → silent a b c d e = true) ∧
      rate a b c d e ≤ rate f g h i j := by decide +kernel

theorem check_for {S : List Nat} {a b c d e : Bool} (mem : S ∈ subsets (List.range 10))
    (pa : a = true ∨ clear S diff = true) (pb : b = true ∨ clear S left = true)
    (pc : c = true ∨ clear S right = true) (pd : d = true ∨ clear S cubeA = true)
    (pe : e = true ∨ clear S cubeB = true) : Works S a b c d e := by
  obtain ⟨off,le⟩ := raise (!clear S diff) (!clear S left) (!clear S right)
    (!clear S cubeA) (!clear S cubeB) a b c d e (by simpa using pa)
    (by simpa using pb) (by simpa using pc) (by simpa using pd) (by simpa using pe)
  obtain ⟨len,D,dm,small,cover⟩ := check _ mem
  exact ⟨fun h => len (off h),D,dm,Nat.le_trans small le,cover⟩

def centre : Spec :=
  ⟨3,6,false,fun _ => 1,fun _ => true,fun _ => true,fun n => n % 3 == 0⟩

def double (a b c d e : Colour) : Spec :=
  ⟨3,8,false,fun A => rate (A.contains a) (A.contains b) (A.contains c) (A.contains d)
    (A.contains e),fun A => silent (A.contains a) (A.contains b) (A.contains c)
    (A.contains d) (A.contains e),fun _ => false,fits⟩

def book (a b c d e t : Colour) (i : Colour) : Spec :=
  if i = 0 then double a b c d e else if i = 1 then single t else
    if i = 2 then centre else free

end ClassicalSchur.Coupled.Ten
