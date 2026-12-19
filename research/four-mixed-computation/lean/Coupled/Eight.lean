/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Pair

/-!
# A link supported on eight offsets

Mark the eight offsets q, -q, x, -x, 2x, -2x, q+x and -q-x in this
order. Only ten edges can be red. Certain pairs of marks require one
of the three colours at q-x, q+2x and 3x to belong to the palette.

The test below finds a cover of the red edges on any allowed subset.
If only the third target is available, attaining cost two requires the
presence of mark 2, the offset x.
-/

namespace ClassicalSchur.Coupled.Eight

abbrev Edge := Nat × Nat

def red : List Edge :=
  [(0,1),(0,3),(0,6),(1,2),(1,7),(2,3),(2,4),(2,6),(3,5),(3,7)]
def first : List Edge := [(0,2),(0,7),(1,3),(1,6),(4,6),(5,7)]
def second : List Edge := [(0,5),(1,4),(2,7),(3,6)]
def third : List Edge := [(2,5),(3,4)]

def touch (S : List Nat) (e : Edge) : Bool := S.contains e.1 && S.contains e.2

def clear (S : List Nat) (F : List Edge) : Bool := !(F.any (touch S))

def rate (a b g : Bool) : Nat :=
  if a && b then (if g then 4 else 3) else if a || b || g then 2 else 1

def tight (a b g : Bool) := !a && !b && g

def covers : List (List Nat) :=
  [[0],[1],[2],[3],[0,1],[0,2],[0,3],[1,2],[1,3],[2,3],
   [0,1,2],[0,1,3],[0,2,3],[1,2,3],[0,2,7],[1,3,6],[0,1,2,3]]

def Works (S : List Nat) (a b g : Bool) : Prop :=
  let L := red.filter (touch S)
  (a = false → b = false → g = false → L.length ≤ 1) ∧
    ∃ D ∈ covers, D.length ≤ rate a b g ∧
      (tight a b g = true → rate a b g ≤ D.length → 2 ∈ S) ∧
      ∀ e ∈ L, e.1 ∈ D ∨ e.2 ∈ D

instance (S : List Nat) (a b g : Bool) : Decidable (Works S a b g) := by
  unfold Works
  infer_instance

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | k::ks => let rest := subsets ks; rest.map (k::·) ++ rest

theorem take_subset (L : List Nat) (p : Nat → Bool) :
    L.filter p ∈ subsets L := by
  induction L with
  | nil => simp [subsets]
  | cons a L ih =>
    rw [subsets,List.filter_cons,List.mem_append]
    split
    · exact .inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact .inr ih

set_option maxHeartbeats 4000000 in
theorem check : ∀ S ∈ subsets (List.range 8), ∀ a b g : Bool,
    (a = true ∨ clear S first = true) → (b = true ∨ clear S second = true) →
    (g = true ∨ clear S third = true) → Works S a b g := by
  decide +kernel

end ClassicalSchur.Coupled.Eight
