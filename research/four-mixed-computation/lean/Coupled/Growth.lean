/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Joined
import Coupled.Budget

/-!
# Palette-dependent covers and equality tests

A local bound may improve when the palette omits a target colour.
At equality, an odd regular degree on an odd set is impossible, and
certain costs force a fixed translate at every vertex.
-/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit.Cycle Eight

def fits (n : Nat) : Bool := n%6 == 0 || n%7 == 0 || n%13 == 0

theorem period {x n : Nat} (hx : extra x) (h : n*x%546 = 0) :
    fits n = true := by
  obtain ⟨u,_,step⟩ := normalize hx
  have e : n * scale u x % 546 = 0 := by
    unfold scale
    rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm n u,Nat.mul_assoc,Nat.mul_mod u,h]
    simp
  generalize scale u x = d at e step
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at step
  simp only [fits,Bool.or_eq_true,beq_iff_eq]
  rcases step with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> omega

structure Spec where
  mono : Nat
  partner : Nat
  free : Bool
  charge : List Colour → Nat
  silent : List Colour → Bool
  stiff : List Colour → Bool
  admissible : Nat → Bool

def free : Spec := ⟨2,5,true,fun _ => 0,fun _ => true,fun _ => false,fits⟩

def single (j : Colour) : Spec :=
  ⟨3,8,false,fun A => if A.contains j then 2 else 1,fun A => !(A.contains j),
    fun A => A.contains j,fits⟩

def joint (t : Signals) : Spec := ⟨3,8,false,t.loss,t.silent,t.stiff,fits⟩

abbrev Book := Colour → Spec

structure Has (c : Colouring) (i : Colour) (s : Spec) : Prop where
  mono : Bound c [i] s.mono
  free : s.free = true → Clean c i
  partner : ∀ j, Clean c j → Bound c [i,j] s.partner
  silent : ∀ A X, Clique c A X → s.silent A = true → Disjoint c i X
  degree : ∀ A X h B n, Clique c A X → h ∈ X →
    (∀ j ∈ A, j ≠ i → j ∈ B) → Bound c B n →
    (nbr c X h i).length ≤ s.charge A+n
  equality : ∀ A X B n, Clique c A X → (∀ j ∈ A, j ≠ i → j ∈ B) → Bound c B n →
    s.stiff A = true → (∀ h ∈ X, s.charge A + n ≤ (nbr c X h i).length) →
    s.admissible X.length = true

def sharp (r : Book) (A : List Colour) (d : Colour → Nat) (n : Nat) :=
  A.all fun i => (!(r i).stiff A || (r i).admissible n) && (n%2 == 0 || d i%2 == 0)

def count (r : Book) (A : List Colour) (d : Colour → Nat) :=
  let n := 1 + (A.map d).sum
  if sharp r A d n then n else n-1

def trim (r : Book) (i j : Colour) (n : Nat) :=
  let n := if (r i).silent [i,j] && (r j).silent [i,j] then min n 6 else n
  let n := if (r i).free then min n (r j).partner else n
  if (r j).free then min n (r i).partner else n

def capacity (r : Book) : Nat → List Colour → Nat
  | 0, _ => 1
  | k+1, A =>
    let n := count r A fun i => (r i).charge A + capacity r k (A.erase i)
    match A with
    | [] => 1
    | [i] => (r i).mono
    | [i,j] => trim r i j n
    | _ => n

def pattern (a b g u v : Colour) (i : Colour) : Spec :=
  if i = 0 then joint ⟨a,b,g⟩ else if i = 1 then single u else
    if i = 2 then single v else free

end ClassicalSchur.Coupled.Growth
