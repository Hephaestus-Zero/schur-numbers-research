/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Masks

/-!
# A finite clique bound for the permitted differences in one row

The inputs can be supersets of the steps actually used. Rejecting a
larger graph is sufficient. The recursion branches on including a vertex
and omitting it, then checks both children in the kernel.
-/

namespace ClassicalSchur.Row

open ThreeSplit.Cycle

def cutAt (m : Nat) (below : List Nat → Bool) (n : Nat) : List Nat → Bool
  | [] => true
  | x::xs => if xs.length < n then true
      else below (xs.filter (fun y => m.testBit (gap x y))) && cutAt m below n xs

def atMost (m : Nat) : Nat → List Nat → Bool
  | 0 => List.isEmpty
  | n+1 => cutAt m (atMost m n) (n+1)

def Inside (m : Nat) (Y : List Nat) :=
  ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → m.testBit (gap x y) = true

def Valid (m n : Nat) (P : List Nat) :=
  ∀ Y, Y.Nodup → Y ⊆ P → Inside m Y → Y.length ≤ n

variable {m n : Nat} {P Y : List Nat}

private theorem cutAt_sound {below : List Nat → Bool}
    (ih : ∀ S, below S = true → Valid m n S)
    (h : cutAt m below (n+1) P = true) : Valid m (n+1) P := by
  induction P with
  | nil =>
    intro Y nd sub _
    exact Nat.le_trans (nd.length_le_of_subset sub) (by simp)
  | cons x xs rest =>
    intro Y nd sub inside
    rw [cutAt] at h
    split at h
    · exact Nat.le_trans (nd.length_le_of_subset sub) (by simp; omega)
    rw [Bool.and_eq_true] at h
    by_cases has : x ∈ Y
    · have small : Y.erase x ⊆ xs.filter (fun y => m.testBit (gap x y)) := by
        intro y hy
        have ne : x ≠ y := fun e => nd.not_mem_erase (a:=x) (e ▸ hy)
        have mem := List.mem_of_mem_erase hy
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp (sub mem)).resolve_left (Ne.symm ne),
          inside x has y mem ne⟩
      have lim := ih _ h.1 (Y.erase x) (nd.erase _) small
        (fun u hu v hv => inside u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv))
      rw [List.length_erase_of_mem has] at lim
      omega
    exact rest h.2 Y nd (by
      intro y hy
      exact (List.mem_cons.mp (sub hy)).resolve_left (fun e => has (e ▸ hy))) inside

theorem atMost_sound (h : atMost m n P = true) : Valid m n P := by
  induction n generalizing P with
  | zero =>
    have e : P = [] := by simpa [atMost] using h
    subst P
    intro Y nd sub _
    exact nd.length_le_of_subset sub
  | succ n ih =>
    exact cutAt_sound (fun _ => ih) h

def localBound (L : List Nat) (m n : Nat) : Bool :=
  atMost m (n-1) (L.filter (fun d => m.testBit d))

/-- Translate to zero, then count the remaining points. -/
theorem localBound_sound {X L : List Nat} (sm : ∀ x ∈ X, x < 546)
    (nd : X.Nodup) (inside : Inside m X)
    (row : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → gap x y ∈ L)
    (hn : 1 ≤ n) (h : localBound L m n = true) : X.length ≤ n := by
  by_cases empty : X = []
  · simp [empty]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ empty
  let S := (X.erase x).map (gap x)
  have sn : S.Nodup := mapND (nd.erase _) (gap x) (by
    intro u hu v hv e
    have z := congrArg (shift x) e
    rwa [shift_gap (sm _ hx) (sm _ (List.mem_of_mem_erase hu)),
      shift_gap (sm _ hx) (sm _ (List.mem_of_mem_erase hv))] at z)
  have sub : S ⊆ L.filter (fun d => m.testBit d) := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hd
    have ne : x ≠ y := fun e => nd.not_mem_erase (a:=x) (e ▸ hy)
    have mem := List.mem_of_mem_erase hy
    exact List.mem_filter.mpr ⟨row _ hx _ mem ne,inside _ hx _ mem ne⟩
  have graph : Inside m S := by
    intro a ha b hb ne
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    have mu := List.mem_of_mem_erase hu
    have mv := List.mem_of_mem_erase hv
    rw [gap_gap (sm _ hx) (sm _ mu) (sm _ mv)]
    exact inside _ mu _ mv (fun e => ne (e ▸ rfl))
  have lim := atMost_sound h S sn sub graph
  unfold S at lim
  rw [List.length_map,List.length_erase_of_mem hx] at lim
  omega

def unionBound (L E T : List Nat) (n : Nat) : Bool :=
  E.all fun a => T.all fun b => localBound L (a ||| b) n

end ClassicalSchur.Row
