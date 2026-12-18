/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Row

/-!
# An exact palette of triangle cores

The lists contain unsigned distances. Their signed versions need only
contain the vertices of the respective links. In particular they need
not be minimal.
-/

namespace ClassicalSchur.Row
open ThreeSplit.Cycle

abbrev Form := List (List Nat)

def part (B : Form) (i : Colour) := B[i.val]?.getD []

structure Model (c : Colouring) (B : Form) : Prop where
  sym : Symmetric c
  core : ∀ i, Core c i (signed (part B i))

def Impossible (B : Form) := ∀ c, Model c B → False

variable {c : Colouring} {X F : List Nat} {i j : Colour} {x y z a b : Nat}
  {B : Form}

theorem Core.vertices (k : Core c i F) (sym : Symmetric c)
    (lnk : Link c i x y) : x ∈ F ∧ y ∈ F ∧ gap x y ∈ F := by
  obtain ⟨px,py,ne,cx,cy,e⟩ := lnk
  have left := k.first _ _ ⟨px,py,ne,cx,cy,e⟩
  have right := k.first _ _ ⟨py,px,Ne.symm ne,cy,cx,
    (reverse_edge sym px.2 py.2 ne).trans e⟩
  have zy : c (gap y 0) = i := by
    rw [reverse_edge sym (by decide) py.2 (Nat.ne_of_lt py.1)]
    have : gap 0 y = y := by unfold pos gap at *; omega
    exact (congrArg c this).trans cy
  have zx : c (gap x 0) = i := by
    rw [reverse_edge sym (by decide) px.2 (Nat.ne_of_lt px.1)]
    have : gap 0 x = x := by unfold pos gap at *; omega
    exact (congrArg c this).trans cx
  have diff : gap x y ≠ gap x 0 := by
    intro h
    have p := congrArg (shift x) h
    rw [shift_gap px.2 py.2,shift_gap px.2 (by decide)] at p
    exact Nat.ne_of_gt py.1 p
  exact ⟨left,right,k.first _ _ ⟨gap_pos px.2 py.2 ne,
    gap_pos px.2 (by decide) (Nat.ne_of_gt px.1),diff,e,zx,
      by rwa [gap_gap px.2 py.2 (by decide)]⟩⟩

private theorem third_point (nd : X.Nodup) (large : 3 ≤ X.length)
    (x y : Nat) :
    ∃ z ∈ X, x ≠ z ∧ y ≠ z := by
  have sub : ¬X ⊆ [x,y] := by
    intro h
    have := nd.length_le_of_subset h
    simp at this
    omega
  apply Classical.byContradiction
  intro h
  apply sub
  intro z hz
  by_cases ex : x = z
  · simp [ex]
  by_cases ey : y = z
  · simp [ey]
  exact False.elim (h ⟨z,hz,ex,ey⟩)

theorem Core.mono (k : Core c i F) (low : 2 ≤ a)
    (ok : localBound F (mask F) a = true) : Bound c [i] a := by
  intro X cl
  by_cases large : 3 ≤ X.length
  · have edge (u : Nat) (hu : u ∈ X) (v : Nat) (hv : v ∈ X) (ne : u ≠ v) :
        c (gap u v) = i := List.mem_singleton.mp (cl.edge _ hu _ hv ne)
    have support (x : Nat) (hx : x ∈ X) (y : Nat) (hy : y ∈ X) (ne : x ≠ y) :
        gap x y ∈ F := by
      obtain ⟨z,hz,xz,yz⟩ := third_point cl.nd large x y
      have at_y : y ∈ nbr c X x i := (mem_nbr cl.nd).mpr ⟨hy,ne,edge _ hx _ hy ne⟩
      have at_z : z ∈ nbr c X x i := (mem_nbr cl.nd).mpr ⟨hz,xz,edge _ hx _ hz xz⟩
      exact k.first _ _ (link_of_nbr cl hx at_y at_z yz (edge _ hy _ hz yz))
    exact localBound_sound cl.small cl.nd
      (fun u hu v hv ne => bit_mask.mpr (support _ hu _ hv ne)) support (by omega) ok
  omega

structure Stats where
  cover : List Nat
  mono : Nat
  side : Option (List Nat)

def Stats.test (s : Stats) (F : List Nat) : Bool :=
  decide (2 ≤ s.mono) && localBound F (mask F) s.mono &&
  F.all fun x => F.all fun y =>
    !F.contains (gap x y) ||
      ((s.cover.contains x || s.cover.contains y) &&
        (match s.side with
        | none => true
        | some L => L.contains x != L.contains y))

structure Ready (c : Colouring) (i : Colour) (s : Stats) : Prop where
  low : 2 ≤ s.mono
  mono : Bound c [i] s.mono
  cut : Cover c i s.cover
  sides : s.side.isSome = true → TwoParts c i []

theorem Core.ready (k : Core c i F) (sym : Symmetric c) {s : Stats}
    (h : s.test F = true) : Ready c i s := by
  simp only [Stats.test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have check (u v : Nat) (lnk : Link c i u v) :
      (u ∈ s.cover ∨ v ∈ s.cover) ∧
       (match s.side with
        | none => true
        | some L => L.contains u != L.contains v) = true := by
    obtain ⟨m,n,o⟩ := k.vertices sym lnk
    simpa [o] using h.2 _ m _ n
  refine ⟨h.1.1,k.mono h.1.1 h.1.2,fun x y l => (check _ _ l).1,?_⟩
  intro present
  cases e : s.side with
  | none => simp [e] at present
  | some L =>
    refine ⟨L.contains,?_⟩
    intro u v lnk
    have t := (check u v lnk).2
    rw [e] at t
    exact .inr (.inr (by simpa only [bne_iff_ne] using t))

abbrev Census := List Stats

def getStat (D : Census) (i : Colour) := D[i.val]?.getD ⟨[],2,none⟩

def checked (D : Census) (B : Form) : Bool :=
  (List.finRange 5).all fun i => (getStat D i).test (signed (part B i))

theorem Model.ready (m : Model c B) {D : Census} (h : checked D B = true) (i : Colour) :
    Ready c i (getStat D i) :=
  (m.core i).ready m.sym (List.all_eq_true.mp h i (by simp))

end ClassicalSchur.Row
