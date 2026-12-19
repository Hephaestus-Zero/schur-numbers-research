/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Three

/-! # A pair of marks in a clique requires its difference colour -/

namespace ClassicalSchur.Coupled.Three
open ThreeSplit.Cycle Growth

def marks (x y z : Nat) := [x,y,z,opposite x,opposite y,opposite z]

def hit (X : List Nat) (h d : Nat) := X.contains (shift h d)

def openPair (a b t : Bool) := (a && b) = true → t = true

instance (a b t : Bool) : Decidable (openPair a b t) := by unfold openPair; infer_instance

theorem count : ∀ a b d x y z : Bool,
    openPair x y a → openPair x z b → openPair y z d →
    2 * ([x,y,z].filter id).length ≤ level a b d := by decide +kernel

variable {x y z h u v : Nat} {c : Colouring} {A X : List Nat} {L : List Colour}

theorem lit (cl : Clique c L X) (hh : h ∈ X) (px : pos x) (py : pos y)
    (ne : x ≠ y) : openPair (hit X h x) (hit X h y) (L.contains (c (gap x y))) := by
  intro ok
  have a : shift h x ∈ X ∧ shift h y ∈ X := by simpa [hit] using ok
  have low := cl.small _ hh
  have dif : shift h x ≠ shift h y := by
    intro e
    apply ne
    rw [← gap_shift low px.2,e,gap_shift low py.2]
  have t := cl.edge _ a.1 _ a.2 dif
  rw [← gap_gap low (cl.small _ a.1) (cl.small _ a.2),gap_shift low px.2,
    gap_shift low py.2] at t
  simpa using t

theorem both (sym : Symmetric c) (cl : Clique c L X) (hh : h ∈ X)
    (px : pos x) (py : pos y) (ne : x ≠ y) :
    openPair (hit X h (opposite x)) (hit X h (opposite y))
      (L.contains (c (gap x y))) := by
  have e : opposite x ≠ opposite y :=
    fun h => ne (by rw [← opp_opp px,h,opp_opp py])
  have q := lit cl hh px.opp py.opp e
  rwa [show gap (opposite x) (opposite y) = opposite (gap x y) by
      unfold gap opposite pos at *; omega,sym _ (gap_pos px.2 py.2 ne)] at q

private theorem cards (h : Nat) (X : List Nat) (a b d : Bool)
    (p : openPair (hit X h x) (hit X h y) a) (q : openPair (hit X h x) (hit X h z) b)
    (r : openPair (hit X h y) (hit X h z) d) :
    2 * ([x,y,z].filter (hit X h)).length ≤ level a b d := by
  have e := count _ _ _ _ _ _ p q r
  simpa only [List.filter_map,List.length_map,Function.comp_def,id_eq] using
    (show 2 * (([x,y,z].map (hit X h)).filter id).length ≤ level a b d from e)

structure Scatter (c : Colouring) (x y z : Nat) : Prop where
  cut : Cover c 0 (marks x y z)
  px : pos x
  py : pos y
  pz : pos z
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  a : c (gap x y) ≠ 0
  b : c (gap x z) ≠ 0
  d : c (gap y z) ≠ 0

theorem Scatter.cost (q : Scatter c x y z) (sym : Symmetric c)
    (cl : Clique c L X) (hh : h ∈ X) :
    ((marks x y z).filter (hit X h)).length ≤
      fee (c (gap x y)) (c (gap x z)) (c (gap y z)) L := by
  have f := cards h X _ _ _ (lit cl hh q.px q.py q.xy) (lit cl hh q.px q.pz q.xz)
    (lit cl hh q.py q.pz q.yz)
  have g := cards h X _ _ _ (both sym cl hh q.px q.py q.xy) (both sym cl hh q.px q.pz q.xz)
    (both sym cl hh q.py q.pz q.yz)
  rw [show marks x y z = [x,y,z] ++ [opposite x,opposite y,opposite z] from rfl,
    List.filter_append,List.length_append]
  unfold fee
  omega

theorem Scatter.impossible {d : Nat} (q : Scatter c x y z) (sym : Symmetric c)
    (parts : TwoParts c 0 []) (one : Pin c 1 d) (ne : d ≠ 182)
    (clean : ∀ i : Colour, i ≠ 0 → i ≠ 1 → Clean c i) : False := by
  apply combine sym (f := fee (c (gap x y)) (c (gap x z)) (c (gap y z)))
    _ (pin_spec sym one ne) clean
    (Nat.lt_of_le_of_lt (bounds _ _ _ _ q.a q.b q.d (Eight.other_ne _ _ _)) (by decide))
  apply spec parts one.mono
  intro A X h B n cl hh rest bd
  refine Nat.le_trans (Eight.localDegree cl hh ?_ rest bd)
    (Nat.add_le_add_right (q.cost sym cl hh) n)
  have present (u : Nat) (m : u ∈ nbr c X h 0) (t : gap h u ∈ marks x y z) :
      gap h u ∈ (marks x y z).filter (hit X h) := by
    have g := ((mem_nbr cl.nd).mp m).1
    exact List.mem_filter.mpr ⟨t,by simp [hit,shift_gap (cl.small _ hh) (cl.small _ g),g]⟩
  intro u hu v hv nv e
  exact (q.cut _ _ (link_of_nbr cl hh hu hv nv e)).imp (present u hu) (present v hv)

end ClassicalSchur.Coupled.Three
