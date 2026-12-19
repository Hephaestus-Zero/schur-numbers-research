/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Offsets

/-!
# Transfer from an actual clique to the eight-offset template
-/

namespace ClassicalSchur.Coupled.Eight
open ThreeSplit.Cycle

variable {c : Colouring} {i j : Colour} {x u v d a b h : Nat} {L : List Edge}
    {A : List Colour} {X : List Nat}

structure Joined (c : Colouring) (i : Colour) (x : Nat) : Prop where
  sym : Symmetric c
  step : extra x
  active : c x = i
  no : c (alpha x) ≠ i
  cut : Cover c i (steps x)

theorem Joined.fine (p : Joined c i x) : Fine x := by
  apply table x (List.mem_range.mpr p.step.1.2) p.step
  intro e
  subst x
  exact p.no p.active

theorem Joined.missing (p : Joined c i x) (eq : c u = i) :
    ¬twins u (alpha x) := by
  have ep : pos (alpha x) := gap_pos p.step.1.2 (by decide) p.step.2.1
  rintro (h|h) <;> rw [h] at eq
  · exact p.no eq
  · exact p.no ((p.sym _ ep).symm.trans eq)

theorem Joined.vertices (p : Joined c i x) (ln : Link c i u v) :
    u ∈ steps x ∨ gap v u ∈ steps x := by
  obtain ⟨pu,pv,ne,cu,cv,ce⟩ := ln
  have nv := gap_pos pv.2 pu.2 ne.symm
  have e : gap u (gap v u) = opposite v := by unfold gap pos opposite at *; omega
  exact p.cut _ _ ⟨pu,nv,by unfold pos gap at *; omega,cu,
    (back p.sym pu.2 pv.2 ne).trans ce,by rw [e,p.sym _ pv,cv]⟩

theorem Joined.reverse (p : Joined c i x) (ln : Link c i u v) :
    Link c i v u := by
  obtain ⟨pu,pv,ne,cu,cv,ce⟩ := ln
  exact ⟨pv,pu,ne.symm,cv,cu,(back p.sym pu.2 pv.2 ne).trans ce⟩

theorem Joined.listed (p : Joined c i x) (ln : Link c i u v) :
    ∃ k ∈ slots x, val x k = u := by
  by_cases m : u ∈ steps x
  · exact p.fine.1.1 u m
  have a := (p.cut _ _ ln).resolve_left m
  have b := (p.vertices ln).resolve_left m
  have eq := shift_gap ln.2.1.2 ln.1.2
  rw [← eq]
  exact p.fine.1.2 v a _ b (by rw [eq]; exact Nat.ne_of_gt ln.1.1)
    (by rw [eq]; exact p.missing ln.2.2.2.1)

theorem Joined.named (p : Joined c i x) (ha : a ∈ slots x) (hb : b ∈ slots x)
    (ln : Link c i (val x a) (val x b)) : (a,b) ∈ red ∨ (b,a) ∈ red := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp p.fine.2.1 _ ha) _ hb
  exact of_decide_eq_true check ⟨ln.2.2.1,p.cut _ _ ln,p.vertices ln,
    p.vertices (p.reverse ln),p.missing ln.2.2.2.2.2⟩

def present (c : Colouring) (i : Colour) (x : Nat) (X : List Nat) (h : Nat) :=
  (List.range 8).filter fun k =>
    decide (k ∈ slots x ∧ ∃ z ∈ nbr c X h i, val x k = gap h z)

theorem at_slot (k : Nat) : k ∈ present c i x X h ↔
    k ∈ slots x ∧ ∃ z ∈ nbr c X h i, val x k = gap h z := by
  simp only [present,List.mem_filter,decide_eq_true_eq]
  exact and_iff_right_of_imp (fun m => List.mem_range.mpr
    (by have e := List.mem_range.mp m.1; split at e <;> omega))

theorem Joined.graph (p : Joined c i x) (cl : Clique c A X)
    (hh : h ∈ X) (hu : u ∈ nbr c X h i) (hv : v ∈ nbr c X h i)
    (ne : u ≠ v) (e : c (gap u v) = i) :
    ∃ t ∈ red.filter (touch (present c i x X h)),
      (gap h u = val x t.1 ∧ gap h v = val x t.2) ∨
      (gap h u = val x t.2 ∧ gap h v = val x t.1) := by
  have ln := link_of_nbr cl hh hu hv ne e
  obtain ⟨a,ha,ea⟩ := p.listed ln
  obtain ⟨b,hb,eb⟩ := p.listed (p.reverse ln)
  have ma : a ∈ present c i x X h := (at_slot _).mpr ⟨ha,_,hu,ea⟩
  have mb : b ∈ present c i x X h := (at_slot _).mpr ⟨hb,_,hv,eb⟩
  rcases p.named ha hb (by rwa [ea,eb]) with pair|pair
  · exact ⟨(a,b),List.mem_filter.mpr ⟨pair,by simp [touch,ma,mb]⟩,.inl ⟨ea.symm,eb.symm⟩⟩
  · exact ⟨(b,a),List.mem_filter.mpr ⟨pair,by simp [touch,ma,mb]⟩,.inr ⟨ea.symm,eb.symm⟩⟩

def otherColour (c : Colouring) (i : Colour) (d : Nat) :=
  if c d = i then (if i = 0 then 1 else 0) else c d

theorem other_ne (c : Colouring) (i : Colour) (d : Nat) : otherColour c i d ≠ i := by
  unfold otherColour
  split
  · split
    next h => rw [h]; decide
    next h => exact Ne.symm h
  next h => exact h

theorem Joined.available (p : Joined c i x) (cl : Clique c A X) (hh : h ∈ X)
    (cond : Tests x L d) :
    A.contains (otherColour c i d) = true ∨ clear (present c i x X h) L = true := by
  by_cases b : clear (present c i x X h) L = true
  · exact .inr b
  left
  have ex : L.any (touch (present c i x X h)) = true := by simpa [clear] using b
  obtain ⟨⟨a,b⟩,mem,ok⟩ := List.any_eq_true.mp ex
  have m : a ∈ present c i x X h ∧ b ∈ present c i x X h := by simpa [touch] using ok
  obtain ⟨ha,u,hu,ue⟩ := (at_slot _).mp m.1
  obtain ⟨hb,v,hv,ve⟩ := (at_slot _).mp m.2
  obtain ⟨diff,n₁,n₂,lo,hi,twin⟩ := cond _ mem ha hb
  change val x a ≠ val x b at diff
  have ne : u ≠ v := by intro e; apply diff; rw [ue,ve,e]
  have g := (mem_nbr cl.nd).mp hu
  have f := (mem_nbr cl.nd).mp hv
  have eq : c (gap u v) = c d := by
    rw [← gap_gap (cl.small _ hh) (cl.small _ g.1) (cl.small _ f.1),← ue,← ve]
    change twins (gap (val x a) (val x b)) d at twin
    rcases twin with q|q
    · rw [q]
    · rw [q,p.sym _ ⟨lo,hi⟩]
  have no : c d ≠ i := by
    intro bad
    have l := link_of_nbr cl hh hu hv ne (eq.trans bad)
    rw [← ue,← ve] at l
    exact (p.named ha hb l).elim n₁ n₂
  rw [otherColour,ite_eq_right no,← eq]
  simpa using cl.edge _ g.1 _ f.1 ne

structure Signals where
  a : Colour
  b : Colour
  g : Colour

def Signals.loss (t : Signals) (A : List Colour) :=
  rate (A.contains t.a) (A.contains t.b) (A.contains t.g)

def Signals.stiff (t : Signals) (A : List Colour) :=
  tight (A.contains t.a) (A.contains t.b) (A.contains t.g)

def Signals.silent (t : Signals) (A : List Colour) :=
  !(A.contains t.a || A.contains t.b || A.contains t.g)

def signals (c : Colouring) (i : Colour) (x : Nat) : Signals :=
  ⟨otherColour c i (alpha x),otherColour c i (beta x),otherColour c i (gamma x)⟩

theorem Joined.works (p : Joined c i x) (cl : Clique c A X) (hh : h ∈ X) :
    let t := signals c i x
    Works (present c i x X h) (A.contains t.a) (A.contains t.b) (A.contains t.g) := by
  dsimp only [signals]
  exact check _ (take_subset _ _) _ _ _
    (p.available cl hh p.fine.2.2.1) (p.available cl hh p.fine.2.2.2.1)
    (p.available cl hh p.fine.2.2.2.2)

theorem Joined.sparse (p : Joined c i x) (cl : Clique c A X)
    (silent : (signals c i x).silent A = true) :
    Disjoint c i X := by
  intro h hh
  let L := red.filter (touch (present c i x X h))
  simp only [Signals.silent,Bool.not_eq_true',Bool.or_eq_false_iff] at silent
  have len : L.length ≤ 1 := (p.works cl hh).1 silent.1.1 silent.1.2 silent.2
  have pick : ∃ k : Edge, ∀ t ∈ L, t = k := by
    match L with
    | [] => exact ⟨(0,0),by simp⟩
    | [e] => exact ⟨e,by simp⟩
    | _::_::_ => simp at len
  obtain ⟨k,hk⟩ := pick
  refine ⟨shift h (val x k.1),shift h (val x k.2),?_⟩
  intro u hu v hv ne e
  obtain ⟨t,ht,r⟩ := p.graph cl hh hu hv ne e
  rw [hk _ ht] at r
  have eq := shift_gap (cl.small _ hh) (cl.small _ ((mem_nbr cl.nd).mp hu).1)
  rcases r with r|r
  · left; rw [← r.1,eq]
  · right; rw [← r.1,eq]

def Local (c : Colouring) (i : Colour) (X : List Nat) (h : Nat) (D : List Nat) :=
  ∀ u ∈ nbr c X h i, ∀ v ∈ nbr c X h i, u ≠ v → c (gap u v) = i →
    gap h u ∈ D ∨ gap h v ∈ D

theorem Joined.localCover (p : Joined c i x) (cl : Clique c A X) (hh : h ∈ X) :
    let t := signals c i x
    ∃ D, Local c i X h D ∧ D.length ≤ t.loss A ∧
      (t.stiff A = true → t.loss A ≤ D.length → shift h x ∈ X) := by
  obtain ⟨_,D,_,le,sat,covers⟩ := p.works cl hh
  refine ⟨D.map (val x),?_,by rw [List.length_map]; exact le,?_⟩
  · intro u hu v hv ne e
    obtain ⟨t,ht,eq⟩ := p.graph cl hh hu hv ne e
    rcases covers _ ht with ax|bx
    · have m := List.mem_map_of_mem (f := val x) ax
      rcases eq with eq|eq
      · exact .inl (eq.1.symm ▸ m)
      · exact .inr (eq.2.symm ▸ m)
    · have m := List.mem_map_of_mem (f := val x) bx
      rcases eq with eq|eq
      · exact .inr (eq.2.symm ▸ m)
      · exact .inl (eq.1.symm ▸ m)
  · intro stiff large
    rw [List.length_map] at large
    obtain ⟨_,u,hu,eq⟩ := (at_slot 2).mp (sat stiff large)
    have mem := ((mem_nbr cl.nd).mp hu).1
    change x = gap h u at eq
    rwa [eq,shift_gap (cl.small _ hh) (cl.small _ mem)]

theorem localDegree {n : Nat} {B : List Colour} {D : List Nat} (cl : Clique c A X)
    (hh : h ∈ X) (loc : Local c i X h D)
    (rest : ∀ j ∈ A, j ≠ i → j ∈ B) (bound : Bound c B n) :
    (nbr c X h i).length ≤ D.length + n := by
  let pred := fun u => decide (gap h u ∈ D)
  have nd := nbr_nd (c := c) (h := h) (i := i) cl.nd
  have left := quota (D := D) cl hh ((List.filter_sublist (p := pred)).nodup nd)
    (fun {_} hx => ((mem_nbr cl.nd).mp (List.mem_filter.mp hx).1).1)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  let Y := (nbr c X h i).filter (fun z => !pred z)
  have sub (z : Nat) (hz : z ∈ Y) :
      z ∈ X ∧ z ∈ nbr c X h i ∧ gap h z ∉ D := by
    obtain ⟨m,n⟩ := List.mem_filter.mp hz
    exact ⟨((mem_nbr cl.nd).mp m).1,m,by simpa [pred] using n⟩
  have right := bound Y ⟨List.filter_sublist.nodup nd,fun z hz => cl.small _ (sub z hz).1,by
    intro u hu v hv ne
    obtain ⟨a,b,d⟩ := sub u hu
    obtain ⟨e,f,g⟩ := sub v hv
    exact rest _ (cl.edge u a v e ne) (fun k => (loc u b v f ne k).elim d g)⟩
  have := splitLength (nbr c X h i) pred
  unfold Y at right
  omega


def side (x u : Nat) : Bool := [182,x,val x 5,val x 7].contains u

def Cross (x : Nat) : Prop :=
  ∀ e ∈ red, e.1 ∈ slots x → e.2 ∈ slots x →
    side x (val x e.1) ≠ side x (val x e.2)

instance (x : Nat) : Decidable (Cross x) := by unfold Cross; infer_instance

set_option maxHeartbeats 3000000 in
theorem crossed : ∀ x ∈ List.range 546, extra x → x ≠ 91 → Cross x := by decide +kernel

theorem Joined.parts (p : Joined c i x) : TwoParts c i [] := by
  have neq : x ≠ 91 := by intro e; subst x; exact p.no p.active
  have ok := crossed x (List.mem_range.mpr p.step.1.2) p.step neq
  refine ⟨side x,?_⟩
  intro u v l
  obtain ⟨a,ha,ea⟩ := p.listed l
  obtain ⟨b,hb,eb⟩ := p.listed (p.reverse l)
  right; right
  rw [← ea,← eb]
  rcases p.named ha hb (by rwa [ea,eb]) with e|e
  · exact ok _ e ha hb
  · exact Ne.symm (ok _ e hb ha)

end ClassicalSchur.Coupled.Eight
