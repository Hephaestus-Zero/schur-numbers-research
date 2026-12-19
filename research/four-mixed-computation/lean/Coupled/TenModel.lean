/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.TenOffsets
import Coupled.Centre

/-! # Use a numbering of the endpoints of link edges -/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit.Cycle
open Eight (Edge touch clear otherColour Local localDegree)

structure Model (c : Colouring) (i : Colour) (a b : Nat) (num : Nat → Nat) : Prop where
  sym : Symmetric c
  fst : pos a
  snd : pos b
  graph : ∀ u v, Link c i u v → val a b (num u) = u ∧ val a b (num v) = v ∧
    leg (num u) (num v)

variable {a b u v h d k : Nat} {c : Colouring} {i j : Colour} {num : Nat → Nat}
    {A : List Colour} {X : List Nat} {L : List Edge}

theorem Model.bipartite (p : Model c i a b num) : TwoParts c i [] := by
  refine ⟨fun u => side (num u),?_⟩
  intro u v l
  right; right
  rcases (p.graph _ _ l).2.2 with e|e
  · exact (cross _ e).2.2
  · exact Ne.symm (cross _ e).2.2

def present (c : Colouring) (i : Colour) (a b : Nat) (num : Nat → Nat) (X : List Nat) (h : Nat) :=
  (List.range 10).filter fun t => decide
    (∃ z ∈ nbr c X h i, num (gap h z) = t ∧ val a b t = gap h z)

theorem slot (k : Nat) : k ∈ present c i a b num X h ↔
    k < 10 ∧ ∃ z ∈ nbr c X h i, num (gap h z) = k ∧ val a b k = gap h z := by
  simp only [present,List.mem_filter,List.mem_range,decide_eq_true_eq]

theorem Model.lift (p : Model c i a b num) (cl : Clique c A X) (hh : h ∈ X)
    (hu : u ∈ nbr c X h i) (hv : v ∈ nbr c X h i) (ne : u ≠ v)
    (e : c (gap u v) = i) :
    ∃ t ∈ red.filter (touch (present c i a b num X h)),
      (gap h u = val a b t.1 ∧ gap h v = val a b t.2) ∨
      (gap h u = val a b t.2 ∧ gap h v = val a b t.1) := by
  obtain ⟨eu,ev,adj⟩ := p.graph _ _ (link_of_nbr cl hh hu hv ne e)
  have mem₁ (lt : num (gap h u) < 10) : num (gap h u) ∈ present c i a b num X h :=
    (slot _).mpr ⟨lt,u,hu,rfl,eu⟩
  have mem₂ (lt : num (gap h v) < 10) : num (gap h v) ∈ present c i a b num X h :=
    (slot _).mpr ⟨lt,v,hv,rfl,ev⟩
  rcases adj with g|g
  · obtain ⟨m,n,_⟩ := cross _ g
    exact ⟨_,List.mem_filter.mpr ⟨g,by simp [touch,mem₁ m,mem₂ n]⟩,.inl ⟨eu.symm,ev.symm⟩⟩
  · obtain ⟨m,n,_⟩ := cross _ g
    exact ⟨_,List.mem_filter.mpr ⟨g,by simp [touch,mem₁ n,mem₂ m]⟩,.inr ⟨eu.symm,ev.symm⟩⟩

theorem Model.required (p : Model c i a b num) (cl : Clique c A X) (hh : h ∈ X)
    (te : test a b L d) :
    A.contains (otherColour c i d) = true ∨ clear (present c i a b num X h) L = true := by
  by_cases off : clear (present c i a b num X h) L = true
  · exact .inr off
  left
  have ex : L.any (touch (present c i a b num X h)) = true := by simpa [clear] using off
  obtain ⟨⟨s,t⟩,m,ok⟩ := List.any_eq_true.mp ex
  have mem : s ∈ present c i a b num X h ∧ t ∈ present c i a b num X h := by
    simpa [touch] using ok
  obtain ⟨_,u,hu,nu,eu⟩ := (slot _).mp mem.1
  obtain ⟨_,v,hv,nv,ev⟩ := (slot _).mp mem.2
  obtain ⟨ne,notRed,ar⟩ := te _ m
  change s ≠ t at ne
  have dif : u ≠ v := by intro e; apply ne; rw [← nu,← nv,e]
  have diff : val a b s ≠ val a b t := by
    rw [eu,ev]
    intro h; exact ne (nu.symm.trans ((congrArg num h).trans nv))
  have mu := ((mem_nbr cl.nd).mp hu).1
  have mv := ((mem_nbr cl.nd).mp hv).1
  obtain ⟨pd,w⟩ := ar diff
  have eq : c (gap u v) = c d := by
    rw [← gap_gap (cl.small _ hh) (cl.small _ mu) (cl.small _ mv),← eu,← ev]
    change Eight.twins (gap (val a b s) (val a b t)) d at w
    rcases w with eq|eq
    · rw [eq]
    · rw [eq,p.sym _ pd]
  have no : c d ≠ i := by
    intro yes
    have le := (p.graph _ _ (link_of_nbr cl hh hu hv dif (eq.trans yes))).2.2
    rw [nu,nv] at le
    exact notRed le
  rw [otherColour,ite_eq_right no,← eq]
  simpa using cl.edge _ mu _ mv dif

def bookRow (c : Colouring) (i : Colour) (a b : Nat) :=
  double (otherColour c i (gap b a)) (otherColour c i (shift (shift a a) b))
    (otherColour c i (shift a (shift b b))) (otherColour c i (triple a))
    (otherColour c i (triple b))

theorem Model.use (p : Model c i a b num) (cl : Clique c A X) (hh : h ∈ X) :
    let r := bookRow c i a b
    let E := red.filter (touch (present c i a b num X h))
    (r.silent A = true → E.length ≤ 1) ∧
      ∃ D ∈ covers, D.length ≤ r.charge A ∧ ∀ u ∈ E, u.1 ∈ D ∨ u.2 ∈ D := by
  obtain ⟨f,g,x,y,z⟩ := tests p.fst p.snd
  exact check_for (Eight.take_subset _ _) (p.required cl hh f)
    (p.required cl hh g) (p.required cl hh x) (p.required cl hh y) (p.required cl hh z)


theorem Model.disjoint (p : Model c i a b num) (cl : Clique c A X)
    (off : (bookRow c i a b).silent A = true) : Disjoint c i X := by
  intro h hh
  let L := red.filter (touch (present c i a b num X h))
  have len : L.length ≤ 1 := (p.use cl hh).1 off
  have pick : ∃ k : Edge, ∀ t ∈ L, t = k := by
    match L with
    | [] => exact ⟨(0,0),by simp⟩
    | [e] => exact ⟨e,by simp⟩
    | _::_::_ => simp at len
  obtain ⟨k,hk⟩ := pick
  refine ⟨shift h (val a b k.1),shift h (val a b k.2),?_⟩
  intro u hu v hv ne e
  obtain ⟨t,ht,r⟩ := p.lift cl hh hu hv ne e
  rw [hk _ ht] at r
  have eq := shift_gap (cl.small _ hh) (cl.small _ ((mem_nbr cl.nd).mp hu).1)
  rcases r with r|r
  · left; rw [← r.1,eq]
  · right; rw [← r.1,eq]

theorem Model.spec (p : Model c i a b num) : Growth.Has c i (bookRow c i a b) := by
  constructor
  · exact p.bipartite.mono
  · intro e; contradiction
  · exact fun _ q => p.bipartite.pair q
  · exact fun _ _ cl => p.disjoint cl
  · intro A X h B n cl hh rest bound
    obtain ⟨D,_,size,cover⟩ := (p.use cl hh).2
    apply Nat.le_trans _ (Nat.add_le_add_right size n)
    rw [← List.length_map (f := val a b) (as := D)]
    apply localDegree cl hh _ rest bound
    intro u hu v hv ne e
    obtain ⟨t,ht,eq⟩ := p.lift cl hh hu hv ne e
    rcases cover _ ht with ax|bx
    · have m := List.mem_map_of_mem (f := val a b) ax
      rcases eq with eq|eq
      · exact .inl (eq.1.symm ▸ m)
      · exact .inr (eq.2.symm ▸ m)
    · have m := List.mem_map_of_mem (f := val a b) bx
      rcases eq with eq|eq
      · exact .inr (eq.2.symm ▸ m)
      · exact .inl (eq.1.symm ▸ m)
  · intro A X B n cl rest bound stiff _
    contradiction

end ClassicalSchur.Coupled.Ten
