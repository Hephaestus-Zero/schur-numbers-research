/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Disjoint

/-!
# The colour at three times the exceptional step

Suppose every edge of the link at zero meets d or -d. By translating
the triangle, its only possible edges are those of the path
-2d, -d, d, 2d. Two different edges of this path force a difference
of 3d. If 3d is nonzero it must have a different colour.
-/

namespace ClassicalSchur.Coupled
open ThreeSplit.Cycle

variable {c : Colouring} {A : List Colour} {X : List Nat}
    {i j : Colour} {d x y a b h : Nat}

structure Pin (c : Colouring) (i : Colour) (d : Nat) : Prop where
  low : 1 ≤ d
  high : d ≤ 272
  cut : Cover c i [d,546-d]

def Near (d x : Nat) := x = d ∨ x = 546-d

private theorem side (p : Pin c i d) (s : Symmetric c) (l : Link c i x y) :
    Near d x ∨ (x = 2*d ∧ y = d) ∨ (x = 546-2*d ∧ y = 546-d) := by
  obtain ⟨px,py,ne,cx,cy,e⟩ := l
  have m := p.cut x y ⟨px,py,ne,cx,cy,e⟩
  have g := gap_pos py.2 px.2 ne.symm
  have edge : gap x (gap y x) = opposite y := by unfold gap opposite pos at *; omega
  have cg : c (gap y x) = i := (back s px.2 py.2 ne).trans e
  have n := p.cut x (gap y x) ⟨px,g,by unfold pos gap at *; omega,
    cx,cg,by rw [edge,s _ py,cy]⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m n
  have := p.high
  unfold Near gap pos at *
  omega

def Path (d x y : Nat) :=
  (Near d x ∧ Near d y) ∨ (x = d ∧ y = 2*d) ∨ (x = 2*d ∧ y = d) ∨
    (x = 546-d ∧ y = 546-2*d) ∨ (x = 546-2*d ∧ y = 546-d)

theorem Pin.path (p : Pin c i d) (s : Symmetric c) (l : Link c i x y) :
    Path d x y := by
  have a := side p s l
  obtain ⟨px,py,ne,cx,cy,e⟩ := l
  have b := side p s (x := y) (y := x)
    ⟨py,px,ne.symm,cy,cx,(back s px.2 py.2 ne).trans e⟩
  unfold Path
  grind

def triple (d : Nat) := (3*d)%546

def target (c : Colouring) (i : Colour) (d : Nat) :=
  if d = 182 then i else c (triple d)

private theorem other (p : Pin c i d) (neq : d ≠ 182)
    (one : c d = i) (two : c (2*d) = i) : c (triple d) ≠ i := by
  intro e
  have := p.low
  have := p.high
  have ln : Link c i (2*d) (triple d) := by
    have dif : gap (2*d) (triple d) = d := by unfold gap triple; omega
    refine ⟨?_,?_,?_,two,e,by rwa [dif]⟩ <;> simp only [triple,pos] <;> omega
  have u := p.cut _ _ ln
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  unfold triple at u
  omega

theorem Pin.mono (p : Pin c i d) : Bound c [i] 3 := by
  intro X cl
  have upper : X.length ≤ 4 := one_bound p.cut _ cl
  by_cases eq : X.length = 4
  · have e := card_step (d := d) cl.nd cl.small (by
      intro h hh
      apply (covered_degree cl hh p.cut (by simp) (empty_bound c)).2 _ d (by simp)
      have b := at_vertex cl hh 0 (by simp)
      simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at b
      change 3 ≤ _
      omega)
    have := p.low
    have := p.high
    rw [eq] at e
    omega
  omega

private theorem pair_of_shifts (s : Symmetric c) (cl : Clique c A X) (hh : h ∈ X)
    (ha : a ∈ nbr c X h i) (hb : b ∈ nbr c X h i)
    (p : Pin c i d) (neq : d ≠ 182)
    (eq : (gap h a = 546-d ∧ gap h b = 2*d) ∨
          (gap h a = 546-2*d ∧ gap h b = d)) :
    target c i d ≠ i ∧ target c i d ∈ A := by
  obtain ⟨ma,_,ca⟩ := (mem_nbr cl.nd).mp ha
  obtain ⟨mb,_,cb⟩ := (mem_nbr cl.nd).mp hb
  have h₀ := cl.small _ hh
  have h₁ := cl.small _ ma
  have h₂ := cl.small _ mb
  have low := p.low
  have high := p.high
  have ne : a ≠ b := by intro e; subst b; omega
  have eq' : gap a b = triple d := by
    rw [← gap_gap h₀ h₁ h₂]
    rcases eq with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] <;> unfold gap triple <;> omega
  rw [target,ite_eq_right neq]
  refine ⟨?_,by rw [← eq']; exact cl.edge _ ma _ mb ne⟩
  rcases eq with ⟨e,f⟩|⟨e,f⟩ <;> rw [e] at ca <;> rw [f] at cb
  · exact other p neq ((s d ⟨low,by omega⟩).symm.trans ca) cb
  · exact other p neq cb ((s (2*d) ⟨by omega,by omega⟩).symm.trans ca)

theorem Pin.inactive (p : Pin c i d) (s : Symmetric c) (cl : Clique c A X)
    (off : ¬ (target c i d ≠ i ∧ target c i d ∈ A)) :
    Disjoint c i X := by
  intro h hh
  let N := nbr c X h i
  let G := gap h
  have fit (x : Nat) (hx : x ∈ N) (t : Nat) (u : G x = t) : x = shift h t := by
    rw [← u]
    exact (shift_gap (cl.small _ hh) (cl.small _ ((mem_nbr cl.nd).mp hx).1)).symm
  have step (x : Nat) (hx : x ∈ N) (y : Nat) (hy : y ∈ N) (ne : x ≠ y)
      (e : c (gap x y) = i) : Path d (G x) (G y) :=
    p.path s (link_of_nbr cl hh hx hy ne e)
  by_cases neq : d = 182
  · refine ⟨shift h d,shift h (546-d),?_⟩
    intro x hx y hy ne e
    have k := step x hx y hy ne e
    have z : Near d (G x) := by unfold Path Near at *; omega
    exact z.imp (fit _ hx _) (fit _ hx _)
  by_cases plus : ∃ b ∈ N, G b = 2*d
  · obtain ⟨b,hb,vb⟩ := plus
    have no (z : Nat) (hz : z ∈ N) : G z ≠ 546-d :=
      fun g => off (pair_of_shifts s cl hh hz hb p neq (.inl ⟨g,vb⟩))
    refine ⟨shift h d,shift h (2*d),?_⟩
    intro x hx y hy ne e
    have k := step x hx y hy ne e
    have u := no x hx
    have v := no y hy
    have z : G x = d ∨ G x = 2*d := by unfold Path Near at k; grind
    exact z.imp (fit _ hx _) (fit _ hx _)
  by_cases minus : ∃ a ∈ N, G a = 546-2*d
  · obtain ⟨a,ha,va⟩ := minus
    have no (z : Nat) (hz : z ∈ N) : G z ≠ d :=
      fun g => off (pair_of_shifts s cl hh ha hz p neq (.inr ⟨va,g⟩))
    refine ⟨shift h (546-d),shift h (546-2*d),?_⟩
    intro x hx y hy ne e
    have k := step x hx y hy ne e
    have u := no x hx
    have v := no y hy
    have z : G x = 546-d ∨ G x = 546-2*d := by unfold Path Near at k; grind
    exact z.imp (fit _ hx _) (fit _ hx _)
  refine ⟨shift h d,shift h (546-d),?_⟩
  intro x hx y hy ne e
  have k := step x hx y hy ne e
  have v : G x ≠ 2*d := fun t => plus ⟨_,hx,t⟩
  have u : G x ≠ 546-2*d := fun t => minus ⟨_,hx,t⟩
  have z : Near d (G x) := by unfold Path Near at *; grind
  exact z.imp (fit _ hx _) (fit _ hx _)

end ClassicalSchur.Coupled
