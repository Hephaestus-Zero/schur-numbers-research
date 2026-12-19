/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.ThreeMarks

/-!
# A bipartite link for the colour of 182 and two other labels

A link edge at 182 that avoids the other five marked offsets yields
a link edge from 182 to a signed noncentral mark. Orient its pair
on opposite sides of the bipartition. One of the two orientations of
the last mark now avoids both selected vertices and yields three tests.
-/

namespace ClassicalSchur.Coupled.Three
open ThreeSplit.Cycle

variable {c : Colouring} {x y u v d : Nat}

theorem reverse (sym : Symmetric c) (l : Link c 0 u v) : Link c 0 v u := by
  obtain ⟨pu,pv,ne,cu,cv,e⟩ := l
  exact ⟨pv,pu,ne.symm,cv,cu,(back sym pu.2 pv.2 ne).trans e⟩

def Sign (x u : Nat) := u = x ∨ u = opposite x

def Marked (c : Colouring) (x : Nat) := pos x ∧ c x = 0

theorem Marked.opp (m : Marked c x) (s : Symmetric c) : Marked c (opposite x) :=
  ⟨m.1.opp,(s _ m.1).trans m.2⟩

def Separated (c : Colouring) (x y : Nat) := x ≠ y ∧ c (gap x y) ≠ 0

theorem cut_five (s : Symmetric c) (p : Cover c 0 (marks 182 x y))
    (h : ¬Cover c 0 [364,x,opposite x,y,opposite y]) :
    ∃ u, (Sign x u ∨ Sign y u) ∧ Link c 0 182 u := by
  have qedge : ∃ v, Link c 0 182 v ∧ v ∉ [364,x,opposite x,y,opposite y] := by
    apply Classical.byContradiction
    intro no
    apply h
    intro a b l
    have t := p _ _ l
    have q (j : Nat) (hj : Link c 0 182 j) : j ∈ [364,x,opposite x,y,opposite y] :=
      Classical.byContradiction (fun k => no ⟨j,hj,k⟩)
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false,
      show opposite 182 = 364 from rfl] at t
    rcases t with (rfl|f)|(rfl|f)
    · exact .inr (q _ l)
    · left; simp only [List.mem_cons,List.not_mem_nil,or_false]; grind
    · exact .inl (q _ (reverse s l))
    · right; simp only [List.mem_cons,List.not_mem_nil,or_false]; grind
  obtain ⟨v,lv,no⟩ := qedge
  obtain ⟨pa,pv,ne,ca,cv,ev⟩ := lv
  have pz := gap_pos pa.2 pv.2 ne
  have L : Link c 0 v (gap 182 v) := by
    refine ⟨pv,pz,?_,cv,ev,?_⟩
    · unfold gap; omega
    rw [show gap v (gap 182 v) = opposite 182 by unfold gap opposite pos at *; omega,s _ pa,ca]
  have choices := p _ _ L
  have ne' : v ≠ 364 := fun e => no (by simp [e])
  have pm : Sign x (gap 182 v) ∨ Sign y (gap 182 v) := by
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false,
      show opposite 182 = 364 from rfl] at choices
    simp only [List.mem_cons,List.not_mem_nil,or_false] at no
    unfold Sign; unfold pos gap at *
    omega
  refine ⟨opposite (gap 182 v),?_,pa,pz.opp,?_,ca,(s _ pz).trans ev,?_⟩
  · simp only [Sign] at pm ⊢
    unfold opposite gap pos at *
    omega
  · unfold opposite gap pos at *
    omega
  · rw [show gap 182 (opposite (gap 182 v)) = opposite v by
      unfold opposite gap pos at *; omega,s _ pv,cv]

def Divides (c : Colouring) (side : Nat → Bool) :=
  ∀ a b, Link c 0 a b → side a ≠ side b

variable {side : Nat → Bool}

theorem same (p : Divides c side) (a : Marked c x) (b : Marked c y) (ne : x ≠ y)
    (eq : side x = side y) : c (gap x y) ≠ 0 :=
  fun e => p x y ⟨a.1,b.1,ne,a.2,b.2,e⟩ eq

theorem same_reverse (p : Divides c side) (s : Symmetric c) (a : Marked c x)
    (b : Marked c y) (ne : x ≠ y) (eq : side (opposite x) = side (opposite y)) :
    c (gap x y) ≠ 0 := by
  have t := same p (a.opp s) (b.opp s) (fun h => ne (by rw [← opp_opp a.1,h,opp_opp b.1])) eq
  have px := a.1
  have py := b.1
  rwa [show gap (opposite x) (opposite y) = opposite (gap x y) by
    unfold opposite gap pos at *; omega,s _ (gap_pos px.2 py.2 ne)] at t


theorem mirror (s : Symmetric c) (l : Link c 0 x y) :
    Link c 0 (opposite x) (opposite y) := by
  obtain ⟨px,py,ne,cx,cy,e⟩ := l
  refine ⟨px.opp,py.opp,fun h => ne (by rw [← opp_opp px,h,opp_opp py]),
    (s _ px).trans cx,(s _ py).trans cy,?_⟩
  rw [show gap (opposite x) (opposite y) = opposite (gap x y) by
    unfold pos gap opposite at *; omega,s _ (gap_pos px.2 py.2 ne),e]

private theorem choose (p : Divides c side) (s : Symmetric c)
    (lk : Link c 0 182 u) (m : Marked c y) (hy : extra y)
    (ne : u ≠ y) (op : u+y ≠ 546) (nu : u ≠ 364) :
    ∃ v, Sign y v ∧ Marked c v ∧ 182 ≠ v ∧ opposite u ≠ v ∧
      c (gap 182 (opposite u)) ≠ 0 ∧ c (gap 182 v) ≠ 0 ∧ c (gap (opposite u) v) ≠ 0 := by
  have q : Marked c 182 := ⟨lk.1,lk.2.2.2.1⟩
  have h : Marked c u := ⟨lk.2.1,lk.2.2.2.2.1⟩
  have e : side 182 ≠ side (opposite 182) := p _ _
    ⟨q.1,q.1.opp,by decide,q.2,(q.opp s).2,q.2⟩
  have ab := p _ _ lk
  have cd := p _ _ (mirror s lk)
  have left : side 182 = side (opposite u) := by
    revert cd ab e
    generalize side 182 = a
    generalize side (opposite 182) = b
    generalize side u = f
    generalize side (opposite u) = g
    revert a b f g
    decide
  have right : side (opposite 182) = side u := by
    revert ab e
    generalize side 182 = a
    generalize side (opposite 182) = b
    generalize side u = f
    intro h₁ h₂; cases a <;> cases b <;> cases f <;> simp_all
  have px := h.1
  unfold extra pos at hy
  have pu : 0 < u ∧ u < 546 := px
  have neq : 182 ≠ opposite u := by unfold opposite; omega
  have qa := same p q (h.opp s) neq left
  have qy : 182 ≠ y := by omega
  have uy : opposite u ≠ y := by unfold opposite; omega
  by_cases sy : side 182 = side y
  · exact ⟨y,.inl rfl,m,qy,uy,qa,same p q m qy sy,same p (h.opp s) m uy (left.symm.trans sy)⟩
  by_cases oy : side 182 = side (opposite y)
  · have qy' : 182 ≠ opposite y := by unfold opposite; omega
    have uy' : opposite u ≠ opposite y := by unfold opposite; omega
    exact ⟨_,.inr rfl,m.opp s,qy',uy',qa,same p q (m.opp s) qy' oy,
      same p (h.opp s) (m.opp s) uy' (left.symm.trans oy)⟩
  have eq : side (opposite 182) = side (opposite y) := by
    cases a : side 182 <;> cases b : side (opposite 182) <;>
      cases f : side (opposite y) <;> simp_all
  exact ⟨_,.inl rfl,m,qy,uy,qa,same_reverse p s q m qy eq,
    same_reverse p s (h.opp s) m uy (by rw [opp_opp px,← right,eq])⟩


private theorem keep {t : Nat} (sg : Sign x u) (px : pos x) (h : Sign x t) : Sign u t := by
  rcases sg with e|e
  · rwa [e]
  · rw [e]
    unfold Sign
    rw [opp_opp px]
    exact Or.symm h

private theorem transfer (s : Symmetric c) (p : Divides c side)
    (cut : Cover c 0 (marks 182 x y)) (hx : extra x) (hy : extra y)
    (my : Marked c y) (ne : x ≠ y) (op : x+y ≠ 546)
    (sg : Sign x u) (lk : Link c 0 182 u) :
    ∃ a b, Scatter c 182 a b := by
  have px := hx.1
  have py := hy.1
  have pu := lk.2.1
  have diff : u ≠ y ∧ u+y ≠ 546 ∧ u ≠ 364 ∧ 182 ≠ opposite u := by
    unfold Sign opposite at sg
    unfold extra pos at hx hy
    unfold opposite; omega
  obtain ⟨v,hv,mv,qv,uv,r₁,r₂,r₃⟩ :=
    choose p s lk my hy diff.1 diff.2.1 diff.2.2.1
  have su : Sign x (opposite u) := by
    rcases sg with e|e
    · exact .inr (by rw [e])
    · exact .inl (by rw [e,opp_opp px])
  refine ⟨opposite u,v,?_,lk.1,pu.opp,mv.1,diff.2.2.2,qv,uv,r₁,r₂,r₃⟩
  have sub (t : Nat) (m : t ∈ marks 182 x y) : t ∈ marks 182 (opposite u) v := by
    have m' : Sign 182 t ∨ Sign x t ∨ Sign y t := by
      simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at m
      unfold Sign
      grind
    have n : Sign 182 t ∨ Sign (opposite u) t ∨ Sign v t :=
      m'.imp_right (fun q => q.imp (keep su px) (keep hv py))
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false]
    unfold Sign at n
    grind
  exact fun r t l => (cut _ _ l).imp (sub r) (sub t)

theorem central (s : Symmetric c) (p : TwoParts c 0 []) (cover : Cover c 0 (marks 182 x y))
    (hx : extra x) (hy : extra y) (cx : c x = 0) (cy : c y = 0)
    (ne : x ≠ y) (op : x+y ≠ 546) (q : Pin c 1 d) (nz : d ≠ 182)
    (clean : ∀ i : Colour, i ≠ 0 → i ≠ 1 → Clean c i) : False := by
  by_cases small : Cover c 0 [364,x,opposite x,y,opposite y]
  · exact narrow s p small (by exact Nat.le_refl 5) q nz clean
  obtain ⟨u,g,lk⟩ := cut_five s cover small
  obtain ⟨side,cross⟩ := p
  have parts : TwoParts c 0 [] := ⟨side,cross⟩
  have split : Divides c side := fun a b l => by simpa using cross a b l
  rcases g with g|g
  · obtain ⟨a,b,u⟩ := transfer s split cover hx hy ⟨hy.1,cy⟩ ne op g lk
    exact u.impossible s parts q nz clean
  have reverse : Cover c 0 (marks 182 y x) := by
    intro a b l
    have r := cover _ _ l
    simp only [marks,List.mem_cons,List.not_mem_nil,or_false] at *
    grind
  obtain ⟨a,b,u⟩ := transfer s split reverse hy hx ⟨hx.1,cx⟩ ne.symm
    (by rw [Nat.add_comm]; exact op) g lk
  exact u.impossible s parts q nz clean

end ClassicalSchur.Coupled.Three
