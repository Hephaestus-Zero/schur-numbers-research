/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Mass

/-! # Two disjoint pairs of colours

For two intersections X = A ∩ (B-u) and Y = C ∩ (D-v), any
translate of X meets Y at most once. Four translates are forbidden,
with coincidences only at special shifts. This applies to all words.
-/

namespace ClassicalSchur.Residues.Packing
open scoped Classical
noncomputable section

variable {w : Word} {a b c d : Colour} {X Y H K : Family} {u v : R}

structure Four (w : Word) (a b c d : Colour) : Prop where
  proper : Proper 546 w
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

def cross (w : Word) (a b : Colour) (u : R) := both (good w a) (shift (good w b) u)

def row (X Y : Family) (s : R) := size (both X (shift Y s))

theorem one (h : Four w a b c d)
    (p : avoids w a X) (q : avoids w b X) (r : avoids w c Y) (s : avoids w d Y) (t : R) :
    row X Y t ≤ 1 :=
  two_left h.proper h.ab h.ac h.ad h.bc h.bd h.cd
    (p.sub fun _ m => m.1) (q.sub fun _ m => m.1)
    ((r.shifted t).sub fun _ m => m.2) ((s.shifted t).sub fun _ m => m.2)

theorem contained (lim : ∀ t, row X Y t ≤ 1)
    (inc : ∀ t x, X x → Y (x+t) → K t) : size X * size Y ≤ size K := by
  have f (t : R) : row X Y t ≤ hit (K t) := by
    by_cases m : K t
    · rw [yes m]
      exact lim t
    · have z : row X Y t = 0 := size_zero fun x g => m (inc _ _ g.1 g.2)
      rw [z,no m]; decide
  have e := total_mono f
  unfold row at e
  rw [incidences] at e
  exact e

/-- Two colours are excluded on all differences within H. At most four
    points from either remaining colour occur in H. -/
theorem four (h : Four w a b c d) (p : avoids w a H) (q : avoids w b H)
    (mem : ∀ x, X x → H x) (r : avoids w c X) : size X ≤ 4 :=
  three_left h.proper h.ab h.ac h.bc (p.sub mem) (q.sub mem) r

/-- X and Y can lie in different cosets, so their differences
    lie in a third coset K of the same size. -/
theorem seven (h : Four w a b c d)
    (p : avoids w a X) (q : avoids w b X) (r : avoids w c X)
    (p' : avoids w a Y) (q' : avoids w b Y) (s : avoids w d Y)
    (inc : ∀ t x, X x → Y (x+t) → K t) (small : size K ≤ 15) :
    size X ≤ 4 ∧ size Y ≤ 4 ∧ size X + size Y ≤ 7 := by
  have m := three_left h.proper h.ab h.ac h.bc p q r
  have n := three_left h.proper h.ab h.ad h.bd p' q' s
  have lim (t : R) : row X Y t ≤ 1 :=
    two_left h.proper h.ab h.ac h.ad h.bc h.bd h.cd
      (p.sub fun _ e => e.1) (q.sub fun _ e => e.1)
      (r.sub fun _ e => e.1) ((s.shifted t).sub fun _ e => e.2)
  have z := contained lim inc
  refine ⟨m,n,?_⟩
  by_cases b : size X = 4
  · rw [b] at z
    omega
  · omega

theorem intersection (h : Four w a b c d) (u v t : R) :
    row (cross w a b u) (cross w c d v) t ≤ 1 :=
  one h ((good_avoids h.proper a).sub fun _ m => m.1)
    (((good_avoids h.proper b).shifted u).sub fun _ m => m.2)
    ((good_avoids h.proper c).sub fun _ m => m.1)
    (((good_avoids h.proper d).shifted v).sub fun _ m => m.2) t

theorem empty (h : Four w a b c d) (u v : R) :
    ∀ t, t = 0 ∨ t = u ∨ t = -v ∨ t = u + -v →
      row (cross w a b u) (cross w c d v) t = 0 := by
  intro t step
  refine size_zero ?_
  rintro x ⟨⟨i,j⟩,⟨k,l⟩⟩
  change good w a x at i
  change good w b (x+u) at j
  change good w c (x+t) at k
  change good w d (x+t+v) at l
  rcases step with rfl|rfl|rfl|rfl
  · rw [Fin.add_zero] at k
    exact h.ac (unique i k)
  · exact h.bc (unique j k)
  · rw [plus_assoc,neg_plus,Fin.add_zero] at l
    exact h.ad (unique i l)
  · rw [← plus_assoc x u,plus_assoc (x+u),neg_plus,Fin.add_zero] at l
    exact h.bd (unique j l)

private theorem row_limit (lim : ∀ t, row X Y t ≤ 1) (ne : u ≠ 0)
    (z : row X Y 0 = 0) (s : row X Y u = 0) :
    size X * size Y ≤ 180 ∧
    (size X * size Y = 180 → ∀ t, row X Y t = 0 → t = 0 ∨ t = u) := by
  let f (t : R) := row X Y t + hit (t = 0) + hit (t = u)
  have le (t : R) : f t ≤ 1 := by
    unfold f
    by_cases e : t = 0
    · subst t
      rw [z,yes rfl,no ne.symm]; decide
    by_cases g : t = u
    · subst t
      rw [s,no ne,yes rfl]; decide
    rw [no e,no g,Nat.add_zero]
    exact lim t
  have count : total f = size X * size Y + 2 := by
    unfold f row
    rw [total_add,total_add,incidences,one_point,one_point]
  have l := total_mono (g:=fun _ => 1) le
  rw [total_const] at l
  refine ⟨by omega,?_⟩
  intro e t g
  by_cases n : t = 0
  · exact .inl n
  by_cases j : t = u
  · exact .inr j
  have eq : f t = 0 := by simp [f,g,n,j]
  have lead (x : R) : f x + hit (x=t) ≤ 1 := by
    by_cases w : x = t
    · subst x
      rw [eq,yes rfl]; decide
    rw [no w,Nat.add_zero]
    exact le x
  have := total_mono (g:=fun _ => 1) lead
  rw [total_add,one_point,total_const] at this
  omega

private theorem zero (ab : a ≠ b) (w : Word) : size (cross w a b 0) = 0 := by
  refine size_zero fun x m => ab (unique m.1 ?_)
  simpa only [shift,Fin.add_zero] using m.2

theorem capacity (h : Four w a b c d) (u v : R) :
    size (cross w a b u) * size (cross w c d v) ≤ 180 ∧
    (size (cross w a b u) * size (cross w c d v) = 180 → u = 91 ∧ v = 91) := by
  by_cases e : u = 0
  · subst u
    rw [zero h.ab,Nat.zero_mul]; omega
  by_cases f : v = 0
  · subst v
    rw [zero h.cd,Nat.mul_zero]; omega
  have z := empty h u v
  obtain ⟨bnd,eq⟩ := row_limit (intersection h u v) e (z 0 (.inl rfl)) (z u (.inr (.inl rfl)))
  refine ⟨bnd,?_⟩
  intro tight
  have a1 := eq tight _ (z _ (.inr (.inr (.inl rfl))))
  have a2 := eq tight _ (z _ (.inr (.inr (.inr rfl))))
  simp only [Fin.ext_iff, Fin.val_add, Fin.neg_def] at a1 a2 f e ⊢
  change ¬v.val = 0 at f
  change ¬u.val = 0 at e
  change u.val = 91 ∧ v.val = 91
  simp only [Fin.val_zero] at a1 a2
  omega

private theorem even_cross (pr : Proper 546 w) (a b : Colour) :
    ∃ j, size (cross w a b 91) = 2*j := by
  have z : classSet (cross w a b 91) := by
    refine ⟨?_,fun _ m _ n g => good_free pr a _ m.1 _ n.1 g.1,fun m => m.1.1 rfl,?_⟩
    · rintro x ⟨k,l⟩
      refine ⟨good_neg k,?_⟩
      have r := good_neg l
      have e : -(x+(91 : R)) = -x + 91 := by
        apply Fin.ext
        simp only [Fin.neg_def,Fin.val_add]
        change (182 - (x.val + 91)%182)%182 = ((182-x.val)%182 + 91)%182
        omega
      rw [e] at r
      exact r
    · intro m
      have k : good w b (91+91) := m.2
      exact k.1 rfl
  obtain ⟨l,_,_,_,e⟩ := sign_count z
  exact ⟨_,e⟩

theorem twelve (h : Four w a b c d) (p : 12 ≤ size (cross w a b u)) :
    size (cross w c d v) ≤ 14 := by
  obtain ⟨bnd,eq⟩ := capacity h u v
  have le := Nat.mul_le_mul_right (size (cross w c d v)) p
  by_cases e : size (cross w c d v) = 15
  · have u := (eq (by omega)).2
    rw [u] at e
    obtain ⟨_,k⟩ := even_cross h.proper c d
    omega
  omega

theorem fifteen (h : Four w a b c d) (p : 15 ≤ size (cross w a b u)) :
    size (cross w c d v) ≤ 11 := by
  have k : Four w c d a b := ⟨h.proper,h.cd,h.ac.symm,h.bc.symm,h.ad.symm,h.bd.symm,h.ab⟩
  by_cases z : 12 ≤ size (cross w c d v)
  · have y := twelve (v:=u) k z
    omega
  omega

private theorem doubleton {x y : R} (p : X x) (q : X y) (e : x ≠ y) :
    2 ≤ size X := by
  have h (t : R) : hit (t=x) + hit (t=y) ≤ hit (X t) := by
    by_cases a : t = x
    · subst t
      rw [yes rfl,no e,yes p]; decide
    by_cases b : t = y
    · subst t
      rw [no a,yes rfl,yes q]; decide
    rw [no a,no b]
    exact Nat.zero_le _
  have z := total_mono h
  rw [total_add,one_point,one_point] at z
  exact z

theorem no_common (h : Four w a b c d)
    (p : avoids w a X) (q : avoids w b X) (r : avoids w c X) (s : avoids w d Y)
    (ne : u ≠ 0) (j : diff X u) (k : diff Y u) : False := by
  obtain ⟨x,hx,hxu⟩ := j
  obtain ⟨y,hy,hyu⟩ := k
  let t := -x+y
  have g : x+t = y := by
    unfold t
    rw [← plus_assoc,plus_neg,Fin.zero_add]
  have step : x+u+t = y+u := by rw [plus_assoc,plus_comm u,← plus_assoc,g]
  have sep : x ≠ x+u := by
    intro e
    apply ne
    have := congrArg (fun z => -x + z) e
    simp only [← plus_assoc,neg_plus,Fin.zero_add] at this
    exact this.symm
  have m := doubleton (X:=both X (shift Y t)) (x:=x) (y:=x+u)
    ⟨hx,by unfold shift; rwa [g]⟩ ⟨hxu,by unfold shift; rwa [step]⟩ sep
  have z : size (both X (shift Y t)) ≤ 1 :=
    two_left h.proper h.ab h.ac h.ad h.bc h.bd h.cd
      (p.sub fun _ e => e.1) (q.sub fun _ e => e.1)
      (r.sub fun _ e => e.1) ((s.shifted t).sub fun _ e => e.2)
  omega

/-- If the union is closed under any nonzero translation, one of
    the two parts has at most one point. The step need not have order two. -/
theorem periodic (h : Four w a b c d)
    (p : avoids w a X) (q : avoids w b X) (r : avoids w c X)
    (p' : avoids w a Y) (q' : avoids w b Y) (s : avoids w d Y)
    (ne : u ≠ 0) (closed : ∀ x, X x ∨ Y x → X (x+u) ∨ Y (x+u)) :
    size X ≤ 1 ∨ size Y ≤ 1 := by
  by_cases step : diff X u
  · have no : ¬diff Y u := no_common h p q r s ne step
    have sub (x : R) (m : Y x) : shift X u x := by
      rcases closed x (.inr m) with e|e
      · exact e
      exact False.elim (no ⟨x,m,e⟩)
    exact .inr (two_left h.proper h.ab h.ac h.ad h.bc h.bd h.cd p' q'
      ((r.shifted u).sub sub) s)
  have sub (x : R) (m : X x) : shift Y u x := by
    rcases closed x (.inl m) with e|e
    · exact False.elim (step ⟨x,m,e⟩)
    exact e
  exact .inl (two_left h.proper h.ab h.ac h.ad h.bc h.bd h.cd p q r
    ((s.shifted u).sub sub))

end
end ClassicalSchur.Residues.Packing
