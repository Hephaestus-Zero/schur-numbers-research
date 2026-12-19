/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Neighbours

/-! # Two-colour paths in a set missing two colours

A path with a fixed ordered pair of good colours is determined by its
endpoints. Counting the middle vertices increases the number of forced
deficient edges from 18 to 26 on twelve points.
-/

namespace ClassicalSchur.Residues.Paths
open Neighbours
open scoped Classical
noncomputable section

variable {w : Word} {a b c e : Colour} {X S : Family} {x : R}

def deg (X S : Family) (x : R) := size (both (shift X x) S)

def edge (X S : Family) (x y : R) := X x ∧ X y ∧ S (y + -x)

def directed (X S : Family) := total fun x => total fun y => hit (edge X S x y)

def path (X S T : Family) (x y z : R) :=
  X x ∧ X y ∧ X z ∧ S (x + -y) ∧ T (x + -z)

theorem reverse (h : symm S) (x y : R) : S (x + -y) ↔ S (y + -x) := by
  have inv (p q : R) : -(p + -q) = q + -p := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.neg_def]
    omega
  constructor
  · intro k
    simpa only [inv] using h _ k
  · intro k
    simpa only [inv] using h _ k

private theorem at_vertex (X S : Family) (x : R) :
    (total fun y => hit (X y ∧ S (y + -x))) = deg X S x := by
  rw [← total_shift _ x]
  simp only [plus_assoc,plus_neg,Fin.add_zero]
  rfl

theorem row (hx : X x) (S : Family) :
    (total fun y => hit (edge X S x y)) = deg X S x := by
  simp only [edge,hx,true_and]
  exact at_vertex X S x

theorem centre (hx : X x) {T : Family} (s : symm S) (t : symm T) :
    (total fun y => total fun z => hit (path X S T x y z)) = deg X S x * deg X T x := by
  have eq (y z : R) : hit (path X S T x y z) =
      hit (X y ∧ S (y + -x)) * hit (X z ∧ T (z + -x)) := by
    have q : path X S T x y z ↔ (X y ∧ S (y + -x)) ∧ (X z ∧ T (z + -x)) := by
      simp only [path,hx,reverse s x y,reverse t x z]
      grind
    rw [q]
    by_cases m : X y ∧ S (y + -x) <;> simp [m,hit]
  have step (y : R) : (total fun z => hit (path X S T x y z)) =
      hit (X y ∧ S (y + -x)) * deg X T x := by
    simp only [eq]
    rw [Nat.mul_comm]
    simp only [Nat.mul_comm (hit (X y ∧ S (y + -x))),total_mul,at_vertex]
  simp only [step,total_mul,at_vertex]

theorem ends (h : Packing.Four w a b c e) (u : avoids w a X) (v : avoids w b X)
    (y z : R) :
    (total fun x => hit (path X (good w c) (good w e) x y z)) ≤
      hit (X y ∧ X z ∧ y ≠ z) := by
  let Y := fun x => path X (good w c) (good w e) x y z
  by_cases m : X y ∧ X z ∧ y ≠ z
  · rw [yes m]
    exact two_left (S:=Y) h.proper h.ab h.ac h.ad h.bc h.bd h.cd
      (u.sub fun _ k => k.1) (v.sub fun _ k => k.1)
      (((good_avoids h.proper c).shifted (-y)).sub fun _ k => k.2.2.2.1)
      (((good_avoids h.proper e).shifted (-z)).sub fun _ k => k.2.2.2.2)
  · rw [no m]
    have empty : size Y = 0 := by
      apply size_zero
      rintro x ⟨_,p,q,l,r⟩
      exact m ⟨p,q,fun eq => h.cd (unique l (eq.symm ▸ r))⟩
    exact Nat.le_of_eq empty

private theorem total_paths (h : Packing.Four w a b c e)
    (u : avoids w a X) (v : avoids w b X) :
    (total fun x => total fun y => total fun z => hit (path X (good w c) (good w e) x y z))
      + size X ≤ size X * size X := by
  let f := fun x y z => hit (path X (good w c) (good w e) x y z)
  have line (y : R) :
      (total fun x => total fun z => f x y z) + hit (X y) ≤ hit (X y) * size X := by
    rw [total_swap]
    have step (z : R) :
        (total fun x => f x y z) + hit (z = y) * hit (X y) ≤ hit (X z) * hit (X y) := by
      have k : (total fun x => f x y z) ≤ hit (X y ∧ X z ∧ y ≠ z) := ends h u v y z
      by_cases t : z = y
      · subst z
        by_cases b : X y <;> simp [b,hit] at k ⊢ <;> omega
      · by_cases b : X y <;> by_cases g : X z <;>
          simp [t,Ne.symm t,b,g,hit] at k ⊢ <;> omega
    have q := total_mono step
    rw [total_add,total_mul,total_mul,one_point,Nat.one_mul] at q
    rw [Nat.mul_comm]
    exact q
  have p := total_mono line
  rw [total_add,total_mul, total_swap (fun y x => total fun z => f x y z)] at p
  exact p


private theorem local_bound (h : Packing.Four w a b c e)
    (u : avoids w a X) (v : avoids w b X) (hx : X x)
    (cov : ∀ d, shift X x d → holes w d ∨ good w c d ∨ good w e d) :
    size X * 4 ≤
      (total fun y => total fun z => hit (path X (good w c) (good w e) x y z)) +
        (total fun y => hit (edge X (missing w) x y))*4 + 20 := by
  have bound {i : Colour} (p : a ≠ i) (q : b ≠ i) : deg X (good w i) x ≤ 4 :=
    three_left h.proper h.ab p q ((u.shifted x).sub fun _ m => m.1)
      ((v.shifted x).sub fun _ m => m.1) ((good_avoids h.proper i).sub fun _ m => m.2)
  have red := bound h.ac h.bc
  have blue := bound h.ad h.bd
  have l := size_cover cov
  have k : size (both (shift X x) (holes w)) ≤ 1 + deg X (missing w) x := by
    rw [← one_point 0]
    unfold deg size
    rw [← total_add]
    apply total_mono
    intro y
    by_cases m : both (shift X x) (holes w) y
    · rw [yes m]
      by_cases z : y = 0
      · rw [yes z]
        omega
      · rw [yes (show both (shift X x) (missing w) y from ⟨m.1,z,m.2⟩)]
        omega
    · rw [no m]
      exact Nat.zero_le _
  rw [size_shift] at l
  rw [row hx,centre hx (fun _ p => good_neg p) (fun _ p => good_neg p)]
  have arith (r t : Nat) (p : r ≤ 4) (q : t ≤ 4) : 4*r+4*t ≤ r*t+16 := by
    have less := Nat.mul_le_mul_right (4-t) p
    rw [Nat.mul_sub,Nat.mul_sub] at less
    have m := Nat.mul_le_mul_left r q
    have j := Nat.mul_le_mul_left 4 q
    rw [Nat.mul_comm r 4] at less m
    omega
  have a' := arith _ _ red blue
  unfold deg at *
  omega

/-- If n points avoid two colours, then 4 times the number of directed
deficient edges is at least n*(3*n-19). -/
theorem lower (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X)
    (v : avoids w b X) :
    size X * (3*size X - 19) ≤ directed X (missing w) * 4 := by
  by_cases empty : size X = 0
  · rw [empty,Nat.zero_mul]
    exact Nat.zero_le _
  obtain ⟨z,hz⟩ := of_pos (Nat.pos_of_ne_zero empty)
  obtain ⟨c,e,ac,ae,bc,be,ce,cov⟩ := Neighbours.palette pr ab u v hz
  have h : Packing.Four w a b c e := ⟨pr,ab,ac,ae,bc,be,ce⟩
  have each (x : R) : hit (X x) * (size X*4) ≤
      (total fun y => total fun z => hit (path X (good w c) (good w e) x y z)) +
      (total fun y => hit (edge X (missing w) x y))*4 + hit (X x)*20 := by
    by_cases m : X x
    · rw [yes m,Nat.one_mul,Nat.one_mul]
      exact local_bound h u v m (cov x m)
    · rw [no m,Nat.zero_mul]
      exact Nat.zero_le _
  have k := total_mono each
  rw [total_mul,total_add,total_add,total_mul,total_mul] at k
  have t := total_paths h u v
  rw [Nat.mul_sub, Nat.mul_left_comm (size X) 3]
  change size X * (size X*4) ≤ _ + directed X (missing w)*4 + size X*20 at k
  rw [← Nat.mul_assoc] at k
  omega

theorem parity (X : Family) (s : symm S) (nz : ¬S 0) :
    ∃ k, directed X S = 2*k := by
  let f := fun x y : R => hit (edge X S x y ∧ x.val < y.val)
  have h (x y : R) : hit (edge X S x y) = f x y + f y x := by
    have e : edge X S y x ↔ edge X S x y := by
      simp only [edge,reverse s x y]
      grind
    by_cases p : x.val < y.val
    · simp [f,e,p,show ¬ y.val < x.val by omega,hit]
    by_cases q : y.val < x.val
    · simp [f,e,q,p,hit]
    have eq : x = y := Fin.ext (by omega)
    subst y
    simp [f,edge,plus_neg,nz,hit]
  refine ⟨total fun x => total (f x),?_⟩
  unfold directed
  simp only [h,total_add]
  rw [total_swap (fun x y => f y x),Nat.two_mul]

theorem missing_neg (w : Word) : symm (missing w) := by
  intro d h
  constructor
  · intro e
    have k := congrArg (fun x : R => -x) e
    rw [neg_neg_R] at k
    exact h.1 k
  · rintro ⟨c,m⟩
    have t := good_neg m
    rw [neg_neg_R] at t
    exact h.2 ⟨_,t⟩

theorem twenty_six (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X)
    (v : avoids w b X) (big : 12 ≤ size X) :
    52 ≤ directed X (missing w) := by
  obtain ⟨k,eq⟩ := parity X (missing_neg w) (fun h => h.1 rfl)
  have := lower pr ab u v
  have := Nat.mul_le_mul big (show 17 ≤ 3*size X-19 by omega)
  omega


theorem upper (X S : Family) {k : Nat} (b : ∀ d, S d → copies X d ≤ k) :
    directed X S ≤ size S * k := by
  let f := fun x d : R => hit (X x ∧ S d ∧ X (x+d))
  have eq (x : R) : (total fun y => hit (edge X S x y)) = total (f x) := by
    rw [← total_shift _ x]
    apply congrArg total
    funext d
    simp only [edge,plus_assoc,plus_neg,Fin.add_zero,f]
    rw [plus_comm d x,show X (x+d) ∧ S d ↔ S d ∧ X (x+d) from And.comm]
  have le (d : R) : (total fun x => f x d) ≤ hit (S d)*k := by
    by_cases m : S d
    · simp only [f,m,true_and,yes,Nat.one_mul]
      exact b d m
    · simp only [f,m,false_and,and_false,no not_false,Nat.zero_mul,total_const,
        Nat.mul_zero,Nat.le_refl]
  unfold directed
  simp only [eq]
  rw [total_swap]
  have h := total_mono le
  rw [total_mul] at h
  exact h

theorem four_starts (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X)
    (v : avoids w b X) (few : (noncentral w).length ≤ 8) (big : 12 ≤ size X) :
    ∃ d, missing w d ∧ 4 ≤ copies X d := by
  apply Classical.byContradiction
  intro none
  have bound (d : R) (h : missing w d) : copies X d ≤ 3 := by
    have t : ¬4 ≤ copies X d := fun l => none ⟨d,h,l⟩
    omega
  have := upper X (missing w) bound
  have := twenty_six pr ab u v big
  have := number w
  omega

theorem intersection (pr : Proper 546 w) (ab : a ≠ b) (s : R)
    (few : (noncentral w).length ≤ 8) (big : 12 ≤ size (Packing.cross w a b s)) :
    let Y := Packing.cross w a b s
    52 ≤ directed Y (missing w) ∧
    ∃ d x y, missing w d ∧ 4 ≤ copies Y d ∧
      Y x ∧ Y (x+d) ∧ Y y ∧ Y (y+d) ∧ x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x := by
  have u : avoids w a (Packing.cross w a b s) := (good_avoids pr a).sub fun _ m => m.1
  have v : avoids w b (Packing.cross w a b s) :=
    ((good_avoids pr b).shifted s).sub fun _ m => m.2
  obtain ⟨d,h,m⟩ := four_starts pr ab u v few big
  obtain ⟨x,y,ok⟩ := Neighbours.disjoint h.1 (Nat.le_trans (by decide) m)
  exact ⟨twenty_six pr ab u v big,d,x,y,h,m,ok⟩

end
end ClassicalSchur.Residues.Paths
