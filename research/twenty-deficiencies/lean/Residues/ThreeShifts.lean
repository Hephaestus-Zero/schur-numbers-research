/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Threshold

/-! # A local certificate with three translations

Work on the 182 residues. A fibre modulo 91 consists of p and p+91.
Three pointwise inequalities on the first set force contradictory
occupancies in the other two sets.
-/

namespace ClassicalSchur.Residues.ThreeShifts
open scoped Classical
noncomputable section

variable {A B C : Family} {p q r v d e f : R} {n : Nat}

def count (S : Family) (a : R) := hit (S a) + hit (S (a+91))

def slots (a x : R) :=
  hit (x = a) + hit (x = -a) + hit (x = a+91) + hit (x = -(a+91))

def pair (S : Family) (a x : R) :=
  hit (S (x+a)) + hit (S (x + -a))

/-- p, q, r, v name the fibres 1, 28, 29 and 31 in some coordinates.
Only their additive relations matter. d, e and f may be any shifts. -/
structure Certificate (S : Family) (p q r v d e f : R) : Prop where
  sum : p+q = r
  twice : v+v = -r ∨ v+v = -(r+91)
  first : ∀ x, ¬S x → x ≠ 0 → x ≠ 91 →
    1 ≤ pair S d x + slots p x
  second : ∀ x, ¬S x → x ≠ 0 → x ≠ 91 →
    1 + slots p x ≤ pair S e x + slots r x + slots v x
  third : ∀ x, ¬S x → x ≠ 0 → x ≠ 91 →
    1 ≤ pair S f x + slots q x + slots v x

def charge (S : Family) (cost : R → Nat) :=
  total fun x => cost x * hit (S x)

theorem add (S : Family) (u w : R → Nat) :
    charge S (fun x => u x + w x) = charge S u + charge S w := by
  simp only [charge,Nat.add_mul,total_add]

private theorem point (S : Family) (a : R) :
    charge S (fun x => hit (x = a)) = hit (S a) := by
  have h (x : R) : hit (x = a) * hit (S x) = hit (x = a) * hit (S a) := by
    by_cases e : x = a
    · rw [e]
    · rw [no e,Nat.zero_mul,Nat.zero_mul]
  simp only [charge,h,total_mul,one_point,Nat.one_mul]

theorem fibre (sym : symm B) (a : R) :
    charge B (slots a) = 2 * count B a := by
  have eq (t : R) : B (-t) = B t := propext
    ⟨fun k => by simpa only [neg_neg_R] using sym (-t) k,sym t⟩
  unfold slots
  rw [add,add,add,point,point,point,point,eq,eq]
  unfold count
  omega

private theorem part (A B : Family) (a : R) :
    charge B (fun x => hit (A (x+a))) = size (both B (shift A a)) := by
  apply congrArg total
  funext x
  by_cases b : B x <;> simp [hit,both,shift,b]

theorem bound (g : Geometry A B C n) (c : size C = 38) (a : R) :
    charge B (pair A a) ≤ 36 := by
  have h (s : R) := (Threshold.intersection g.swap s).2.1
  unfold pair
  rw [add,part,part]
  have l := h a
  have k := h (-a)
  rw [c] at l k
  omega

private theorem compare (g : Geometry A B C n) {u w : R → Nat}
    (ineq : ∀ x, ¬A x → x ≠ 0 → x ≠ 91 → u x ≤ w x) :
    charge B u ≤ charge B w := by
  apply total_mono
  intro x
  by_cases b : B x
  · exact Nat.mul_le_mul_right _ (ineq x (fun a => g.ab _ a b)
      (fun h => g.bb.2.2.1 (h ▸ b)) (fun h => g.bb.2.2.2 (h ▸ b)))
  · simp only [no b,Nat.mul_zero,Nat.le_refl]

theorem constraints (g : Geometry A B C n) (b : size B = 38) (c : size C = 38)
    (cert : Certificate A p q r v d e f) :
    1 ≤ count B p ∧ 2 ≤ count B r + count B v ∧ 1 ≤ count B q + count B v := by
  have h : charge B (fun _ => 1) = 38 := by simpa only [charge,Nat.one_mul,size] using b
  have l := compare (u:=fun _ => 1) (w:=fun x => pair A d x + slots p x) g cert.first
  have m := compare (u:=fun x => 1 + slots p x)
    (w:=fun x => pair A e x + slots r x + slots v x) g cert.second
  have t := compare (u:=fun _ => 1)
    (w:=fun x => pair A f x + slots q x + slots v x) g cert.third
  rw [add,h,fibre g.bb.1] at l
  rw [add,add,add,h,fibre g.bb.1,fibre g.bb.1,fibre g.bb.1] at m
  rw [add,add,h,fibre g.bb.1,fibre g.bb.1] at t
  have := bound g c d
  have := bound g c e
  have := bound g c f
  omega


private theorem exists_slot (h : 1 ≤ count B p) : B p ∨ B (p+91) := by
  by_cases hp : B p
  · exact .inl hp
  by_cases hq : B (p+91)
  · exact .inr hq
  simp [count,hp,hq,hit] at h

private theorem both_slots (h : 2 ≤ count B p) : B p ∧ B (p+91) := by
  unfold count hit at h
  split at h <;> split at h <;> first | omega | exact ⟨by assumption,by assumption⟩

private theorem add_slot (u : B p ∨ B (p+91)) (w : B q ∨ B (q+91))
    (eq : p+q = r) (bad : B r ∧ B (r+91)) (sp : sparse B) : False := by
  have same : p+91+(q+91) = p+q := by
    rw [plus_assoc,← plus_assoc 91,plus_comm 91 q,plus_assoc q,
      show (91:R)+91 = 0 from rfl,Fin.add_zero]
  rcases u with u | u <;> rcases w with w | w
  · exact sp q w p u (by rw [shift,eq]; exact bad.1)
  · exact sp (q+91) w p u (by rw [shift,← plus_assoc,eq]; exact bad.2)
  · exact sp q w (p+91) u (by
      rw [shift,plus_assoc,plus_comm 91 q,← plus_assoc,eq]
      exact bad.2)
  · exact sp (q+91) w (p+91) u (by rw [shift,same,eq]; exact bad.1)

theorem forced (g : Geometry A B C n) (b : size B = 38) (c : size C = 38)
    (cert : Certificate A p q r v d e f) :
    2 ≤ count B r + count B v ∧ ¬B (-(v+v)) := by
  obtain ⟨i,j,k⟩ := constraints g b c cert
  have h : 1 ≤ count B v := by
    apply Classical.byContradiction
    intro z
    exact add_slot (exists_slot i) (exists_slot (B:=B) (p:=q) (by omega))
      cert.sum (both_slots (by omega)) g.bb.2.1
  refine ⟨j,?_⟩
  intro m
  have bad : B (v+v) := by simpa only [neg_neg_R] using g.bb.1 _ m
  rcases exists_slot h with t|t
  · exact g.bb.2.1 v t v t bad
  · have same : v+91+(v+91) = v+v := by
      rw [plus_assoc,← plus_assoc 91,plus_comm 91 v,plus_assoc v,
        show (91:R)+91 = 0 from rfl,Fin.add_zero]
    exact g.bb.2.1 _ t _ t (by rw [shift,same]; exact bad)

private theorem one (dis : separate B C) (x : R) : hit (B x) + hit (C x) ≤ 1 := by
  by_cases b : B x
  · rw [yes b,no (dis _ b)]
    decide
  · simp [hit,b]; split <;> omega

theorem exclude (g : Geometry A B C n) (b : size B = 38) (c : size C = 38)
    (cert : Certificate A p q r v d e f) : False := by
  obtain ⟨lb,nb⟩ := forced g b c cert
  obtain ⟨lc,nc⟩ := forced g.turn.turn.swap c b cert
  have := one g.bc v
  have := one g.bc (v+91)
  have := one g.bc r
  have := one g.bc (r+91)
  unfold count at lb lc
  rcases cert.twice with h|h <;> rw [h,neg_neg_R] at nb nc <;>
    rw [no nb] at lb <;> rw [no nc] at lc <;> omega

end
end ClassicalSchur.Residues.ThreeShifts
