/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Mass

/-! # Local rejection rules for the balanced case

These lemmas justify individual cuts. The catalogue and its exhaustive
traversal in the C++ program remain outside the Lean proof.
-/

namespace ClassicalSchur.Residues
open scoped Classical
noncomputable section

variable {A B C U V K : Family}

theorem lost_hits (p : ∀ x, A x → U x) (q : ∀ x, B x → V x) :
    size (both U V) + size A + size B ≤ size (both A B) + size U + size V := by
  unfold size
  rw [← total_add,← total_add,← total_add,← total_add]
  apply total_mono
  intro x
  have := p x
  have := q x
  by_cases a : A x <;> by_cases b : B x <;> by_cases u : U x <;> by_cases v : V x <;>
    simp [both,hit,a,b,u,v] <;> grind

theorem forced_difference (p : ∀ x, A x → U x) {d : R}
    (many : 2*size U < size (both U (shift U d)) + 2*size A) :
    diff A d := by
  have b := lost_hits (V:=shift U d) (B:=shift A d) p (fun _ h => p _ h)
  rw [size_shift,size_shift] at b
  exact of_pos (S:=both A (shift A d)) (by omega)

theorem Geometry.two_cosets {mass : Nat} (g : Geometry A B C mass) (a : inside K A) (b : inside K B) :
    size (both K C) ≤ 4 :=
  g.four _ ((inside.sub fun _ h => h.1).trans a)
    ((inside.sub fun _ h => h.1).trans b) (inside.sub fun _ h => h.2)

/-- A coset containing more than half of its points in C has all its
differences in C-C. This rules out 4 of 7 since 7 exceeds four. -/
theorem Geometry.coset {mass : Nat} (g : Geometry A B C mass) (a : inside K A) (b : inside K B)
    (big : 5 ≤ size K) (closed : ∀ d, diff K d → ∀ x, K (x+d) → K x) :
    2 * size (both K C) ≤ size K := by
  apply Classical.byContradiction
  intro no
  have cover : inside K C := by
    intro d h
    have n := incl_overlap (S:=K) (A:=both K C) (B:=shift (both K C) d)
      (fun _ m => m.1) (fun x m => closed d h x m.1)
    rw [size_shift] at n
    obtain ⟨x,u,v⟩ := of_pos (S:=both (both K C) (shift (both K C) d)) (by omega)
    exact ⟨x,u.2,v.2⟩
  have := g.four K a b cover
  omega

theorem Geometry.seven {mass : Nat} (g : Geometry A B C mass) (a : inside K A) (b : inside K B)
    (n : size K = 7) (closed : ∀ d, diff K d → ∀ x, K (x+d) → K x) :
    size (both K C) ≤ 3 := by
  have := g.coset a b (by omega) closed
  omega


/-- Shift the sum over lost hits back to the actual label. -/
def loss (T A : Family) (s : R) :=
  size (fun y => ¬ A y ∧ T (y + -s))

private theorem loss_eq (T A : Family) (s : R) :
    loss T A s = size (fun x => T x ∧ ¬ A (x+s)) := by
  unfold loss size
  rw [← total_shift (fun y => hit (¬ A y ∧ T (y + -s))) s]
  apply congrArg total
  funext x
  rw [plus_assoc,plus_neg,Fin.add_zero,And.comm]

theorem Geometry.row_loss {mass : Nat} (g : Geometry A B C mass) (T : Family) (s t : R) :
    size T - 4 ≤ loss T A 0 + loss T B s + loss T C t := by
  let F : Family := fun x => T x ∧ A x ∧ B (x+s) ∧ C (x+t)
  have small : size F ≤ 4 := g.four F (inside.sub (fun _ h => h.2.1))
    ((inside.sub fun _ h => h.2.2.1).trans ((inside.self B).shifted s))
    ((inside.sub fun _ h => h.2.2.2).trans ((inside.self C).shifted t))
  have le : size T ≤ size F + loss T A 0 + loss T B s + loss T C t := by
    rw [loss_eq,loss_eq,loss_eq]
    unfold size
    rw [← total_add,← total_add,← total_add]
    apply total_mono
    intro x
    by_cases h : T x
    · by_cases a : A x <;> by_cases b : B (x+s) <;> by_cases c : C (x+t) <;>
        simp [hit,F,h,a,b,c]
    · rw [no h]
      exact Nat.zero_le _
  omega

/-- Sum the credits for individual residues. For symmetric supports
the two residues with one sign are grouped in the executable. -/
def credits (T : R → R → Family) (w : R → R → Nat) (A : Family) (d : R → R → R) :=
  total fun y => total fun s => total fun t =>
    hit (¬A y ∧ T s t (y + -d s t)) * w s t

private theorem credits_eq (T : R → R → Family) (w : R → R → Nat)
    (A : Family) (d : R → R → R) : credits T w A d =
    total (fun s => total (fun t => loss (T s t) A (d s t) * w s t)) := by
  unfold credits loss size
  rw [total_swap]
  apply congrArg total
  funext s
  rw [total_swap]
  apply congrArg total
  funext t
  exact total_mul _ _

theorem Geometry.weighted {mass : Nat} (g : Geometry A B C mass)
    (T : R → R → Family) (w : R → R → Nat) :
    total (fun s => total (fun t => (size (T s t) - 4) * w s t)) ≤
      credits T w A (fun _ _ => 0) + credits T w B (fun s _ => s) +
        credits T w C (fun _ t => t) := by
  rw [credits_eq,credits_eq,credits_eq,← total_add,← total_add]
  apply total_mono
  intro s
  rw [← total_add,← total_add]
  apply total_mono
  intro t
  simpa only [Nat.add_mul] using Nat.mul_le_mul_right (w s t) (g.row_loss (T s t) s t)

end
end ClassicalSchur.Residues
