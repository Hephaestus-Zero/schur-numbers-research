/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Paths

/-! # The cost of intersections over all shifts

For each fixed difference, counting the intersections which realize it
is an incidence identity. Weighting by the missing differences couples
the path bounds at all shifts. No density or finite search is required.
-/

namespace ClassicalSchur.Residues.Energy
open Neighbours Paths
open scoped Classical
noncomputable section

def jointMass (A B H : Family) :=
  total fun d => hit (H d) * (copies A d * copies B d)

def full : Family := fun _ => True

theorem by_difference (X H : Family) :
    directed X H = total fun d => hit (H d) * copies X d := by
  let f := fun x d : R => hit (X x ∧ H d ∧ X (x+d))
  have eq (x : R) : (total fun y => hit (edge X H x y)) = total (f x) := by
    rw [← total_shift _ x]
    apply congrArg total
    funext d
    simp only [edge,plus_assoc,plus_neg,Fin.add_zero,f]
    rw [plus_comm d x,show X (x+d) ∧ H d ↔ H d ∧ X (x+d) from And.comm]
  unfold directed
  simp only [eq]
  rw [total_swap]
  apply congrArg total
  funext d
  by_cases m : H d
  · simp only [f,m,true_and,yes,Nat.one_mul]
    rfl
  · simp only [f,m,false_and,and_false,no not_false,Nat.zero_mul,total_const,Nat.mul_zero]

theorem fixed (A B : Family) (d : R) :
    (total fun u => copies (both A (shift B u)) d) = copies A d * copies B d := by
  unfold copies
  rw [← incidences]
  apply congrArg total
  funext u
  apply congrArg size
  funext x
  simp only [both,shift,plus_assoc,plus_comm d u]
  exact propext ⟨fun e => ⟨⟨e.1.1,e.2.1⟩,e.1.2,e.2.2⟩,
    fun e => ⟨⟨e.1.1,e.2.1⟩,e.1.2,e.2.2⟩⟩

theorem sum (A B H : Family) :
    (total fun u => directed (both A (shift B u)) H) = jointMass A B H := by
  simp only [by_difference]
  rw [total_swap (fun u d => hit (H d) * copies (both A (shift B u)) d)]
  unfold jointMass
  apply congrArg total
  funext d
  rw [← fixed, Nat.mul_comm,← total_mul]
  apply congrArg total
  funext u
  exact Nat.mul_comm _ _

theorem square (X : Family) : directed X full = size X * size X := by
  have eq (x : R) : (total fun y => hit (edge X full x y)) = hit (X x)*size X := by
    by_cases m : X x
    · simp only [edge,full,m,true_and,and_true,yes,Nat.one_mul]
      rfl
    · simp only [edge,full,m,false_and,no not_false,Nat.zero_mul,total_const,Nat.mul_zero]
  unfold directed
  simp only [eq]
  exact total_mul _ _

theorem second (A B : Family) :
    (total fun u => size (both A (shift B u)) * size (both A (shift B u))) =
    jointMass A B full := by
  rw [← sum]
  simp only [square]

theorem cost {w : Word} (pr : Proper 546 w) {a b : Colour} (ab : a ≠ b)
    {A B : Family} (u : avoids w a A) (v : avoids w b B) :
    jointMass A B full * 3 ≤ jointMass A B (missing w) * 4 + size A * size B * 19 := by
  let X := fun s => both A (shift B s)
  have localCost (s : R) :
      size (X s) * size (X s) * 3 ≤ directed (X s) (missing w) * 4 + size (X s) * 19 := by
    have p : avoids w a (X s) := u.sub fun _ h => h.1
    have q : avoids w b (X s) := (v.shifted s).sub fun _ h => h.2
    have h := Paths.lower pr ab p q
    rw [Nat.mul_sub,Nat.mul_comm 3,Nat.mul_comm (size (X s)) 19,← Nat.mul_assoc] at h
    rw [Nat.mul_comm (size (X s)) 19]
    omega
  have h := total_mono localCost
  rw [total_mul,total_add,total_mul,total_mul] at h
  unfold X at h
  rw [second,sum,incidences] at h
  exact h

def covered (w : Word) : Family := fun d => ∃ c, good w c d

theorem zero (X : Family) : copies X 0 = size X := by
  unfold copies
  apply congrArg size
  funext x
  simp [both,shift,Fin.add_zero]

theorem partition (A B : Family) (w : Word) :
    jointMass A B full = jointMass A B (missing w) + jointMass A B (covered w) +
      size A * size B := by
  have e (d : R) :
      hit (full d) * (copies A d * copies B d) =
      hit (missing w d) * (copies A d * copies B d) +
      hit (covered w d) * (copies A d * copies B d) +
      hit (d = 0) * (size A * size B) := by
    by_cases z : d = 0
    · subst d
      have nozero : ¬covered w 0 := by rintro ⟨i,h⟩; exact h.1 rfl
      rw [yes (show full 0 from trivial),zero,zero,no (show ¬missing w 0 from fun h => h.1 rfl),
        no nozero,yes rfl]
      simp
    · by_cases h : covered w d
      · rw [yes (show full d from trivial),no (show ¬missing w d from fun t => t.2 h),
          yes h,no z]
        simp
      · rw [yes (show full d from trivial),yes (show missing w d from ⟨z,h⟩),no h,no z]
        simp
  unfold jointMass
  rw [show (fun d => hit (full d) * (copies A d * copies B d)) = _ from funext e,
    total_add,total_add,total_mul,one_point,Nat.one_mul]

theorem tradeoff {w : Word} (pr : Proper 546 w) {a b : Colour} (ab : a ≠ b)
    {A B : Family} (u : avoids w a A) (v : avoids w b B) :
    jointMass A B (covered w) * 3 ≤ jointMass A B (missing w) + size A * size B * 16 := by
  have bound := cost pr ab u v
  rw [partition A B w] at bound
  omega

theorem all_shifts {w : Word} (pr : Proper 546 w) {a b : Colour} (ab : a ≠ b) :
    (total fun t =>
        size (Packing.cross w a b t) * (3 * size (Packing.cross w a b t) - 19)) ≤
      jointMass (good w a) (good w b) (missing w) * 4 := by
  have each (t : R) :
      size (Packing.cross w a b t) * (3*size (Packing.cross w a b t) - 19) ≤
        directed (Packing.cross w a b t) (missing w)*4 :=
    Paths.lower pr ab ((good_avoids pr a).sub fun _ h => h.1)
      (((good_avoids pr b).shifted t).sub fun _ h => h.2)
  have h := total_mono each
  unfold Packing.cross at h
  rw [total_mul,sum] at h
  exact h

theorem from_word {w : Word} (pr : Proper 546 w) {a b : Colour} (ab : a ≠ b) :
    let A := good w a
    let B := good w b
    (total fun s => directed (Packing.cross w a b s) (missing w)) = jointMass A B (missing w) ∧
    jointMass A B full * 3 ≤ jointMass A B (missing w) * 4 + size A * size B * 19 :=
  ⟨sum _ _ _,cost pr ab (good_avoids pr a) (good_avoids pr b)⟩

end
end ClassicalSchur.Residues.Energy
