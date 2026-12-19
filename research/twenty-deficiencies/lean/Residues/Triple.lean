/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Energy

/-! # A simultaneous bound on three difference counts

Every intersection of three translated classes has at most four points.
Sum its second moment over both shifts and remove the zero difference.
-/

namespace ClassicalSchur.Residues.Triple
open Neighbours Energy
open scoped Classical
noncomputable section

def mass (A B C : Family) :=
  total fun d => copies A d * copies B d * copies C d

theorem moments (A B C : Family) :
    (total fun u => jointMass (both A (shift B u)) C full) = mass A B C := by
  unfold jointMass mass
  simp only [full,yes,Nat.one_mul]
  rw [total_swap]
  apply congrArg total
  funext d
  rw [total_mul, fixed]

/-- For each shift of the first two classes, bound every collection
of known differences against the third class. -/
theorem at_shift {w : Word} (pr : Proper 546 w) {a b c : Colour}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {A B C : Family}
    (p : avoids w a A) (q : avoids w b B) (r : avoids w c C) (u : R) :
    let Y := both A (shift B u)
    jointMass Y C full ≤ size Y * size C * 4 := by
  let Y := both A (shift B u)
  have pointwise (v : R) :
      size (both Y (shift C v)) * size (both Y (shift C v)) ≤
        size (both Y (shift C v)) * 4 := by
    apply Nat.mul_le_mul_left
    exact three_left pr ab ac bc (p.sub fun _ h => h.1.1)
      ((q.shifted u).sub fun _ h => h.1.2) ((r.shifted v).sub fun _ h => h.2)
  have h := total_mono pointwise
  rw [second,total_mul,incidences] at h
  exact h

theorem bound {w : Word} (pr : Proper 546 w) {a b c : Colour}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {A B C : Family}
    (p : avoids w a A) (q : avoids w b B) (r : avoids w c C) :
    mass A B C ≤ size A * size B * size C * 4 := by
  have h := total_mono (at_shift pr ab ac bc p q r)
  rw [moments,total_mul,total_mul,incidences] at h
  exact h

theorem nonzero (A B C : Family) :
    mass A B C =
      (total fun d => hit (d ≠ 0) * (copies A d * copies B d * copies C d)) +
        size A * size B * size C := by
  have e (d : R) : copies A d * copies B d * copies C d =
      hit (d ≠ 0) * (copies A d * copies B d * copies C d) +
        hit (d = 0) * (size A * size B * size C) := by
    by_cases z : d = 0
    · subst d
      rw [zero,zero,zero,no (show ¬(0 : R) ≠ 0 from fun h => h rfl),yes rfl]
      simp
    · rw [yes z,no z]
      simp
  unfold mass
  rw [show (fun d => copies A d * copies B d * copies C d) = _ from funext e,
    total_add,total_mul,one_point,Nat.one_mul]

theorem from_word {w : Word} (pr : Proper 546 w) {a b c : Colour}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    let A := good w a
    let B := good w b
    let C := good w c
    (total fun d => hit (d ≠ 0) * (copies A d * copies B d * copies C d)) ≤
      size A * size B * size C * 3 := by
  have h := bound pr ab ac bc (good_avoids pr a) (good_avoids pr b) (good_avoids pr c)
  rw [nonzero] at h
  dsimp only
  omega

end
end ClassicalSchur.Residues.Triple
