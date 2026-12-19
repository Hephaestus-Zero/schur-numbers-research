/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedData545

/-!
# Certificates for unit images of the locked patterns

The mask stores the actual colours at **source** sites. Branches inspect an
image site i, so their six cases add pins at the source site u·i mod 546.
A leaf either gives a monochromatic sum within the image or identifies all
the pins of a destination pattern up to a permutation of the six colours.
The soundness argument is in `UnitImages545`.
-/

namespace ClassicalSchur.Locked545.ImageCheck

/-- Each marked site and colour agrees with the word. -/
def Known (m : Nat) (w : Nat → Fin 6) : Prop :=
  ∀ i d : Nat, d < 6 → m.testBit (6 * i + d) = true → (w i).val = d

def addPin (m i d : Nat) : Nat := m ||| (1 <<< (6 * i + d))

theorem Known.addPin {m : Nat} {w : Nat → Fin 6} (h : Known m w) (i : Nat) :
    Known (ImageCheck.addPin m i (w i).val) w := by
  intro j d hd hb
  rw [ImageCheck.addPin, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hm | hij
  · exact h j d hd hm
  · have he : i = j := by omega
    subst j
    omega

private def collect (m i : Nat) : List Nat → Nat
  | [] => m
  | d :: ds =>
    if i ≤ 545 then collect (if d < 6 then addPin m i d else m) (i + 1) ds
    else m

/-- Encode the fixed sites of a pattern, numbering the first site 1. -/
def pinMask (K : List Nat) : Nat := collect 0 1 K

private theorem known_collect {K : List Nat} {w : Nat → Fin 6} {m i : Nat}
    (hm : Known m w)
    (h : ∀ j d : Nat, i + j ≤ 545 → K[j]? = some d → d < 6 → (w (i + j)).val = d) :
    Known (collect m i K) w := by
  induction K generalizing i m with
  | nil => exact hm
  | cons d ds ih =>
    rw [collect]
    split
    · rename_i hi
      apply ih
      · split
        · rename_i hd
          have he : (w i).val = d := h 0 d hi rfl hd
          rw [← he]
          exact hm.addPin i
        · exact hm
      · intro j c hj hc hd
        rw [show i + 1 + j = i + (j + 1) by omega]
        exact h (j + 1) c (by omega) (by simpa using hc) hd
    · exact hm

theorem known_pinMask {K : List Nat} {w : Nat → Fin 6} (h : Completes K w) :
    Known (pinMask K) w := by
  apply known_collect
  · intro i d _ hb
    simp at hb
  · intro j d hj hc hd
    exact h (1 + j) d (by omega) hj (by simpa using hc) hd

/-- The actual colour assigned to normalized colour `c`. -/
def permDigit (ρ c : Nat) : Nat := (ρ >>> (3 * c)) &&& 7

def checkPermDigits : List Nat → Bool
  | [] => true
  | d :: ds => (d < 6) && !ds.contains d && checkPermDigits ds

/-- Scan the destination from position `i`, using an actual-colour mask on the source. -/
def checkPins (u m ρ : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, c :: cs =>
      (c == 6 || m.testBit (6 * (u * i % 546) + permDigit ρ c)) &&
        checkPins u m ρ (i + 1) cs

/-- Check the indexed pattern and its normalized-to-actual colour permutation. -/
def checkTarget (u m j ρ : Nat) : Bool :=
  match cores[j]? with
  | none => false
  | some K => checkPermDigits ((List.range 6).map (permDigit ρ)) && checkPins u m ρ 1 K

/-- In a target leaf, `j` starts at zero and `ρ` maps the target's hues to actual colours. -/
inductive Tree where
  | clash (a b d : Nat)
  | target (j ρ : Nat)
  | branch (i : Nat) (t0 t1 t2 t3 t4 t5 : Tree)

/-- The mask records source sites. A split fixes the source site used by
the image at `i`, and a clash checks a sum in the image. -/
def check (u m : Nat) : Tree → Bool
  | .clash a b d =>
    (1 ≤ a) && (1 ≤ b) && (a + b ≤ 545) && (d < 6) &&
      m.testBit (6 * (u * a % 546) + d) &&
      m.testBit (6 * (u * b % 546) + d) &&
      m.testBit (6 * (u * (a + b) % 546) + d)
  | .target j ρ => checkTarget u m j ρ
  | .branch i t0 t1 t2 t3 t4 t5 =>
    let k := u * i % 546
    (1 ≤ i && i ≤ 545) && check u (addPin m k 0) t0 && check u (addPin m k 1) t1 &&
    check u (addPin m k 2) t2 && check u (addPin m k 3) t3 &&
    check u (addPin m k 4) t4 && check u (addPin m k 5) t5

def units : List Nat := (List.range 546).filter fun u => u.gcd 546 == 1

def checkTrees (m : Nat) : List Nat → List Tree → Bool
  | [], [] => true
  | u :: us, t :: ts => check u m t && checkTrees m us ts
  | _, _ => false

/-- Check the certificates for a source core in the order of `units`. -/
def checkRow (K : List Nat) (ts : List Tree) : Bool :=
  checkTrees (pinMask K) units ts

def HasRow (K : List Nat) : Prop := ∃ ts, checkRow K ts = true

end ClassicalSchur.Locked545.ImageCheck
