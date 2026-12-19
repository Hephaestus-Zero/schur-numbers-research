/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitImageCheck545

/-!
# Finite checks for the unit counts

An entry can supply a word with both prefixes proper, a word with a proper
image and an obstruction to having both proper, or a proof that no proper
image exists. Soundness is proved in `UnitFeasibility545`.
-/

namespace ClassicalSchur.Locked545.ImageCheck

/-- Six blocks of 546 bits. In block `c` mark each site of colour `c`. -/
def colourBlocks (w : Nat → Fin 6) : Nat → Nat
  | 0 => 0
  | i + 1 => colourBlocks w i ||| (1 <<< (546 * (w (i + 1)).val + (i + 1)))

def colourSites (m : Nat) (c : Fin 6) : Nat :=
  (m >>> (546 * c.val)) &&& ((1 <<< 546) - 1)

/-- For each summand `x`, compare its colour class against its translate by `x`. -/
def checkProper (w : Nat → Fin 6) : Bool :=
  let m := colourBlocks w 545
  (List.range 545).all fun i =>
    let s := colourSites m (w (i + 1))
    (s &&& (s <<< (i + 1))) == 0

/-- Take the three bits starting at 3i. Decoding into Fin 6 gives a total
word. Every colour at every fixed site is checked below. -/
def readWord (p i : Nat) : Fin 6 :=
  ⟨((p >>> (3 * i)) &&& 7) % 6, Nat.mod_lt _ (by decide)⟩

def checkFixed (w : Nat → Fin 6) : Nat → List Nat → Bool
  | _, [] => true
  | i, c :: cs => (c == 6 || (w i).val == c) && checkFixed w (i+1) cs

def checkWord (K : List Nat) (u p : Nat) (both : Bool) : Bool :=
  let w := readWord p
  checkFixed w 1 K && checkProper (fun i => w (u * i % 546)) && (!both || checkProper w)

/-- A tree with only clashes at its leaves rules out a proper image. -/
def hasTarget : Tree → Bool
  | .clash _ _ _ => false
  | .target _ _ => true
  | .branch _ t0 t1 t2 t3 t4 t5 =>
    hasTarget t0 || hasTarget t1 || hasTarget t2 || hasTarget t3 || hasTarget t4 || hasTarget t5

/-- Both the source and image must avoid the indicated monochromatic sums. -/
inductive Dual where
  | sourceClash (a b d : Nat)
  | imageClash (a b d : Nat)
  | branch (i : Nat) (t0 t1 t2 t3 t4 t5 : Dual)

/-- Branch indices refer to the source. Unit 1 reads the original prefix. -/
def checkDual (u m : Nat) : Dual → Bool
  | .sourceClash a b d => check 1 m (.clash a b d)
  | .imageClash a b d => check u m (.clash a b d)
  | .branch i t0 t1 t2 t3 t4 t5 =>
    (1 ≤ i && i ≤ 545) &&
      checkDual u (addPin m i 0) t0 && checkDual u (addPin m i 1) t1 &&
      checkDual u (addPin m i 2) t2 && checkDual u (addPin m i 3) t3 &&
      checkDual u (addPin m i 4) t4 && checkDual u (addPin m i 5) t5

/-- `.absent` disallows every source. `.image` witnesses the image and
rules out a proper source with a proper image. `.pair` witnesses both. -/
inductive Verdict where
  | absent
  | image (p : Nat) (refutation : Dual)
  | pair (p : Nat)

def permitted (both : Bool) : Verdict → Bool
  | .absent => false
  | .image _ _ => !both
  | .pair _ => true

/-- Reuse the membership tree for an impossible image. When only the
image can be proper, require a separate proof ruling out both together. -/
def checkVerdict (K : List Nat) (u : Nat) (t : Tree) : Verdict → Bool
  | .absent => !hasTarget t
  | .image p refutation => checkWord K u p false && checkDual u (pinMask K) refutation
  | .pair p => checkWord K u p true

def checkVerdicts (K : List Nat) : List Nat → List Tree → List Verdict → Bool
  | [], [], [] => true
  | u :: us, t :: ts, e :: es =>
      checkVerdict K u t e && checkVerdicts K us ts es
  | _, _, _ => false
termination_by structural us _ts _es => us

def Counted (K : List Nat) : Prop :=
  ∃ ts es, checkRow K ts = true ∧ checkVerdicts K units ts es = true ∧
    (es.filter (permitted false)).length = (if K = cores[3]! then 32 else 12) ∧
    (es.filter (permitted true)).length = (if K = cores[3]! then 20 else 12)

end ClassicalSchur.Locked545.ImageCheck
