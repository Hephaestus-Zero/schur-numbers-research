/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546JointCore
import ClassicalSchur.Reflection546SecondData

/-! Checked joint colour constraints for the four-pair census. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

inductive JointEntry where
  | unused
  | multiplier (u : Nat) (targets : List (List Nat))
deriving DecidableEq

inductive JointWitness where
  | direct (u : Nat)
  | combined (a b c d : JointEntry)
deriving DecidableEq

def entryTargets : JointEntry → List (List Nat)
  | .unused => [[]]
  | .multiplier _ targets => targets

def validEntry (D S : List Nat) : JointEntry → Bool
  | .unused => true
  | .multiplier u targets => positiveMultiplier u && targetsCover D S u targets

def allColourImpossible (a b c d : List (List Nat)) : Bool :=
  a.all fun A => b.all fun B => c.all fun C => d.all fun D =>
    colourImpossible A B C D

def validJoint (D S : List Nat) (a b c d : JointEntry) : Bool :=
  validEntry D S a && validEntry D S b && validEntry D S c && validEntry D S d &&
    allColourImpossible (entryTargets a) (entryTargets b) (entryTargets c) (entryTargets d)

def validWitness (D S : List Nat) : JointWitness → Bool
  | .direct u => positiveMultiplier u && orientAny S D u
  | .combined a b c d => validJoint D S a b c d

def checkJointChoices (D : List Nat) : List (List Nat) → List JointWitness → Bool
  | [], [] => true
  | S::ss, w::ws => validWitness D S w && checkJointChoices D ss ws
  | _, _ => false

private theorem positive_of_check {u : Nat} (h : positiveMultiplier u = true) :
    ∀ i, 0<i → i≤161 → 0<u*i%546 := by
  intro i hi hi'
  have hm : i ∈ List.range' 1 161 := List.mem_range'.mpr ⟨i-1,by omega,by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp h i hm)

private theorem entry_target {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {entry : JointEntry} (h : validEntry D S entry = true) :
    ∃ T ∈ entryTargets entry, Mono c T ∧ ∀ t ∈ T, 0<t ∧ t<546 := by
  cases entry with
  | unused =>
    refine ⟨[],by simp [entryTargets],⟨c 1,by simp⟩,by simp⟩
  | multiplier u targets =>
    have hh : positiveMultiplier u = true ∧ targetsCover D S u targets = true := by
      simpa [validEntry] using h
    exact exists_mono_target hc hfive hD hE hcover (positive_of_check hh.1) hh.2

/-- A checked witness excludes a selected orientation. -/
theorem forbidden_by_witness {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {w : JointWitness} (h : validWitness D S w = true) : False := by
  cases w with
  | direct u =>
    have hh : positiveMultiplier u = true ∧ orientAny S D u = true := by
      simpa [validWitness] using h
    exact forbid_orientation_any hc hfive hD hE hcover (positive_of_check hh.1) hh.2
  | combined a b d e =>
    have hh : validEntry D S a = true ∧ validEntry D S b = true ∧
        validEntry D S d = true ∧ validEntry D S e = true ∧
        allColourImpossible (entryTargets a) (entryTargets b) (entryTargets d) (entryTargets e) = true := by
      simpa [validWitness,validJoint, and_assoc] using h
    obtain ⟨A,hA,hmA,hbA⟩ := entry_target hc hfive hD hE hcover hh.1
    obtain ⟨B,hB,hmB,hbB⟩ := entry_target hc hfive hD hE hcover hh.2.1
    obtain ⟨C,hC,hmC,hbC⟩ := entry_target hc hfive hD hE hcover hh.2.2.1
    obtain ⟨D',hD',hmD,hbD⟩ := entry_target hc hfive hD hE hcover hh.2.2.2.1
    have hi := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp hh.2.2.2.2 A hA) B hB) C hC) D' hD'
    have hn := colourImpossible_false hc hmA hmB hmC hmD hbA hbB hbC hbD
    rw [hi] at hn
    contradiction

/-- Every orientation in a checked list is excluded. -/
theorem forbidden_by_choice_list {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {os : List (List Nat)} {ws : List JointWitness} (hS : S ∈ os)
    (h : checkJointChoices D os ws = true) : False := by
  induction os generalizing ws with
  | nil => simp at hS
  | cons a rest ih =>
    cases ws with
    | nil => simp [checkJointChoices] at h
    | cons w more =>
      have hh : validWitness D a w = true ∧ checkJointChoices D rest more = true := by
        simpa [checkJointChoices] using h
      rcases List.mem_cons.mp hS with rfl | e
      · exact forbidden_by_witness hc hfive hD hE hcover hh.1
      · exact ih e hh.2

end ClassicalSchur.Reflection546
