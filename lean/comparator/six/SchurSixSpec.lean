/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib.Order.Lattice.Nat

/-!
# Independent definitions for the S(6) comparison

Only Mathlib is imported. The challenge and the solution refer to these
definitions. The solution must connect them to the project's definitions.
-/

namespace SchurSixClaims

/-- Positive summands may be equal. -/
def SchurColoring {n : ℕ} (N : ℕ) (c : ℕ → Fin n) : Prop :=
  ∀ x y, 0 < x → 0 < y → x + y ≤ N → c x = c y → c (x + y) ≠ c x

noncomputable def schurNumber (k : ℕ) : ℕ :=
  sSup {N | ∃ c : ℕ → Fin k, SchurColoring N c}

namespace MixedPairCore

def Proper {k : Nat} (n : Nat) (c : Nat → Fin k) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n → ¬ (c x = c y ∧ c y = c (x+y))

def NoFive : Prop := ∀ f : Nat → Fin 5, ¬ Proper 161 f

end MixedPairCore

def TriangleRamsey (k N : ℕ) : Prop :=
  ∀ (V K : Finset ℕ) (c : ℕ → ℕ → ℕ), K.card ≤ k → N ≤ V.card →
    (∀ x ∈ V, ∀ y ∈ V, x < y → c x y ∈ K) →
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x < y ∧ y < z ∧ c x y = c y z ∧ c x y = c x z

namespace ObstructionClosure546

def mixedLabels (c : Nat → Fin 6) : List Nat :=
  (List.range' 1 272).filter fun s => decide (c s ≠ c (546-s))

abbrev Triple := Nat × Nat × Nat

/-- The three additional split labels for each listed four-split support. -/
def possible18 : List Triple := [
  (13,130,234), (14,196,231), (26,130,195), (26,156,208), (26,156,221),
  (26,195,208), (39,104,260), (39,208,260), (52,117,130), (52,117,260),
  (52,130,234), (52,195,208), (56,105,238), (56,231,238), (65,78,104),
  (65,234,247), (78,104,260), (78,247,260)]

/-- Insert 182 into the increasing list of the three extra splits. -/
def support (t : Triple) : List Nat :=
  let (a,b,d) := t
  if 182 < a then [182,a,b,d]
  else if 182 < b then [a,182,b,d]
  else if 182 < d then [a,b,182,d]
  else [a,b,d,182]

inductive Group where
  | initial13
  | sevenPair
  | sevenLast
  | signature905
  | otherSignatures
  deriving DecidableEq

def extras : Group → List Triple
  | .initial13 => [
      (13,130,234), (26,130,195), (26,156,208), (26,156,221),
      (39,104,260), (39,208,260), (52,117,130), (52,117,260),
      (52,130,234), (52,195,208), (65,78,104), (78,104,260), (78,247,260)]
  | .sevenPair => [(14,196,231), (56,105,238)]
  | .sevenLast => [(56,231,238)]
  | .signature905 => [(65,234,247)]
  | .otherSignatures => [(26,195,208)]

def supports (g : Group) : List (List Nat) := (extras g).map support

/-- The five values of `listed` give the five middle rows of the matrix. -/
inductive Row where
  | atMostThree
  | outside18
  | listed (g : Group)
  | exactlyFive
  | sixTo272
  deriving DecidableEq

def rows : List Row := [
  .atMostThree, .outside18, .listed .initial13, .listed .sevenPair,
  .listed .sevenLast, .listed .signature905, .listed .otherSignatures,
  .exactlyFive, .sixTo272]

/-- The four-split rows compare the complete ordered list of actual splits. -/
def Matches (l : List Nat) : Row → Prop
  | .atMostThree => l.length ≤ 3
  | .outside18 => l.length = 4 ∧ l ∉ possible18.map support
  | .listed g => l.length = 4 ∧ l ∈ supports g
  | .exactlyFive => l.length = 5
  | .sixTo272 => 6 ≤ l.length ∧ l.length ≤ 272

def InRow (c : Nat → Fin 6) (r : Row) : Prop := Matches (mixedLabels c) r

def Proper (c : Nat → Fin 6) : Prop :=
  ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 546 → ¬ (c x = c y ∧ c y = c (x+y))

end ObstructionClosure546

namespace BlueprintS6

open ObstructionClosure546

/-- R₄(3) ≤ 60, as claimed in [Tatarević's repository](https://github.com/milostatarevic/r3333-upper-bound).
This is an open formalization input here. This development has not checked the certificate. -/
def RamseyFour60 : Prop := TriangleRamsey 4 60

/-- All smaller endpoints of mixed pairs except 182 have the colour of 546. -/
def LowEndpoints (c : ℕ → Fin 6) : Prop :=
  ∀ x ∈ mixedLabels c, x ≠ 182 → c x = c 546

/-- The six exclusions left after the two bound inputs are supplied.
For a listed support the low endpoints are already forced. At higher split
counts we may still use the compulsory split at 182. -/
structure RemainingRows : Prop where
  initial13 : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .initial13)
  sevenLast : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .sevenLast)
  signature905 : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .signature905)
  otherSignatures : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .otherSignatures)
  exactlyFive : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive
  sixTo272 : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272

/-- The three rows shared by the reductions at 364. -/
structure ResidualRows : Prop where
  initial13 : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .initial13)
  exactlyFive : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive
  sixTo272 : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272

/-- Only representatives with 364 in the terminal class need be excluded. -/
def ExcludeAt364 (g : Group) : Prop :=
  ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → c 364 = c 546 → ¬ InRow c (.listed g)

/-- The two remaining split-count rows after all four-split rows are closed. -/
structure TwoRows : Prop where
  exactlyFive : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive
  sixTo272 : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272

end BlueprintS6

end SchurSixClaims
