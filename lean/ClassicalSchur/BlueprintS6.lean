/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules
import ClassicalSchur.ObstructionClosureProducers546
import ClassicalSchur.Reflection546Force
import ClassicalSchur.SevenFullExclusions
import ClassicalSchur.SchurBound
import ClassicalSchur.Stronger545

/-!
# Blueprint for the sixth Schur number

The lower bound comes from `Stronger545.many_partitions`. For the upper bound,
the coverage theorem in `ObstructionClosure546` reduces the exclusion of
proper colourings of [1, 546] to nine rows. The two bounds and six row
exclusions marked `sorry` below are open formalization obligations.

The candidate arguments for `initial13` and `sevenPair` use R₄(3) ≤ 62.
The other three listed groups use R₄(3) ≤ 60. The blueprint derives the
weaker bound and R₅(3) ≤ 307 from this single Ramsey premise. The endpoint
constraints and the split at 182 are proved before invoking the open rows.
-/

namespace ClassicalSchur

namespace BlueprintS6

open ObstructionClosure546

/-- The upper bound S(5) ≤ 160 in the form used by the reflection argument. -/
theorem noFive : MixedPairCore.NoFive := by
  sorry

/-- R₄(3) ≤ 60, as claimed in [Tatarević's repository](https://github.com/milostatarevic/r3333-upper-bound).
This is an open formalization input here. This development has not checked the certificate. -/
def RamseyFour60 : Prop := TriangleRamsey 4 60

/-- Open Ramsey input to the upper bound. -/
theorem ramseyFour60 : RamseyFour60 := by
  sorry

/-- The bound at 60 also applies on at least 62 vertices. -/
theorem ramseyFour62 (h : RamseyFour60) : TriangleRamsey 4 62 := by
  intro V K c hK hV hc
  exact h V K c hK (by omega) hc

/-- Apply the Ramsey recurrence at 62 and transfer to `Fin 307`.
Adapted from `Global546.lean` in schur-numbers at bd2c6056f02bf693a102a4a75bbd118e1b405701. -/
theorem ramseyFive307 (h : TriangleRamsey 4 62) : IntervalExtension.RamseyFive307 := by
  have h307 : TriangleRamsey 5 307 := triangleRamsey_succ h
  intro E
  let f (x : ℕ) : Fin 307 := ⟨x % 307, Nat.mod_lt _ (by decide)⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    h307 (Finset.range 307) (Finset.range 5) (fun a b => (E (f a) (f b)).val)
      (by simp) (by simp) (fun a _ b _ _ => Finset.mem_range.mpr (E (f a) (f b)).isLt)
  have hx' : (f x).val = x := Nat.mod_eq_of_lt (Finset.mem_range.mp hx)
  have hy' : (f y).val = y := Nat.mod_eq_of_lt (Finset.mem_range.mp hy)
  have hz' : (f z).val = z := Nat.mod_eq_of_lt (Finset.mem_range.mp hz)
  exact ⟨f x, f y, f z, by omega, by omega, Fin.ext h1, Fin.ext (h1.symm.trans h2)⟩

/-- All smaller endpoints of mixed pairs except 182 have the colour of 546. -/
def LowEndpoints (c : ℕ → Fin 6) : Prop :=
  ∀ x ∈ mixedLabels c, x ≠ 182 → c x = c 546

/-- Exclude the thirteen supports in the `initial13` group. -/
theorem no_initial13 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .initial13) := by
  sorry

/-- Exclude the two supports in the `sevenPair` group. -/
theorem no_sevenPair : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .sevenPair) := by
  intro hfive _ hfour c hc _ hrow
  simp [InRow, Matches, supports, extras, support] at hrow
  rcases hrow.2 with hform | hform
  · apply SevenFullExclusions.support0_excluded hc hfive hfour
    intro x hx
    change x ∈ mixedLabels c at hx
    rw [hform] at hx
    simp only [List.mem_cons] at hx ⊢
    tauto
  · apply SevenFullExclusions.support1_excluded hc hfive hfour
    intro x hx
    change x ∈ mixedLabels c at hx
    rw [hform] at hx
    simp only [List.mem_cons] at hx ⊢
    tauto

/-- Exclude the support in the `sevenLast` group. -/
theorem no_sevenLast : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .sevenLast) := by
  sorry

/-- Exclude the support in the `signature905` group. -/
theorem no_signature905 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .signature905) := by
  sorry

/-- Exclude the support in the `otherSignatures` group. -/
theorem no_otherSignatures : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .otherSignatures) := by
  sorry

/-- Exclude colourings with exactly five mixed labels. -/
theorem no_exactlyFive : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive := by
  sorry

/-- Exclude colourings with six through 272 mixed labels. -/
theorem no_sixTo272 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272 := by
  sorry

/-- Assemble the nine row exclusions using the coverage theorem. -/
theorem no_proper546 (hfive : MixedPairCore.NoFive) (hfour60 : RamseyFour60) :
    ∀ c : ℕ → Fin 6, ¬ Proper c := by
  have hfour62 := ramseyFour62 hfour60
  have hramsey := ramseyFive307 hfour62
  apply no_proper_of_row_exclusions
  intro r _ c hc hrow
  have h182 : 182 ∈ mixedLabels c :=
    mem_mixedLabels.mpr ⟨by decide, by decide, MixedPair546.mixed182 (c := c) hc⟩
  cases r with
  | atMostThree => exact no_atMostThree hc hfive hrow
  | outside18 => exact no_outside18 hc hfive hramsey hrow
  | listed g =>
    have hforce : LowEndpoints c :=
      Reflection546.listed_row_low_endpoint18 (c := c) hc hfive hrow
    cases g with
    | initial13 => exact no_initial13 hfive hramsey hfour62 hc hforce hrow
    | sevenPair => exact no_sevenPair hfive hramsey hfour62 hc hforce hrow
    | sevenLast => exact no_sevenLast hfive hramsey hfour60 hc hforce hrow
    | signature905 => exact no_signature905 hfive hramsey hfour60 hc hforce hrow
    | otherSignatures => exact no_otherSignatures hfive hramsey hfour60 hc hforce hrow
  | exactlyFive => exact no_exactlyFive hfive hramsey hc h182 hrow
  | sixTo272 => exact no_sixTo272 hfive hramsey hc h182 hrow

/-- The certified family of partitions supplies a proper colouring of [1, 545]. -/
theorem exists_schurColoring545 : ∃ c : ℕ → Fin 6, SchurColoring 545 c := by
  obtain ⟨P, hcard, hpart⟩ := Stronger545.many_partitions
  have hnonempty : P.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨c, hc, _, _⟩ := hpart p hp
  exact ⟨c, hc⟩

end BlueprintS6

/-- The sixth Schur number is 545, conditional on the open blueprint obligations. -/
theorem schurNumber_six : schurNumber 6 = 545 := by
  unfold schurNumber
  apply le_antisymm
  · refine csSup_le ⟨545, BlueprintS6.exists_schurColoring545⟩ ?_
    intro N hN
    obtain ⟨c, hc⟩ := hN
    by_contra hle
    have h546 := hc.mono (show 546 ≤ N by omega)
    apply BlueprintS6.no_proper546 BlueprintS6.noFive BlueprintS6.ramseyFour60 c
    intro x y hx hy hxy hmono
    exact h546 x y hx hy hxy hmono.1 (hmono.1.trans hmono.2).symm
  · exact le_csSup (bddAbove_schurColoring 6) BlueprintS6.exists_schurColoring545

end ClassicalSchur
