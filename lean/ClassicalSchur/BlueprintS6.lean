/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FourSplitClosure

/-!
# Blueprint for the sixth Schur number

The lower bound comes from `Stronger545.many_partitions`. For the upper bound,
the coverage theorem in `ObstructionClosure546` reduces the exclusion of
proper colourings of [1, 546] to nine rows. All seven rows through four splits
are now excluded in Lean under `NoFive` alone (`FourSplitClosure`). The two
bounds and two remaining split-count row exclusions marked `sorry` below are
open formalization obligations.

`schurNumber_six_of_two_rows` eliminates the Ramsey premise entirely, reducing
`S(6) = 545` to `S(5) ≤ 160` together with `exactlyFive` and `sixTo272`.
The blueprint retains `ramseyFour60` only for compatibility with the open
signatures of `no_exactlyFive` and `no_sixTo272`.
-/

namespace ClassicalSchur

namespace BlueprintS6

open ObstructionClosure546

/-- The upper bound S(5) ≤ 160 in the form used by the reflection argument. -/
theorem noFive : MixedPairCore.NoFive := by
  sorry

/-- Open Ramsey input retained for compatibility with the remaining open row signatures. -/
theorem ramseyFour60 : RamseyFour60 := by
  sorry

/-- Compatibility with the original row interface. The proof uses only
the five-colour bound and properness. -/
theorem no_initial13 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .initial13) := by
  intro hf _ _ c hc _
  exact no_initial13_of_noFive hf hc

/-- Compatibility with the original row interface. The proof uses only
the five-colour bound and properness. -/
theorem no_sevenLast : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .sevenLast) := by
  intro hf _ _ c hc _
  exact no_sevenLast_of_noFive hf hc

/-- Compatibility with the original row interface. The proof uses only
the five-colour bound and properness. -/
theorem no_signature905 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .signature905) := by
  intro hf _ _ c hc _
  exact no_signature905_of_noFive hf hc

/-- Compatibility with the original row interface. The proof uses only
the five-colour bound and properness. -/
theorem no_otherSignatures : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .otherSignatures) := by
  intro hf _ _ c hc _
  exact no_otherSignatures_of_noFive hf hc

/-- Exclude colourings with exactly five mixed labels. -/
theorem no_exactlyFive : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive := by
  sorry

/-- Exclude colourings with six through 272 mixed labels. -/
theorem no_sixTo272 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272 := by
  sorry

/-- Combine the two open rows with the five proved listed four-split exclusions. -/
theorem remainingRows (hfive : MixedPairCore.NoFive) (hfour60 : RamseyFour60) :
    RemainingRows :=
  rows_of_two hfive {
    exactlyFive := no_exactlyFive hfive (ramseyFive307 (ramseyFour62 hfour60))
    sixTo272 := no_sixTo272 hfive (ramseyFive307 (ramseyFour62 hfour60))
  }

/-- Apply the verified row reduction to the unfinished blueprint. -/
theorem no_proper546 (hfive : MixedPairCore.NoFive) (hfour60 : RamseyFour60) :
    ∀ c : ℕ → Fin 6, ¬ Proper c :=
  no_proper546_of_obligations hfive hfour60 (remainingRows hfive hfour60)

end BlueprintS6

/-- The sixth Schur number is 545, conditional on the open blueprint obligations. -/
theorem schurNumber_six : schurNumber 6 = 545 :=
  schurNumber_six_of_obligations BlueprintS6.noFive BlueprintS6.ramseyFour60
    (BlueprintS6.remainingRows BlueprintS6.noFive BlueprintS6.ramseyFour60)

end ClassicalSchur
