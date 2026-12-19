/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenLastExclusion

/-!
# Blueprint for the sixth Schur number

The lower bound comes from `Stronger545.many_partitions`. For the upper bound,
the coverage theorem in `ObstructionClosure546` reduces the exclusion of
proper colourings of [1, 546] to nine rows. The two bounds and five row
exclusions marked `sorry` below are open formalization obligations.

The candidate argument for `initial13` uses R₄(3) ≤ 62. The open rows
`signature905` and `otherSignatures` still accept R₄(3) ≤ 60. The blueprint
derives 62 and R₅(3) ≤ 307 from this single Ramsey premise. The three
multiples-of-seven supports are excluded under the five-colour bound alone.
-/

namespace ClassicalSchur

namespace BlueprintS6

open ObstructionClosure546

/-- The upper bound S(5) ≤ 160 in the form used by the reflection argument. -/
theorem noFive : MixedPairCore.NoFive := by
  sorry

/-- Open Ramsey input to the upper bound. -/
theorem ramseyFour60 : RamseyFour60 := by
  sorry

/-- Exclude the thirteen supports in the `initial13` group. -/
theorem no_initial13 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .initial13) := by
  sorry

/-- Compatibility with the original row interface. The proof uses only
the five-colour bound and properness. -/
theorem no_sevenLast : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    RamseyFour60 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .sevenLast) := by
  intro hf _ _ c hc _
  exact no_sevenLast_of_noFive hf hc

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

/-- Combine the five open rows with the proved sevenLast exclusion. -/
theorem remainingRows (hfive : MixedPairCore.NoFive) (hfour60 : RamseyFour60) :
    RemainingRows := by
  have hfour62 := ramseyFour62 hfour60
  have hramsey := ramseyFive307 hfour62
  exact {
    initial13 := no_initial13 hfive hramsey hfour62
    sevenLast := fun hc _ => no_sevenLast_of_noFive hfive hc
    signature905 := no_signature905 hfive hramsey hfour60
    otherSignatures := no_otherSignatures hfive hramsey hfour60
    exactlyFive := no_exactlyFive hfive hramsey
    sixTo272 := no_sixTo272 hfive hramsey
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
