/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.SevenLastExclusion
import ClassicalSchur.Initial13Exclusion
import ClassicalSchur.Signature905Exclusion
import ClassicalSchur.OtherSignaturesExclusion

/-!
# Complete four-split closure under `NoFive` alone

Combines the Ramsey-free exclusions of `initial13`, `signature905`, and
`otherSignatures` with `sevenPair` (`SevenIsolatedColumns`) and `sevenLast`
(`SevenLastExclusion`) to close every four-split row of `ObstructionClosure546`
using only `MixedPairCore.NoFive` (`S(5) ≤ 160`).

This yields:
- `BlueprintS6.five_le_mixedLabels_of_noFive`: every proper six-colouring of
  `[1, 546]` has at least five split pairs, assuming only `NoFive`.
- `schurNumber_six_of_two_rows`: `S(6) = 545` follows from `S(5) ≤ 160` and the
  exclusions of the `exactlyFive` and `sixTo272` rows alone, with no external
  Ramsey bound.
-/

namespace ClassicalSchur

namespace BlueprintS6

open ObstructionClosure546

/-- The thirteen `initial13` supports are excluded under `NoFive` alone. -/
theorem no_initial13_of_noFive (hf : MixedPairCore.NoFive)
    {c : ℕ → Fin 6} (hc : Proper c) : ¬ InRow c (.listed .initial13) :=
  fun hr => Initial13Exclusion.no_initial13_of_noFive hf hc
    (Reflection546.listed_row_low_endpoint18 hc hf hr) hr

/-- The `signature905` support `[65, 182, 234, 247]` is excluded under `NoFive` alone. -/
theorem no_signature905_of_noFive (hf : MixedPairCore.NoFive)
    {c : ℕ → Fin 6} (hc : Proper c) : ¬ InRow c (.listed .signature905) :=
  fun hr => Signature905Exclusion.no_signature905_of_noFive hf hc
    (Reflection546.listed_row_low_endpoint18 hc hf hr) hr

/-- The `otherSignatures` support `[26, 182, 195, 208]` is excluded under `NoFive` alone. -/
theorem no_otherSignatures_of_noFive (hf : MixedPairCore.NoFive)
    {c : ℕ → Fin 6} (hc : Proper c) : ¬ InRow c (.listed .otherSignatures) :=
  fun hr => OtherSignaturesExclusion.no_otherSignatures_of_noFive hf hc
    (Reflection546.listed_row_low_endpoint18 hc hf hr) hr

/-- Every proper six-colouring of `[1, 546]` has at least five split pairs,
assuming only the five-colour Schur bound `S(5) ≤ 160` (with no Ramsey bound). -/
theorem five_le_mixedLabels_of_noFive {c : ℕ → Fin 6} (hc : Proper c)
    (hf : MixedPairCore.NoFive) : 5 ≤ (mixedLabels c).length := by
  refine five_le_mixedLabels_of_listed hc hf fun _ g => ?_
  cases g with
  | initial13 => exact no_initial13_of_noFive hf hc
  | sevenPair => exact no_sevenPair_of_noFive hf hc
  | sevenLast => exact no_sevenLast_of_noFive hf hc
  | signature905 => exact no_signature905_of_noFive hf hc
  | otherSignatures => exact no_otherSignatures_of_noFive hf hc

/-- The two remaining split-count rows after all four-split rows are closed. -/
structure TwoRows : Prop where
  exactlyFive : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive
  sixTo272 : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272

/-- Fill the six-row interface from `NoFive` and the two remaining rows alone. -/
theorem rows_of_two (hf : MixedPairCore.NoFive) (hrows : TwoRows) : RemainingRows where
  initial13 := fun hc _ => no_initial13_of_noFive hf hc
  sevenLast := fun hc _ => no_sevenLast_of_noFive hf hc
  signature905 := fun hc _ => no_signature905_of_noFive hf hc
  otherSignatures := fun hc _ => no_otherSignatures_of_noFive hf hc
  exactlyFive := hrows.exactlyFive
  sixTo272 := hrows.sixTo272

/-- Excluding `exactlyFive` and `sixTo272` under `NoFive` rules out every
proper six-colouring of `[1, 546]`, with no external Ramsey bound. -/
theorem no_proper546_of_two_rows (hf : MixedPairCore.NoFive) (hrows : TwoRows) :
    ∀ c : ℕ → Fin 6, ¬ Proper c :=
  no_proper546_of_rows_noFive hf (rows_of_two hf hrows)

end BlueprintS6

/-- Two row exclusions (`exactlyFive` and `sixTo272`) and the five-colour bound
`S(5) ≤ 160` suffice for `S(6) = 545`, with no external Ramsey hypothesis. -/
theorem schurNumber_six_of_two_rows (hfive : schurNumber 5 ≤ 160)
    (hrows : BlueprintS6.TwoRows) : schurNumber 6 = 545 :=
  schurNumber_six_of_rows_noFive hfive
    (BlueprintS6.rows_of_two (noFive_iff_schurNumber_le.mpr hfive) hrows)

end ClassicalSchur
