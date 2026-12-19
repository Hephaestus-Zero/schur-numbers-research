/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurSixSpec
import ClassicalSchur.BlueprintS6
import ClassicalSchur.SevenIsolatedColumns

/-!
# S(6) Comparator solution

The equality uses the project's top-level theorem directly. The nine
closure proofs are independent of all open blueprint inputs.
-/

namespace SchurSixClaims

theorem schurNumber_six : schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six

namespace ObstructionClosure546

/-- Match each independently declared row to its row in the proof. -/
private def toProof : Row → ClassicalSchur.ObstructionClosure546.Row
  | .atMostThree => .atMostThree
  | .outside18 => .outside18
  | .listed .initial13 => .listed .initial13
  | .listed .sevenPair => .listed .sevenPair
  | .listed .sevenLast => .listed .sevenLast
  | .listed .signature905 => .listed .signature905
  | .listed .otherSignatures => .listed .otherSignatures
  | .exactlyFive => .exactlyFive
  | .sixTo272 => .sixTo272

private theorem aligned (c : Nat → Fin 6) (r : Row) :
    InRow c r ↔ ClassicalSchur.ObstructionClosure546.InRow c (toProof r) := by
  cases r with
  | listed g => cases g <;> rfl
  | _ => rfl

theorem unique_row (c : Nat → Fin 6) :
    ∃ r ∈ rows, InRow c r ∧ ∀ s, InRow c s → s = r := by
  have onto (r : ClassicalSchur.ObstructionClosure546.Row) :
      ∃ s ∈ rows, toProof s = r := by
    cases r with
    | listed g => cases g <;> decide
    | _ => decide
  have inj : ∀ s ∈ rows, ∀ t ∈ rows, toProof s = toProof t → s = t := by decide
  obtain ⟨r, _, hr, hu⟩ := ClassicalSchur.ObstructionClosure546.unique_row c
  obtain ⟨s, hs, rfl⟩ := onto r
  refine ⟨s, hs, (aligned c s).mpr hr, ?_⟩
  intro t ht
  apply inj t _ s hs (hu _ ((aligned c t).mp ht))
  cases t with
  | listed g => cases g <;> decide
  | _ => decide

end ObstructionClosure546

namespace BlueprintS6

theorem exists_schurColoring545 : ∃ c : ℕ → Fin 6, SchurColoring 545 c :=
  ClassicalSchur.BlueprintS6.exists_schurColoring545

theorem five_le_mixedLabels_of_noFive {c : ℕ → Fin 6}
    (hc : ObstructionClosure546.Proper c) (hf : MixedPairCore.NoFive) :
    5 ≤ (ObstructionClosure546.mixedLabels c).length :=
  ClassicalSchur.BlueprintS6.five_le_mixedLabels_of_noFive hc hf

end BlueprintS6

private theorem toRows (h : BlueprintS6.RemainingRows) : ClassicalSchur.BlueprintS6.RemainingRows :=
  ⟨h.initial13, h.sevenLast, h.signature905, h.otherSignatures, h.exactlyFive, h.sixTo272⟩

theorem schurNumber_six_lower : 545 ≤ schurNumber 6 :=
  ClassicalSchur.schurNumber_six_lower

theorem noFive_iff_schurNumber_le : MixedPairCore.NoFive ↔ schurNumber 5 ≤ 160 :=
  ClassicalSchur.noFive_iff_schurNumber_le

theorem schurNumber_six_of_seven_rows (hfive : schurNumber 5 ≤ 160)
    (hseven : ∀ {c : ℕ → Fin 6}, ObstructionClosure546.Proper c → BlueprintS6.LowEndpoints c →
      ¬ ObstructionClosure546.InRow c (.listed .sevenPair))
    (hrows : BlueprintS6.RemainingRows) : schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_seven_rows hfive hseven (toRows hrows)

theorem schurNumber_six_of_rows_noFive (hfive : schurNumber 5 ≤ 160)
    (hrows : BlueprintS6.RemainingRows) : schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_rows_noFive hfive (toRows hrows)

theorem schurNumber_six_of_five_rows (hfive : schurNumber 5 ≤ 160)
    (h905 : BlueprintS6.ExcludeAt364 .signature905)
    (hother : BlueprintS6.ExcludeAt364 .otherSignatures)
    (hrows : BlueprintS6.ResidualRows) : schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_five_rows hfive h905 hother
    ⟨hrows.initial13,hrows.exactlyFive,hrows.sixTo272⟩

theorem schurNumber_six_of_two_rows (hfive : schurNumber 5 ≤ 160)
    (hrows : BlueprintS6.TwoRows) : schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_two_rows hfive ⟨hrows.exactlyFive, hrows.sixTo272⟩

theorem schurNumber_six_of_bounds (hfive : schurNumber 5 ≤ 160)
    (hfour62 : TriangleRamsey 4 62) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_bounds hfive hfour62 (toRows hrows)

theorem schurNumber_six_of_rows (hfive : MixedPairCore.NoFive)
    (hfour62 : TriangleRamsey 4 62) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_rows hfive hfour62 (toRows hrows)

theorem schurNumber_six_of_obligations (hfive : MixedPairCore.NoFive)
    (hfour60 : BlueprintS6.RamseyFour60) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 :=
  ClassicalSchur.schurNumber_six_of_obligations hfive hfour60 (toRows hrows)

end SchurSixClaims
