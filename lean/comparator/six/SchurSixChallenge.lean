/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import SchurSixSpec

/-!
# Comparator statements for the sixth Schur number

The first target asks for S(6) = 545 with no hypotheses. The remaining targets
check row coverage, both forms of the lower bound, the five-colour premise,
and the implications from the six exclusions at Ramsey thresholds 62 and 60.
-/

namespace SchurSixClaims

/-- The final goal has no hypotheses. -/
theorem schurNumber_six : schurNumber 6 = 545 := by
  sorry

namespace ObstructionClosure546

theorem unique_row (c : Nat → Fin 6) :
    ∃ r ∈ rows, InRow c r ∧ ∀ s, InRow c s → s = r := by
  sorry

end ObstructionClosure546

namespace BlueprintS6

theorem exists_schurColoring545 : ∃ c : ℕ → Fin 6, SchurColoring 545 c := by
  sorry

end BlueprintS6

theorem schurNumber_six_lower : 545 ≤ schurNumber 6 := by
  sorry

theorem noFive_iff_schurNumber_le : MixedPairCore.NoFive ↔ schurNumber 5 ≤ 160 := by
  sorry

theorem schurNumber_six_of_bounds (hfive : schurNumber 5 ≤ 160)
    (hfour62 : TriangleRamsey 4 62) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 := by
  sorry

theorem schurNumber_six_of_rows (hfive : MixedPairCore.NoFive)
    (hfour62 : TriangleRamsey 4 62) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 := by
  sorry

theorem schurNumber_six_of_obligations (hfive : MixedPairCore.NoFive)
    (hfour60 : BlueprintS6.RamseyFour60) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 := by
  sorry

end SchurSixClaims
