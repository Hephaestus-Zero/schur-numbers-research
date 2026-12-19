import ClassicalSchur.Multiplier162
import ClassicalSchur.SixClosure

/-! Bridges from the blueprint premises to the published statements, and the
unconditional lower bound as a statement about `schurNumber`. -/

namespace ClassicalSchur.MixedPairCore

theorem noFive_of_schurNumber_le (h : schurNumber 5 ≤ 160) : NoFive := by
  intro f hf
  have hproper : SchurColoring 161 f := by
    intro a b ha hb hab he hz
    exact hf a b ha hb hab ⟨he, he.symm.trans hz.symm⟩
  have hle : 161 ≤ schurNumber 5 :=
    le_csSup (bddAbove_schurColoring 5) ⟨f, hproper⟩
  omega

theorem schurNumber_le_of_noFive (h : NoFive) : schurNumber 5 ≤ 160 := by
  apply csSup_le'
  rintro n ⟨f, hf⟩
  by_contra hn
  apply h f
  have h161 := hf.mono (show 161 ≤ n by omega)
  intro a b ha hb hab hcol
  exact h161 a b ha hb hab hcol.1 (hcol.1.trans hcol.2).symm

theorem noFive162_of_noFive (h : NoFive) : Multiplier162.NoFive162 := by
  intro f hf
  exact h f fun x y hx hy hxy => hf x y hx hy (by omega)

end ClassicalSchur.MixedPairCore

namespace ClassicalSchur

theorem le_schurNumber_six_545 : 545 ≤ schurNumber 6 :=
  le_csSup (bddAbove_schurColoring 6) BlueprintS6.exists_schurColoring545

end ClassicalSchur

#print axioms ClassicalSchur.MixedPairCore.noFive_of_schurNumber_le
#print axioms ClassicalSchur.MixedPairCore.schurNumber_le_of_noFive
#print axioms ClassicalSchur.MixedPairCore.noFive162_of_noFive
#print axioms ClassicalSchur.le_schurNumber_six_545
