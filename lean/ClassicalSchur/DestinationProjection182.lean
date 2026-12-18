import ClassicalSchur.Destination182
import ClassicalSchur.TranslatedProjection182

/-!
# Sixteen noncentral deficiencies in a proper word

Task 62 of `docs/classical-schur-s6/universal-obstruction.md` in the main
Schur numbers repository. Apply the destination count to the three majority
classes supplied by the matched-lift projection.
-/

namespace ClassicalSchur.Translated182

open Finset

variable {w : ℕ → Fin 6}

theorem sixteen_pairs (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    16 ≤ (deficientPairs (good w)).card := by
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := good_classes hw ha hb
  have hs := good_neg w
  rw [he] at hs ⊢
  exact (majority_classes hw (five_test hw) hij hik hjk).sixteen hs

open scoped Classical in
/-- If neither special site has the endpoint colour, at least sixteen labels
in 1 through 90 lack a pair of matched lifts of the same colour. -/
theorem sixteen_le_deficient (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    16 ≤ ((Icc 1 90).filter (DeficientLabel w)).card := by
  have hs : (deficientPairs (good w)).image Fin.val ⊆ (Icc 1 90).filter (DeficientLabel w) := by
    intro d hd
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hd
    obtain ⟨hp, hl, _⟩ := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, by omega⟩, deficient_of_missing hr⟩
  have := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective] at this
  exact (sixteen_pairs hw ha hb).trans this

end ClassicalSchur.Translated182
