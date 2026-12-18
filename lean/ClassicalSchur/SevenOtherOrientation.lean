import ClassicalSchur.SevenColumnBridge

/-! Counting with a designated matched-colour family and four other
nonterminal families. Triangle-free and Ramsey bounds remain hypotheses. -/

namespace ClassicalSchur.SevenOtherOrientation

open ClassicalSchur.SevenColumnBridge
open ClassicalSchur.SevenColumnGeometry
open scoped BigOperators

/-- If one nonterminal matched-colour class has at most 61 sites and each
other nonterminal class has at most 99, there are at most 457 matched sites. -/
theorem matched_bound {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    (C : Fin 6) (hCL : C ≠ c 546)
    (hC : colourCount c C ≤ 61)
    (hother : ∀ d, d ≠ c 546 → d ≠ C → colourCount c d ≤ 99) :
    (actualMatched c).card ≤ 457 := by
  classical
  let others := (Finset.univ.erase (c 546)).erase C
  have hcount : others.card = 4 := by
    simp [others, Finset.card_erase_of_mem, hCL]
  have hbound : (∑ d ∈ others, colourCount c d) ≤ 4 * 99 := by
    calc
      _ ≤ ∑ _d ∈ others, 99 := by
        apply Finset.sum_le_sum
        intro d hd
        simp only [others, Finset.mem_erase, Finset.mem_univ, and_true] at hd
        exact hother d hd.2 hd.1
      _ = 4 * 99 := by simp [hcount]
  have hmem : C ∈ Finset.univ.erase (c 546) := by simp [hCL]
  have hsplit := Finset.sum_erase_add (Finset.univ.erase (c 546)) (colourCount c) hmem
  have hpartition := colour_partition hc
  change (∑ d ∈ others, colourCount c d) + colourCount c C = _ at hsplit
  omega

/-- A listed four-label support contradicts these five colour-family caps.
This theorem does not establish the caps. -/
theorem no_listed_support_of_colour_caps {c : Nat → Fin 6} {a b d : Nat}
    (hc : MixedPairCore.Proper 546 c) (C : Fin 6) (hCL : C ≠ c 546)
    (hC : colourCount c C ≤ 61)
    (hother : ∀ d, d ≠ c 546 → d ≠ C → colourCount c d ≤ 99)
    (hform : MixedPair546.mixedLabels c ⊆ [182,a,b,d]) : False := by
  have hupper := matched_bound hc C hCL hC hother
  have hsplit := split_sites_at_most_eight_of_listed hform
  have hlower := matched_card_of_at_most_eight_split_sites c hsplit
  omega

end ClassicalSchur.SevenOtherOrientation
