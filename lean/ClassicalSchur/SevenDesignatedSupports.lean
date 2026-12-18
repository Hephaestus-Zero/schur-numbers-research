import ClassicalSchur.SevenTriangleVertices

/-! The designated-colour Ramsey cap for the two modulo-seven supports. -/
namespace ClassicalSchur.SevenDesignatedSupports
open MixedPairCore SevenDesignatedCap SevenColumnBridge

theorem support0_cap {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hR : TriangleRamsey 4 62)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546) :
    colourCount c (c 315) - fullCount c (c 315) ≤ 61 := by
  have hCL : c 315 ≠ c 546 := by
    intro h
    exact hc 231 315 (by decide) (by decide) (by decide)
      ⟨h231.trans h.symm, by simpa using h⟩
  apply designated_cap_of_classification hc hR hCL
  intro x hx y hy z hz hxy hyz hxz h1 h2
  rcases SevenTriangleVertices.support0_vertices hc hfive hD h14 h196 h231 hxy hyz hxz h1 h2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h

theorem support1_cap {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hR : TriangleRamsey 4 62)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546) :
    colourCount c (c 441) - fullCount c (c 441) ≤ 61 := by
  have hCL : c 441 ≠ c 546 := by
    intro h
    exact hc 105 441 (by decide) (by decide) (by decide)
      ⟨h105.trans h.symm, by simpa using h⟩
  apply designated_cap_of_classification hc hR hCL
  intro x hx y hy z hz hxy hyz hxz h1 h2
  rcases SevenTriangleVertices.support1_vertices hc hfive hD h56 h105 h238 hxy hyz hxz h1 h2 with h | h
  · exact Or.inl h.1
  · exact Or.inr h

end ClassicalSchur.SevenDesignatedSupports
