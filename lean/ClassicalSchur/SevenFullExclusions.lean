import ClassicalSchur.SevenExclusions
import ClassicalSchur.SevenMarksAnyOrientation

/-! Orientation-free exclusions of two listed supports, conditional on the
five-colour Schur and four-colour Ramsey inputs. -/
namespace ClassicalSchur.SevenFullExclusions
open MixedPairCore Reflection546 SevenColumnBridge

private theorem support_of_listed {c : Nat → Fin 6} {a b d : Nat}
    (hform : MixedPair546.mixedLabels c ⊆ [182,a,b,d]) :
    ∀ x ∈ labels, Mixed 546 c x → x ∈ [182,a,b,d] := by
  intro x hx hm
  have hx' := mem_labels.mp hx
  have hn : x ≠ 273 := by
    intro he
    apply hm
    rw [he]
  have hlist : x ∈ MixedPair546.mixedLabels c := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'.mpr ⟨x-1,by omega,by omega⟩,decide_eq_true hm⟩
  exact hform hlist

theorem support0_excluded {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) (hR : TriangleRamsey 4 62)
    (hform : MixedPair546.mixedLabels c ⊆ [182,14,196,231]) : False := by
  have hD : ∀ x ∈ labels, Mixed 546 c x → x ∈ sevenSupport0 := by
    simpa [sevenSupport0] using support_of_listed hform
  obtain ⟨h14,h196,h231⟩ := listed_low_endpoints18 hc hfive (a := 14) (b := 196)
    (d := 231) (by decide) hform
  obtain ⟨hCe,_,heL,hCL,_⟩ := seven_support0_colour_constraints hc hfive hD h14 h196 h231
  apply no_listed_support_of_colour_caps hc (c 315) heL hCe hCL
    (SevenDesignatedSupports.support0_cap hc hfive hR hD h14 h196 h231)
  · intro d _ hdL _
    exact SevenMarksAnyOrientation.support0_cap hc hfive hD h14 h196 h231 hR hdL
  · exact hform

theorem support1_excluded {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) (hR : TriangleRamsey 4 62)
    (hform : MixedPair546.mixedLabels c ⊆ [182,56,105,238]) : False := by
  have hD : ∀ x ∈ labels, Mixed 546 c x → x ∈ sevenSupport1 := by
    simpa [sevenSupport1] using support_of_listed hform
  obtain ⟨h56,h105,h238⟩ := listed_low_endpoints18 hc hfive (a := 56) (b := 105)
    (d := 238) (by decide) hform
  obtain ⟨hCe,_,heL,hCL,_⟩ := seven_support1_colour_constraints hc hfive hD h56 h105 h238
  apply no_listed_support_of_colour_caps hc (c 441) heL hCe hCL
    (SevenDesignatedSupports.support1_cap hc hfive hR hD h56 h105 h238)
  · intro d _ hdL _
    exact SevenMarksAnyOrientation.support1_cap hc hfive hD h56 h105 h238 hR hdL
  · exact hform

end ClassicalSchur.SevenFullExclusions
