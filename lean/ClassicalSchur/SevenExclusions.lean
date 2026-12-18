import ClassicalSchur.SevenActualCaps
import ClassicalSchur.SevenDesignatedSupports
import ClassicalSchur.Reflection546Force

/-! Conditional exclusions of two listed supports in the central orientation. -/
namespace ClassicalSchur.SevenExclusions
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

theorem support0_central_excluded {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) (hR : TriangleRamsey 4 62)
    (hform : MixedPair546.mixedLabels c ⊆ [182,14,196,231])
    (h364 : c 364 = c 546) : False := by
  have hD : ∀ x ∈ labels, Mixed 546 c x → x ∈ sevenSupport0 := by
    simpa [sevenSupport0] using support_of_listed hform
  obtain ⟨h14,h196,h231⟩ := listed_low_endpoints18 hc hfive (a := 14) (b := 196)
    (d := 231) (by decide) hform
  obtain ⟨hCe,heL,hCL⟩ := seven_support0_distinct hc hfive hD h14 h196 h231 h364
  apply no_listed_support_of_colour_caps hc (c 315) heL hCe hCL
    (SevenDesignatedSupports.support0_cap hc hfive hR hD h14 h196 h231)
  · intro d _ hdL _
    exact SevenActualCaps.support0_cap hc hfive hD h14 h196 h231 h364 hR hdL
  · exact hform

theorem support1_central_excluded {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) (hR : TriangleRamsey 4 62)
    (hform : MixedPair546.mixedLabels c ⊆ [182,56,105,238])
    (h364 : c 364 = c 546) : False := by
  have hD : ∀ x ∈ labels, Mixed 546 c x → x ∈ sevenSupport1 := by
    simpa [sevenSupport1] using support_of_listed hform
  obtain ⟨h56,h105,h238⟩ := listed_low_endpoints18 hc hfive (a := 56) (b := 105)
    (d := 238) (by decide) hform
  obtain ⟨hCe,heL,hCL⟩ := seven_support1_distinct hc hfive hD h56 h105 h238 h364
  apply no_listed_support_of_colour_caps hc (c 441) heL hCe hCL
    (SevenDesignatedSupports.support1_cap hc hfive hR hD h56 h105 h238)
  · intro d _ hdL _
    exact SevenActualCaps.support1_cap hc hfive hD h56 h105 h238 h364 hR hdL
  · exact hform

end ClassicalSchur.SevenExclusions
