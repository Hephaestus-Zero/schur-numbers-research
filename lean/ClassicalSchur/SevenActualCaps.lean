/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenMarkRamsey
import ClassicalSchur.SevenDesignatedCap
import ClassicalSchur.SevenTriangleVertices

/-! Adapters between actual reduced colour families and the mark-Ramsey
interface. Triangle classification remains an explicit input. -/
namespace ClassicalSchur.SevenActualCaps
open MixedPairCore SevenColumnMarks SevenMarkedSelected SevenMarkRamsey
open SevenDesignatedCap SevenColumnBridge

theorem cycle_edge_symm (c : Nat → Fin 6) (x y : Fin 546) :
    cycleEdge c x y = cycleEdge c y x := by
  have hx := x.isLt
  have hy := y.isLt
  have he : min ((y.val + 546 - x.val) % 546) (546 - ((y.val + 546 - x.val) % 546)) =
      min ((x.val + 546 - y.val) % 546) (546 - ((x.val + 546 - y.val) % 546)) := by omega
  simp only [cycleEdge, rep]
  rw [he]

private theorem metric_ordered {c : Nat → Fin 6} {x y : Fin 546}
    (hxy : x.val < y.val) (hres : x.val % 7 = y.val % 7) :
    cycleEdge c x y = edge c (dist (x.val / 7) (y.val / 7)) := by
  have hx := x.isLt
  have hy := y.isLt
  have hq : x.val / 7 ≤ y.val / 7 := by omega
  have hd : y.val - x.val = 7 * (y.val / 7 - x.val / 7) := by omega
  have hb : y.val / 7 - x.val / 7 < 78 := by omega
  have hfold : rep 546 (7 * (y.val / 7 - x.val / 7)) =
      7 * folded (y.val / 7 - x.val / 7) := by
    unfold rep folded
    omega
  have hidem : folded (folded (y.val / 7 - x.val / 7)) =
      folded (y.val / 7 - x.val / 7) := by
    unfold folded
    omega
  have hr : (y.val + 546 - x.val) % 546 = y.val - x.val := by omega
  simp [cycleEdge, edge, SevenMarkedSelected.dist, hq, hr, hd, hfold, hidem]

/-- On a common residue class, the actual 546-cycle edge agrees with the
selected 78-cycle edge used by the mark theorem. -/
theorem cycle_metric {c : Nat → Fin 6} {x y : Fin 546}
    (hxy : x ≠ y) (hres : x.val % 7 = y.val % 7) :
    cycleEdge c x y = edge c (dist (x.val / 7) (y.val / 7)) := by
  have hn : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  by_cases h : x.val < y.val
  · exact metric_ordered h hres
  · rw [cycle_edge_symm c x y, dist_comm]
    exact metric_ordered (by omega) hres.symm

/-- The actual reduced family meets the first support's 99-site cap
once its remaining monochromatic triangles have the stated classification. -/
theorem support0_cap_of_classification {c : Nat → Fin 6} {d : Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (h364 : c 364 = c 546) (hR : TriangleRamsey 4 62) (hdL : d ≠ c 546)
    (hclass : ∀ x ∈ reduced c d, ∀ y ∈ reduced c d, ∀ z ∈ reduced c d,
      x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      cycleEdge c x y = c 315 ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) :
    colourCount c d - fullCount c d ≤ 99 := by
  apply support0_reduced_family_le_99 hc hfive hD h14 h196 h231 h364 hR
    (reduced c d) (cycleEdge c) (by rw [reduced_card]) hdL
  · intro x _ y _ hxy
    exact cycleEdge_ne_terminal hc hxy
  · intro x hx y hy hxy
    exact cycleEdge_ne_matched_colour hc (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  · exact hclass
  · intro x _ y _ hxy hres
    exact cycle_metric hxy hres

/-- The same conditional cap for the second support. -/
theorem support1_cap_of_classification {c : Nat → Fin 6} {d : Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (h364 : c 364 = c 546) (hR : TriangleRamsey 4 62) (hdL : d ≠ c 546)
    (hclass : ∀ x ∈ reduced c d, ∀ y ∈ reduced c d, ∀ z ∈ reduced c d,
      x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      cycleEdge c x y = c 441 ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) :
    colourCount c d - fullCount c d ≤ 99 := by
  apply support1_reduced_family_le_99 hc hfive hD h56 h105 h238 h364 hR
    (reduced c d) (cycleEdge c) (by rw [reduced_card]) hdL
  · intro x _ y _ hxy
    exact cycleEdge_ne_terminal hc hxy
  · intro x hx y hy hxy
    exact cycleEdge_ne_matched_colour hc (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy
  · exact hclass
  · intro x _ y _ hxy hres
    exact cycle_metric hxy hres

/-- The first support's actual reduced d-family has at most 99 sites. -/
theorem support0_cap {c : Nat → Fin 6} {d : Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (h364 : c 364 = c 546) (hR : TriangleRamsey 4 62) (hdL : d ≠ c 546) :
    colourCount c d - fullCount c d ≤ 99 := by
  apply support0_cap_of_classification hc hfive hD h14 h196 h231 h364 hR hdL
  intro x hx y hy z hz hxy hyz hxz h1 h2
  rcases SevenTriangleVertices.support0_vertices hc hfive hD h14 h196 h231 hxy hyz hxz h1 h2 with h | h
  · exact h
  · exact (no_three_in_column c d hx hy hz hxy hyz hxz h.1 h.2).elim

/-- The second support's actual reduced d-family has at most 99 sites. -/
theorem support1_cap {c : Nat → Fin 6} {d : Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (h364 : c 364 = c 546) (hR : TriangleRamsey 4 62) (hdL : d ≠ c 546) :
    colourCount c d - fullCount c d ≤ 99 := by
  apply support1_cap_of_classification hc hfive hD h56 h105 h238 h364 hR hdL
  intro x hx y hy z hz hxy hyz hxz h1 h2
  rcases SevenTriangleVertices.support1_vertices hc hfive hD h56 h105 h238 hxy hyz hxz h1 h2 with h | h
  · exact h
  · exact (no_three_in_column c d hx hy hz hxy hyz hxz h.1 h.2).elim

end ClassicalSchur.SevenActualCaps
