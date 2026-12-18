/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenTriangleClassification
import ClassicalSchur.SevenDesignatedCap

namespace ClassicalSchur.SevenTriangleVertices
open MixedPairCore SevenTriangleClassification SevenDesignatedCap SevenColumnGeometry

theorem edge_symm (c : Nat → Fin 6) (x y : Fin 546) :
    cycleEdge c x y = cycleEdge c y x := by
  have hx := x.isLt
  have hy := y.isLt
  have he : min ((y.val + 546 - x.val) % 546) (546 - ((y.val + 546 - x.val) % 546)) =
      min ((x.val + 546 - y.val) % 546) (546 - ((x.val + 546 - y.val) % 546)) := by omega
  simp only [cycleEdge, rep]
  rw [he]

theorem edge_of_lt (c : Nat → Fin 6) {x y : Fin 546} (h : x.val < y.val) :
    cycleEdge c x y = colour c (y.val-x.val) := by
  have hx := x.isLt
  have hy := y.isLt
  have he : (y.val + 546 - x.val) % 546 = y.val-x.val := by omega
  simp [cycleEdge, colour, he]

theorem sorted {c : Nat → Fin 6} (hc : Proper 546 c) {C : Fin 6}
    {x y z : Fin 546} (hxy : x.val < y.val) (hyz : y.val < z.val)
    (h1 : cycleEdge c x y = cycleEdge c y z)
    (h2 : cycleEdge c x y = cycleEdge c x z)
    (hdiv : ∀ r, 0 < r → r < 546 → Mixed 546 c r → 7 ∣ r)
    (hcolour : ∀ r, 0 < r → r < 546 → Mixed 546 c r →
      ¬ Central r → colour c r = C) :
    (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
      (column x = column y ∧ column x = column z) := by
  rw [edge_of_lt c hxy, edge_of_lt c hyz] at h1
  rw [edge_of_lt c hxy, edge_of_lt c (by omega)] at h2
  have h := classify_ordered hc hxy hyz z.isLt h1 (h1.symm.trans h2) hdiv hcolour
  rcases h with ⟨hC,hmod1,hmod2⟩ | ⟨hC,hD⟩
  · left
    exact ⟨by simpa [edge_of_lt c hxy] using hC, hmod1,hmod2⟩
  · right
    unfold column
    constructor <;> apply Fin.ext <;> change _ % 182 = _ % 182 <;> omega

/-- Classification independent of the ordering of the three vertices. -/
theorem classify_vertices {c : Nat → Fin 6} (hc : Proper 546 c) {C : Fin 6}
    {x y z : Fin 546} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : cycleEdge c x y = cycleEdge c y z)
    (h2 : cycleEdge c x y = cycleEdge c x z)
    (hdiv : ∀ r, 0 < r → r < 546 → Mixed 546 c r → 7 ∣ r)
    (hcolour : ∀ r, 0 < r → r < 546 → Mixed 546 c r →
      ¬ Central r → colour c r = C) :
    (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
      (column x = column y ∧ column x = column z) := by
  have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hyzv : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have hxzv : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hs1 := edge_symm c x y
  have hs2 := edge_symm c y z
  have hs3 := edge_symm c x z
  rcases lt_or_gt_of_ne hxyv with hxy' | hxy'
  · rcases lt_or_gt_of_ne hyzv with hyz' | hyz'
    · exact sorted hc hxy' hyz' h1 h2 hdiv hcolour
    · rcases lt_or_gt_of_ne hxzv with hxz' | hxz'
      · have h := sorted hc hxz' hyz' (by grind) (by grind) hdiv hcolour
        rcases h with h | h <;> grind
      · have h := sorted hc hxz' hxy' (by grind) (by grind) hdiv hcolour
        rcases h with h | h <;> grind
  · rcases lt_or_gt_of_ne hxzv with hxz' | hxz'
    · have h := sorted hc hxy' hxz' (by grind) (by grind) hdiv hcolour
      rcases h with h | h <;> grind
    · rcases lt_or_gt_of_ne hyzv with hyz' | hyz'
      · have h := sorted hc hyz' hxz' (by grind) (by grind) hdiv hcolour
        rcases h with h | h <;> grind
      · have h := sorted hc hyz' hxy' (by grind) (by grind) hdiv hcolour
        rcases h with h | h <;> grind

theorem support0_vertices {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    {x y z : Fin 546} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : cycleEdge c x y = cycleEdge c y z)
    (h2 : cycleEdge c x y = cycleEdge c x z) :
    (cycleEdge c x y = c 315 ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
      (column x = column y ∧ column x = column z) := by
  apply classify_vertices hc hxy hyz hxz h1 h2
  · intro r hr hrn hm
    exact mixed_divisible_of_low_representatives
      (fun q hq hq' hqm => (support0_representatives hc hfive hD h14 h196 h231 hq hq' hqm).1)
      hr hrn hm
  · intro r hr hrn hm hcen
    exact mixed_colour_of_low_representatives
      (fun q hq hq' hqm hn => (support0_representatives hc hfive hD h14 h196 h231 hq hq' hqm).2 hn)
      hr hrn hm hcen

theorem support1_vertices {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    {x y z : Fin 546} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : cycleEdge c x y = cycleEdge c y z)
    (h2 : cycleEdge c x y = cycleEdge c x z) :
    (cycleEdge c x y = c 441 ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
      (column x = column y ∧ column x = column z) := by
  apply classify_vertices hc hxy hyz hxz h1 h2
  · intro r hr hrn hm
    exact mixed_divisible_of_low_representatives
      (fun q hq hq' hqm => (support1_representatives hc hfive hD h56 h105 h238 hq hq' hqm).1)
      hr hrn hm
  · intro r hr hrn hm hcen
    exact mixed_colour_of_low_representatives
      (fun q hq hq' hqm hn => (support1_representatives hc hfive hD h56 h105 h238 hq hq' hqm).2 hn)
      hr hrn hm hcen

end ClassicalSchur.SevenTriangleVertices
