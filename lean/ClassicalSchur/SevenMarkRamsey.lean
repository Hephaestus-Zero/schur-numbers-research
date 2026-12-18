/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenMarkedSelected
import ClassicalSchur.SevenColumnCounting
import ClassicalSchur.SevenColumnBridge
import ClassicalSchur.FiniteTriangleRamsey

/-! A bridge from translated mark sets to a bound on actual site families.
Selected-edge avoidance and the triangle classification are explicit inputs. -/
namespace ClassicalSchur.SevenMarkRamsey
open SevenColumnMarks SevenMarkedSelected
set_option maxRecDepth 32768

def original (x : Fin 546) (t : Fin 78) : Nat := (x.val / 7 + 78 - t.val) % 78

def translatedMarks (period : List Nat) (t : Fin 78) : Finset (Fin 546) :=
  Finset.univ.filter fun x => original x t ∈ marks period

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cover0 : ∀ i : Fin 78,
    (Finset.univ.filter fun t : Fin 78 => (i.val + 78 - t.val) % 78 ∈ marks period0).card = 48 := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cover1 : ∀ i : Fin 78,
    (Finset.univ.filter fun t : Fin 78 => (i.val + 78 - t.val) % 78 ∈ marks period1).card = 48 := by decide

theorem covers0 (x : Fin 546) :
    (Finset.univ.filter fun t : Fin 78 => x ∈ translatedMarks period0 t).card = 48 := by
  have hx : x.val / 7 < 78 := by have h := x.isLt; omega
  have he : (Finset.univ.filter fun t : Fin 78 => x ∈ translatedMarks period0 t) =
      Finset.univ.filter (fun t : Fin 78 => (x.val / 7 + 78 - t.val) % 78 ∈ marks period0) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold translatedMarks original
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  exact cover0 ⟨x.val / 7, hx⟩

theorem covers1 (x : Fin 546) :
    (Finset.univ.filter fun t : Fin 78 => x ∈ translatedMarks period1 t).card = 48 := by
  have hx : x.val / 7 < 78 := by have h := x.isLt; omega
  have he : (Finset.univ.filter fun t : Fin 78 => x ∈ translatedMarks period1 t) =
      Finset.univ.filter (fun t : Fin 78 => (x.val / 7 + 78 - t.val) % 78 ∈ marks period1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold translatedMarks original
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  exact cover1 ⟨x.val / 7, hx⟩

theorem original_lt (x : Fin 546) (t : Fin 78) : original x t < 78 := by
  unfold original
  exact Nat.mod_lt _ (by decide)

theorem translated_original (x : Fin 546) (t : Fin 78) :
    (original x t + t.val) % 78 = x.val / 7 := by
  have hx := x.isLt
  have ht := t.isLt
  unfold original
  omega

/-- A single mark translate meets the site family in at most 61 sites once
the two edge exclusions and the triangle classification are available. -/
theorem overlap_le_61
    {period : List Nat} {c : Nat → Fin 6} {C d : Fin 6}
    (hR : TriangleRamsey 4 62) (sites : Finset (Fin 546))
    (edgeSite : Fin 546 → Fin 546 → Fin 6)
    (hdL : d ≠ c 546)
    (hL : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ c 546)
    (hd : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ d)
    (hclass : ∀ x ∈ sites, ∀ y ∈ sites, ∀ z ∈ sites,
      x ≠ y → y ≠ z → x ≠ z →
      edgeSite x y = edgeSite y z → edgeSite x y = edgeSite x z →
      edgeSite x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7)
    (hmetric : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → x.val % 7 = y.val % 7 →
      edgeSite x y = edge c (dist (x.val / 7) (y.val / 7)))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period → ∀ t,
      ¬ translatedMono c C t i j k)
    (t : Fin 78) : (sites ∩ translatedMarks period t).card ≤ 61 := by
  classical
  let V := sites ∩ translatedMarks period t
  apply finite_card_le_61_of_two_avoided hR ⟨Fin.val, Fin.val_injective⟩ V edgeSite d (c 546) hdL
  · intro x hx y hy hxy
    exact hd x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy
  · intro x hx y hy hxy
    exact hL x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1 hxy
  · intro x hx y hy z hz hxy hyz hxz ⟨he1,he2⟩
    have hx' := Finset.mem_inter.mp hx
    have hy' := Finset.mem_inter.mp hy
    have hz' := Finset.mem_inter.mp hz
    obtain ⟨heC,hres1,hres2⟩ := hclass x hx'.1 y hy'.1 z hz'.1 hxy hyz hxz he1 he2
    have hxmark : original x t ∈ marks period := (Finset.mem_filter.mp hx'.2).2
    have hymark : original y t ∈ marks period := (Finset.mem_filter.mp hy'.2).2
    have hzmark : original z t ∈ marks period := (Finset.mem_filter.mp hz'.2).2
    have distinct (a b : Fin 546) (hab : a ≠ b) (hr : a.val % 7 = b.val % 7) :
        original a t ≠ original b t := by
      intro h
      have hq : a.val / 7 = b.val / 7 := by
        rw [← translated_original a t, ← translated_original b t, h]
      apply hab
      apply Fin.ext
      omega
    have hxy' := distinct x y hxy hres1
    have hyz' := distinct y z hyz hres2
    have hxz' := distinct x z hxz (hres1.trans hres2)
    apply hmarks hxy' hyz' hxz' hxmark hymark hzmark t.val
    unfold translatedMono
    rw [translated_original x t, translated_original y t, translated_original z t]
    have em1 := hmetric x hx'.1 y hy'.1 hxy hres1
    have em2 := hmetric y hy'.1 z hz'.1 hyz hres2
    have em3 := hmetric x hx'.1 z hz'.1 hxz (hres1.trans hres2)
    exact ⟨em1.symm.trans heC, em2.symm.trans (he1.symm.trans heC),
      em3.symm.trans (he2.symm.trans heC)⟩

/-- Covering the actual site family by the 78 mark translates transfers
the Ramsey intersection bound to the complete family. -/
theorem sites_le_99
    {period : List Nat} {c : Nat → Fin 6} {C d : Fin 6}
    (hR : TriangleRamsey 4 62) (sites : Finset (Fin 546))
    (edgeSite : Fin 546 → Fin 546 → Fin 6)
    (hcover : ∀ x ∈ sites, (Finset.univ.filter fun t : Fin 78 =>
      x ∈ translatedMarks period t).card = 48)
    (hdL : d ≠ c 546)
    (hL : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ c 546)
    (hd : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ d)
    (hclass : ∀ x ∈ sites, ∀ y ∈ sites, ∀ z ∈ sites,
      x ≠ y → y ≠ z → x ≠ z →
      edgeSite x y = edgeSite y z → edgeSite x y = edgeSite x z →
      edgeSite x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7)
    (hmetric : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → x.val % 7 = y.val % 7 →
      edgeSite x y = edge c (dist (x.val / 7) (y.val / 7)))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period → ∀ t,
      ¬ translatedMono c C t i j k) : sites.card ≤ 99 := by
  apply SevenColumnCounting.marks48_translate_bound_62
    (Finset.univ : Finset (Fin 78)) sites (translatedMarks period) (by decide) hcover
  intro t _
  exact overlap_le_61 hR sites edgeSite hdL hL hd hclass hmetric hmarks t

/-- The requested reduced-family cap follows once the site family has at
least the reduced cardinality and the explicit geometric conditions hold. -/
theorem reduced_family_le_99
    {period : List Nat} {c : Nat → Fin 6} {C d : Fin 6}
    (hR : TriangleRamsey 4 62) (sites : Finset (Fin 546))
    (edgeSite : Fin 546 → Fin 546 → Fin 6)
    (hsize : SevenColumnBridge.colourCount c d - SevenColumnBridge.fullCount c d ≤ sites.card)
    (hcover : ∀ x ∈ sites, (Finset.univ.filter fun t : Fin 78 =>
      x ∈ translatedMarks period t).card = 48)
    (hdL : d ≠ c 546)
    (hL : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ c 546)
    (hd : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ d)
    (hclass : ∀ x ∈ sites, ∀ y ∈ sites, ∀ z ∈ sites,
      x ≠ y → y ≠ z → x ≠ z →
      edgeSite x y = edgeSite y z → edgeSite x y = edgeSite x z →
      edgeSite x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7)
    (hmetric : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → x.val % 7 = y.val % 7 →
      edgeSite x y = edge c (dist (x.val / 7) (y.val / 7)))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period → ∀ t,
      ¬ translatedMono c C t i j k) :
    SevenColumnBridge.colourCount c d - SevenColumnBridge.fullCount c d ≤ 99 := by
  exact hsize.trans (sites_le_99 hR sites edgeSite hcover hdL hL hd hclass hmetric hmarks)

/-- First listed support, with the remaining geometric inputs explicit. -/
theorem support0_reduced_family_le_99 {c : Nat → Fin 6} {d : Fin 6}
    (hc : MixedPairCore.Proper 546 c) (hfive : MixedPairCore.NoFive)
    (hD : ∀ a ∈ Reflection546.labels, MixedPairCore.Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (h364 : c 364 = c 546) (hR : TriangleRamsey 4 62)
    (sites : Finset (Fin 546)) (edgeSite : Fin 546 → Fin 546 → Fin 6)
    (hsize : SevenColumnBridge.colourCount c d - SevenColumnBridge.fullCount c d ≤ sites.card)
    (hdL : d ≠ c 546)
    (hL : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ c 546)
    (hd : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ d)
    (hclass : ∀ x ∈ sites, ∀ y ∈ sites, ∀ z ∈ sites,
      x ≠ y → y ≠ z → x ≠ z →
      edgeSite x y = edgeSite y z → edgeSite x y = edgeSite x z →
      edgeSite x y = c 315 ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7)
    (hmetric : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → x.val % 7 = y.val % 7 →
      edgeSite x y = edge c (dist (x.val / 7) (y.val / 7))) :
    SevenColumnBridge.colourCount c d - SevenColumnBridge.fullCount c d ≤ 99 := by
  apply reduced_family_le_99 hR sites edgeSite hsize (fun x _ => covers0 x) hdL hL hd hclass hmetric
  intro i j k hij hjk hik hi hj hk t
  exact support0_no_translated_triangle hc hfive hD h14 h196 h231 h364 hij hjk hik hi hj hk t

/-- Second listed support, with the remaining geometric inputs explicit. -/
theorem support1_reduced_family_le_99 {c : Nat → Fin 6} {d : Fin 6}
    (hc : MixedPairCore.Proper 546 c) (hfive : MixedPairCore.NoFive)
    (hD : ∀ a ∈ Reflection546.labels, MixedPairCore.Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (h364 : c 364 = c 546) (hR : TriangleRamsey 4 62)
    (sites : Finset (Fin 546)) (edgeSite : Fin 546 → Fin 546 → Fin 6)
    (hsize : SevenColumnBridge.colourCount c d - SevenColumnBridge.fullCount c d ≤ sites.card)
    (hdL : d ≠ c 546)
    (hL : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ c 546)
    (hd : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → edgeSite x y ≠ d)
    (hclass : ∀ x ∈ sites, ∀ y ∈ sites, ∀ z ∈ sites,
      x ≠ y → y ≠ z → x ≠ z →
      edgeSite x y = edgeSite y z → edgeSite x y = edgeSite x z →
      edgeSite x y = c 441 ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7)
    (hmetric : ∀ x ∈ sites, ∀ y ∈ sites, x ≠ y → x.val % 7 = y.val % 7 →
      edgeSite x y = edge c (dist (x.val / 7) (y.val / 7))) :
    SevenColumnBridge.colourCount c d - SevenColumnBridge.fullCount c d ≤ 99 := by
  apply reduced_family_le_99 hR sites edgeSite hsize (fun x _ => covers1 x) hdL hL hd hclass hmetric
  intro i j k hij hjk hik hi hj hk t
  exact support1_no_translated_triangle hc hfive hD h56 h105 h238 h364 hij hjk hik hi hj hk t

end ClassicalSchur.SevenMarkRamsey
