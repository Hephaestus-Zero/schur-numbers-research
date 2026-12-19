/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.Signature905ExclusionCert
import ClassicalSchur.Reflection546Core
import ClassicalSchur.ObstructionClosure546
import ClassicalSchur.IntervalExtension
import ClassicalSchur.Ramsey

/-!
# Ramsey-Free Exclusion of `BlueprintS6.no_signature905`

Proves that no proper 6-colouring `c : ℕ → Fin 6` of `[1, 546]` can have split
support `[65, 182, 234, 247]` (the `.listed .signature905` row of
`ObstructionClosure546` / `BlueprintS6.lean`), using **only** `MixedPairCore.NoFive`
(`S(5) ≤ 160`) and `LowEndpoints c` — without `RamseyFour60`, without `RamseyFive307`,
without walk tables, and without external search branching.
-/

namespace ClassicalSchur.Signature905Exclusion

open Finset MixedPairCore Reflection546 Signature905ExclusionCert
open scoped BigOperators

/-! ## Section 1: Three-multiplier forced colours for `[65, 182, 234, 247]` -/

private theorem rep546_eq (r : Nat) : rep546 r = min (r % 546) (546 - r % 546) := by
  unfold rep546; dsimp only; split_ifs <;> omega

private theorem pull546_eq_p (u i : Nat) : pull546 u i = p u i := by
  unfold pull546 p pull rep; exact rep546_eq (u * i)

private theorem mono_two_support2 {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive) {D : List Nat} {u : Nat} {d : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u * i % 546)
    (hd : ∀ i, 0 < i → i ≤ 161 → Available 546 c (p u i) (d i)) :
    ∃ x y, 0 < x ∧ 0 < y ∧ x + y ≤ 161 ∧ d x = d y ∧ d y = d (x + y) ∧
      ((p u x ∈ D ∧ p u y ∈ D) ∨ (p u x ∈ D ∧ p u (x + y) ∈ D) ∨
       (p u y ∈ D ∧ p u (x + y) ∈ D)) := by
  obtain ⟨x, y, hx, hy, hxy, exy, eyz⟩ := pull_mono hfive hd
  refine ⟨x, y, hx, hy, hxy, exy, eyz, ?_⟩
  have intact (i : Nat) (hi : 0 < i) (hib : i ≤ 161) (hn : p u i ∉ D) :
      c (u * i % 546) = c (546 - u * i % 546) := by
    by_contra hm
    have hr := Nat.mod_lt (u * i) (by decide : 0 < 546)
    have hb := rep_bounds (hpos i hi hib) hr
    exact hn (hD _ (mem_labels.mpr ⟨hb.1, p_le u i⟩) ((mixed_rep hr).mpr hm))
  by_contra hn
  have hx' : x ≤ 161 := by omega
  have hy' : y ≤ 161 := by omega
  have px := available_unfold (Nat.mod_lt (u * x) (by decide)) (hd x hx hx')
  have py := available_unfold (Nat.mod_lt (u * y) (by decide)) (hd y hy hy')
  have pz := available_unfold (Nat.mod_lt (u * (x + y)) (by decide)) (hd (x + y) (by omega) hxy)
  rw [← exy] at py
  rw [← eyz, ← exy] at pz
  apply no_lifted hc ⟨hpos x hx hx', Nat.mod_lt _ (by decide)⟩
    ⟨hpos y hy hy', Nat.mod_lt _ (by decide)⟩
    ⟨hpos _ (by omega) hxy, Nat.mod_lt _ (by decide)⟩ pull_triple_residue px py pz
  by_cases hxx : p u x ∈ D
  · have hyy : p u y ∉ D := fun h => hn (Or.inl ⟨hxx, h⟩)
    have hzz : p u (x + y) ∉ D := fun h => hn (Or.inr (Or.inl ⟨hxx, h⟩))
    exact Or.inr (Or.inr ⟨intact y hy hy' hyy, intact (x + y) (by omega) hxy hzz⟩)
  · by_cases hyy : p u y ∈ D
    · have hzz : p u (x + y) ∉ D := fun h => hn (Or.inr (Or.inr ⟨hyy, h⟩))
      exact Or.inr (Or.inl ⟨intact x hx hx' hxx, intact (x + y) (by omega) hxy hzz⟩)
    · exact Or.inl ⟨intact x hx hx' hxx, intact y hy hy' hyy⟩

private theorem forced_selected2 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D : List Nat} {u r s : Nat}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u * i % 546)
    (hshape : ∀ x y, 0 < x → 0 < y → x + y ≤ 161 →
      ((p u x ∈ D ∧ p u y ∈ D) ∨ (p u x ∈ D ∧ p u (x + y) ∈ D) ∨
       (p u y ∈ D ∧ p u (x + y) ∈ D)) →
      (p u x = r ∨ p u y = r ∨ p u (x + y) = r) ∧
      (p u x = s ∨ p u y = s ∨ p u (x + y) = s)) :
    c (selected (n := 546) c r) = c (selected (n := 546) c s) := by
  let d (i : Nat) := c (selected (n := 546) c (p u i))
  have hd (i : Nat) (hi : 0 < i) (hb : i ≤ 161) : Available 546 c (p u i) (d i) := by
    have hp := rep_bounds (hpos i hi hb) (Nat.mod_lt (u * i) (by decide))
    exact selected_available hc hp.1 hp.2
  obtain ⟨x, y, hx, hy, hxy, he₁, he₂, hm⟩ := mono_two_support2 hc hfive hD hpos hd
  obtain ⟨hr, hs⟩ := hshape x y hx hy hxy hm
  have all (t : Nat) (ht : p u x = t ∨ p u y = t ∨ p u (x + y) = t) :
      c (selected (n := 546) c t) = d x := by
    rcases ht with ht | ht | ht
    · simp [d, ht]
    · simpa [d, ht] using he₁.symm
    · simpa [d, ht] using he₂.symm.trans he₁.symm
  exact (all r hr).trans (all s hs).symm

private theorem small_indices (u : Nat) (I : List Nat)
    (h : (List.range' 1 161).all (fun i => !(decide (pull546 u i ∈ sig905Support)) || decide (i ∈ I)) = true) :
    ∀ i, 0 < i → i ≤ 161 → p u i ∈ sig905Support → i ∈ I := by
  intro i hi hb hm
  have hh := List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩)
  rw [pull546_eq_p] at hh
  simpa [hm] using hh

private theorem u_pos_checked (u : Nat)
    (h : (List.range' 1 161).all (fun i => decide (0 < u * i % 546)) = true) :
    ∀ i, 0 < i → i ≤ 161 → 0 < u * i % 546 := by
  intro i hi hb
  have hh := List.all_eq_true.mp h i (List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩)
  simpa using hh

private theorem matched_outside {c : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sig905Support)
    {r : Nat} (hr : r ∈ labels) (hrD : r ∉ sig905Support) : c r = c (546 - r) := by
  by_contra h
  exact hrD (hD r hr h)

private theorem selected_of_matched {c : Nat → Fin 6} {r : Nat} (h : c r = c (546 - r)) :
    c (selected (n := 546) c r) = c r := by
  unfold selected
  split <;> simp_all

private theorem shape_u1 : ∀ x y, 0 < x → 0 < y → x + y ≤ 161 →
    ((p 1 x ∈ sig905Support ∧ p 1 y ∈ sig905Support) ∨
     (p 1 x ∈ sig905Support ∧ p 1 (x + y) ∈ sig905Support) ∨
     (p 1 y ∈ sig905Support ∧ p 1 (x + y) ∈ sig905Support)) →
    (p 1 x = 130 ∨ p 1 y = 130 ∨ p 1 (x + y) = 130) ∧
    (p 1 x = 65 ∨ p 1 y = 65 ∨ p 1 (x + y) = 65) := by
  have idx := small_indices 1 [65] cert_idx_1
  intro x y hx hy hz hm
  have hc : x = 65 ∧ y = 65 := by
    rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x + y) (by omega) hz hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x + y) (by omega) hz hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
  rcases hc with ⟨rfl, rfl⟩
  decide

private theorem shape_u29 : ∀ x y, 0 < x → 0 < y → x + y ≤ 161 →
    ((p 29 x ∈ sig905Support ∧ p 29 y ∈ sig905Support) ∨
     (p 29 x ∈ sig905Support ∧ p 29 (x + y) ∈ sig905Support) ∨
     (p 29 y ∈ sig905Support ∧ p 29 (x + y) ∈ sig905Support)) →
    (p 29 x = 52 ∨ p 29 y = 52 ∨ p 29 (x + y) = 52) ∧
    (p 29 x = 247 ∨ p 29 y = 247 ∨ p 29 (x + y) = 247) := by
  have idx := small_indices 29 [65] cert_idx_29
  intro x y hx hy hz hm
  have hc : x = 65 ∧ y = 65 := by
    rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have ha := idx x hx (by omega) ha
      have hb := idx y hy (by omega) hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
    · have ha := idx x hx (by omega) ha
      have hb := idx (x + y) (by omega) hz hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
    · have ha := idx y hy (by omega) ha
      have hb := idx (x + y) (by omega) hz hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      omega
  rcases hc with ⟨rfl, rfl⟩
  decide

/-- Pullback-forced colour equations and inequalities for `signature905 = [65, 182, 234, 247]`. -/
theorem signature905_forced {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sig905Support)
    (h65 : c 65 = c 546) (h234 : c 234 = c 546) (h247 : c 247 = c 546) :
    c 130 = c 481 ∧ c 416 = c 481 ∧
    c 78 = c 312 ∧ c 468 = c 312 ∧
    c 52 = c 299 ∧ c 494 = c 299 ∧
    c 182 ≠ c 546 ∧ c 481 ≠ c 546 ∧ c 312 ≠ c 546 ∧ c 299 ≠ c 546 ∧
    ¬ (c 481 = c 312 ∧ c 312 = c 299) ∧
    ¬ (c 481 = c 182 ∧ c 312 = c 182) ∧
    ¬ (c 481 = c 182 ∧ c 299 = c 182) ∧
    ¬ (c 312 = c 182 ∧ c 299 = c 182) := by
  have hp1 := u_pos_checked 1 cert_pos_1
  have hp29 := u_pos_checked 29 cert_pos_29
  have hp17 := u_pos_checked 17 cert_pos_17
  have h130m : c 130 = c 416 := matched_outside hD (by decide) (by decide)
  have h78m : c 78 = c 468 := matched_outside hD (by decide) (by decide)
  have h52m : c 52 = c 494 := matched_outside hD (by decide) (by decide)
  have h13m : c 13 = c 533 := matched_outside hD (by decide) (by decide)
  have h130 : c 130 = c 481 := by
    have h := forced_selected2 hc hfive hD hp1 shape_u1
    rw [selected_of_matched h130m] at h
    simpa [selected, h65] using h
  have h416 : c 416 = c 481 := h130m.symm.trans h130
  have h52 : c 52 = c 299 := by
    have h := forced_selected2 hc hfive hD hp29 shape_u29
    rw [selected_of_matched h52m] at h
    simpa [selected, h247] using h
  have h494 : c 494 = c 299 := h52m.symm.trans h52
  have h78 : c 78 = c 312 := by
    let d (i : Nat) := c (selected (n := 546) c (p 17 i))
    have hd (i : Nat) (hi : 0 < i) (hb : i ≤ 161) : Available 546 c (p 17 i) (d i) := by
      have hp := rep_bounds (hp17 i hi hb) (Nat.mod_lt (17 * i) (by decide))
      exact selected_available hc hp.1 hp.2
    obtain ⟨x, y, hx, hy, hxy, he₁, he₂, hm⟩ := mono_two_support2 hc hfive hD hp17 hd
    have idx := small_indices 17 [78, 143] cert_idx_17
    have hcase : (x = 78 ∧ y = 78) ∨ (x = 65 ∧ y = 78) ∨ (x = 78 ∧ y = 65) := by
      rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha := idx x hx (by omega) ha
        have hb := idx y hy (by omega) hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        omega
      · have ha := idx x hx (by omega) ha
        have hb := idx (x + y) (by omega) hxy hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        omega
      · have ha := idx y hy (by omega) ha
        have hb := idx (x + y) (by omega) hxy hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
        omega
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h78p : p 17 78 = 234 := by decide
      have h156p : p 17 156 = 78 := by decide
      have eq1 : c (selected (n := 546) c 234) = c (selected (n := 546) c 78) := by
        simpa [d, h78p, h156p] using he₂
      rw [selected_of_matched h78m] at eq1
      have eq2 : c 312 = c 78 := by simpa [selected, h234] using eq1
      exact eq2.symm
    · exfalso
      have h65p : p 17 65 = 13 := by decide
      have h78p : p 17 78 = 234 := by decide
      have h143p : p 17 143 = 247 := by decide
      have e1 : c (selected (n := 546) c 13) = c (selected (n := 546) c 234) := by
        simpa [d, h65p, h78p] using he₁
      have e2 : c (selected (n := 546) c 234) = c (selected (n := 546) c 247) := by
        simpa [d, h78p, h143p] using he₂
      rw [selected_of_matched h13m] at e1
      have hc13 : c 13 = c 312 := by simpa [selected, h234] using e1
      have hc312 : c 312 = c 299 := by simpa [selected, h234, h247] using e2
      exact hc 13 299 (by decide) (by decide) (by decide) ⟨hc13.trans hc312, hc312.symm⟩
    · exfalso
      have h65p : p 17 65 = 13 := by decide
      have h78p : p 17 78 = 234 := by decide
      have h143p : p 17 143 = 247 := by decide
      have e1 : c (selected (n := 546) c 234) = c (selected (n := 546) c 13) := by
        simpa [d, h78p, h65p] using he₁
      have e2 : c (selected (n := 546) c 13) = c (selected (n := 546) c 247) := by
        simpa [d, h65p, h143p] using he₂
      rw [selected_of_matched h13m] at e1 e2
      have hc13 : c 312 = c 13 := by simpa [selected, h234] using e1
      have hc299 : c 13 = c 299 := by simpa [selected, h247] using e2
      exact hc 13 299 (by decide) (by decide) (by decide) ⟨hc299, hc299.symm.trans hc13.symm⟩
  have h468 : c 468 = c 312 := h78m.symm.trans h78
  refine ⟨h130, h416, h78, h468, h52, h494, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact hc 65 182 (by decide) (by decide) (by decide) ⟨h65.trans h.symm, h.trans h247.symm⟩
  · intro h; exact hc 65 481 (by decide) (by decide) (by decide) ⟨h65.trans h.symm, h⟩
  · intro h; exact hc 234 312 (by decide) (by decide) (by decide) ⟨h234.trans h.symm, h⟩
  · intro h; exact hc 247 299 (by decide) (by decide) (by decide) ⟨h247.trans h.symm, h⟩
  · rintro ⟨hAB, hBC⟩
    exact hc 52 78 (by decide) (by decide) (by decide)
      ⟨h52.trans (hBC.symm.trans h78.symm), h78.trans (hAB.symm.trans h130.symm)⟩
  · rintro ⟨hAe, hBe⟩
    exact hc 130 182 (by decide) (by decide) (by decide)
      ⟨h130.trans hAe, hBe.symm⟩
  · rintro ⟨hAe, hCe⟩
    exact hc 182 299 (by decide) (by decide) (by decide)
      ⟨hCe.symm, hCe.trans hAe.symm⟩
  · rintro ⟨hBe, hCe⟩
    exact hc 182 312 (by decide) (by decide) (by decide)
      ⟨hBe.symm, hBe.trans (hCe.symm.trans h494.symm)⟩

/-! ## Section 2: Projected 5-colouring on `ZMod 546` and triangle classification -/

private def proj (c : Nat → Fin 6) (x : ZMod 546) : Fin 6 :=
  c (selected (n := 546) c (rep 546 x.val))

private theorem rep_eq_rep546 (x : ZMod 546) : rep 546 x.val = rep546 x.val := by
  unfold rep; rw [rep546_eq, Nat.mod_eq_of_lt x.val_lt]

private theorem zmod_sub_val (a b : ZMod 546) :
    (b - a).val = (b.val + 546 - a.val) % 546 := by
  have ha := a.val_lt
  have hb := b.val_lt
  have h1 : b - a = ((b.val + 546 - a.val : Nat) : ZMod 546) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    have hba : (b - a + a).val = b.val := by rw [sub_add_cancel]
    rw [ZMod.val_add] at hba
    have hlt := (b - a).val_lt
    omega
  rw [h1, ZMod.val_natCast]

private theorem cdiff_val (a b : ZMod 546) : cdiff a.val b.val = rep546 (b - a).val := by
  unfold cdiff rep546
  rw [zmod_sub_val, Nat.mod_mod]

private theorem rep546_neg (x : ZMod 546) : rep546 (-x).val = rep546 x.val := by
  by_cases hx : x = 0
  · subst hx; decide
  · have hxpos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hx)
    have hxlt : x.val < 546 := x.val_lt
    have hnv : (-x).val = 546 - x.val := by rw [ZMod.neg_val]; simp [hx]
    rw [rep546_eq, rep546_eq, hnv, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hxlt]
    omega

private theorem proj_neg (c : Nat → Fin 6) {x : ZMod 546} (_hx : x ≠ 0) :
    proj c (-x) = proj c x := by
  unfold proj
  rw [rep_eq_rep546, rep_eq_rep546, rep546_neg]

private theorem proj_eq_of_rep546_eq (c : Nat → Fin 6) {x y : ZMod 546}
    (h : rep546 x.val = rep546 y.val) : proj c x = proj c y := by
  unfold proj
  rw [rep_eq_rep546, rep_eq_rep546, h]

private theorem proj_available {c : Nat → Fin 6} (hc : Proper 546 c)
    {x : ZMod 546} (hx : x ≠ 0) : Available 546 c x.val (proj c x) := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hx)
  have hxlt : x.val < 546 := x.val_lt
  have hrb := rep_bounds hxpos hxlt
  exact available_unfold hxlt (selected_available hc hrb.1 hrb.2)

private theorem proj_ne_L {c : Nat → Fin 6} (hc : Proper 546 c)
    {x : ZMod 546} (hx : x ≠ 0) : proj c x ≠ c 546 :=
  (proj_available hc hx).1

private theorem proj_of_matched {c : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sig905Support)
    {r : Nat} (hr : r ∈ labels) (hrD : r ∉ sig905Support) :
    ∀ x : ZMod 546, rep546 x.val = r → proj c x = c r := by
  intro x hrx
  have hm := matched_outside hD hr hrD
  unfold proj
  rw [rep_eq_rep546, hrx]
  exact selected_of_matched hm

private theorem mono_two_in_support {c : Nat → Fin 6} (hc : Proper 546 c)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sig905Support)
    {x y z : ZMod 546} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : proj c (y - x) = proj c (z - y)) (h2 : proj c (y - x) = proj c (z - x)) :
    (rep546 (y - x).val ∈ sig905Support ∧ rep546 (z - y).val ∈ sig905Support) ∨
    (rep546 (y - x).val ∈ sig905Support ∧ rep546 (z - x).val ∈ sig905Support) ∨
    (rep546 (z - y).val ∈ sig905Support ∧ rep546 (z - x).val ∈ sig905Support) := by
  have ha0 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hb0 : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hc0 : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have ha : 0 < (y - x).val ∧ (y - x).val < 546 :=
    ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha0), (y - x).val_lt⟩
  have hb : 0 < (z - y).val ∧ (z - y).val < 546 :=
    ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hb0), (z - y).val_lt⟩
  have hz : 0 < (z - x).val ∧ (z - x).val < 546 :=
    ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hc0), (z - x).val_lt⟩
  have hsum : ((y - x).val + (z - y).val) % 546 = (z - x).val := by
    rw [← ZMod.val_add, show (y - x) + (z - y) = z - x by abel]
  have va := proj_available hc ha0
  have vb := proj_available hc hb0
  have vz := proj_available hc hc0
  rw [← h1] at vb
  rw [← h2] at vz
  have intact : ∀ u : ZMod 546, u ≠ 0 → rep546 u.val ∉ sig905Support →
      c u.val = c (546 - u.val) := by
    intro u hu hnot
    by_contra hmix
    have hupos : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hu)
    have hult : u.val < 546 := u.val_lt
    have hrb := rep_bounds hupos hult
    have hlab : rep 546 u.val ∈ labels :=
      mem_labels.mpr ⟨hrb.1, by unfold rep; omega⟩
    have hin := hD _ hlab ((mixed_rep hult).mpr hmix)
    rw [rep_eq_rep546] at hin
    exact hnot hin
  by_contra hnone
  apply no_lifted hc ha hb hz hsum va vb vz
  by_cases hA : rep546 (y - x).val ∈ sig905Support
  · have hB : rep546 (z - y).val ∉ sig905Support := fun h => hnone (Or.inl ⟨hA, h⟩)
    have hC : rep546 (z - x).val ∉ sig905Support := fun h => hnone (Or.inr (Or.inl ⟨hA, h⟩))
    exact Or.inr (Or.inr ⟨intact _ hb0 hB, intact _ hc0 hC⟩)
  · by_cases hB : rep546 (z - y).val ∈ sig905Support
    · have hC : rep546 (z - x).val ∉ sig905Support := fun h => hnone (Or.inr (Or.inr ⟨hB, h⟩))
      exact Or.inr (Or.inl ⟨intact _ ha0 hA, intact _ hc0 hC⟩)
    · exact Or.inl ⟨intact _ ha0 hA, intact _ hb0 hB⟩

private theorem sort3_cases (a b c : Nat) :
    (sort3 a b c = (a, b, c) ∧ a ≤ b ∧ b ≤ c) ∨
    (sort3 a b c = (a, c, b) ∧ a ≤ c ∧ c ≤ b) ∨
    (sort3 a b c = (b, a, c) ∧ b ≤ a ∧ a ≤ c) ∨
    (sort3 a b c = (b, c, a) ∧ b ≤ c ∧ c ≤ a) ∨
    (sort3 a b c = (c, a, b) ∧ c ≤ a ∧ a ≤ b) ∨
    (sort3 a b c = (c, b, a) ∧ c ≤ b ∧ b ≤ a) := by
  unfold sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c
  · exact Or.inl ⟨by simp [h1, h2], h1, h2⟩
  · omega
  · exact Or.inr (Or.inl ⟨by simp [h1, h2, h3], h3, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [h1, h2, h3], by omega, h1⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [h1, h3, show b ≤ a by omega], by omega, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [h1, h2, h3], h2, by omega⟩)))
  · omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [h1, h2, h3], by omega, by omega⟩))))

private theorem sort3_comm12 (a b c : Nat) : sort3 a b c = sort3 b a c := by
  rcases sort3_cases a b c with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
  rcases sort3_cases b a c with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ <;>
  rw [h1, h2] <;> ext <;> dsimp only <;> omega

private theorem sort3_comm23 (a b c : Nat) : sort3 a b c = sort3 a c b := by
  rcases sort3_cases a b c with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;>
  rcases sort3_cases a c b with ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ | ⟨h2, _, _⟩ <;>
  rw [h1, h2] <;> ext <;> dsimp only <;> omega

private theorem mem_sig905Signed_of_rep (u : ZMod 546) (h : rep546 u.val ∈ sig905Support) :
    u.val ∈ sig905Signed := by
  have hu := u.val_lt
  rw [rep546_eq, Nat.mod_eq_of_lt hu] at h
  simp only [sig905Support, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [sig905Signed, List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem geom_tri_of_two_in_support {a b d : ZMod 546}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0) (hsum : a + b = d)
    (hm : (rep546 a.val ∈ sig905Support ∧ rep546 b.val ∈ sig905Support) ∨
          (rep546 a.val ∈ sig905Support ∧ rep546 d.val ∈ sig905Support) ∨
          (rep546 b.val ∈ sig905Support ∧ rep546 d.val ∈ sig905Support)) :
    sort3 (rep546 a.val) (rep546 b.val) (rep546 d.val) ∈ sig905GeomTris := by
  have check : ∀ (u v : ZMod 546), u.val ∈ sig905Signed → v.val ∈ sig905Signed → (u + v) ≠ 0 →
      sort3 (rep546 u.val) (rep546 v.val) (rep546 (u + v).val) ∈ sig905GeomTris := by
    intro u v hu hv huv
    have h1 := List.all_eq_true.mp cert_geom_classify u.val hu
    have h2 := List.all_eq_true.mp h1 v.val hv
    have hzv : (u.val + v.val) % 546 = (u + v).val := (ZMod.val_add u v).symm
    have hne0 : (u.val + v.val) % 546 ≠ 0 := by rw [hzv]; exact (ZMod.val_ne_zero _).mpr huv
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h2
    have h3 := h2.resolve_left hne0
    rwa [hzv] at h3
  rcases hm with ⟨hA, hB⟩ | ⟨hA, hD⟩ | ⟨hB, hD⟩
  · have h := check a b (mem_sig905Signed_of_rep a hA) (mem_sig905Signed_of_rep b hB) (by rwa [hsum])
    rwa [hsum] at h
  · have hsum' : -a + d = b := by rw [← hsum]; abel
    have hA' : rep546 (-a).val ∈ sig905Support := by rwa [rep546_neg]
    have h := check (-a) d (mem_sig905Signed_of_rep (-a) hA') (mem_sig905Signed_of_rep d hD) (by rwa [hsum'])
    rw [hsum', rep546_neg, sort3_comm23] at h
    exact h
  · have hsum' : -b + d = a := by rw [← hsum]; abel
    have hB' : rep546 (-b).val ∈ sig905Support := by rwa [rep546_neg]
    have h := check (-b) d (mem_sig905Signed_of_rep (-b) hB') (mem_sig905Signed_of_rep d hD) (by rwa [hsum'])
    rw [hsum', rep546_neg, sort3_comm23, sort3_comm12] at h
    exact h

private theorem sort3_eq_mem {a b c x y z : Nat} (h : sort3 a b c = (x, y, z)) :
    (a = x ∨ b = x ∨ c = x) ∧ (a = y ∨ b = y ∨ c = y) ∧ (a = z ∨ b = z ∨ c = z) := by
  rcases sort3_cases a b c with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;>
  · rw [hs] at h; cases h; tauto

/-- Exact classification of every monochromatic triangle in `proj c` under `signature905`. -/
private structure Sig905Data (c : Nat → Fin 6) : Prop where
  hc : Proper 546 c
  hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sig905Support
  h65 : c 65 = c 546
  h234 : c 234 = c 546
  h247 : c 247 = c 546
  h130 : c 130 = c 481
  h416 : c 416 = c 481
  h78 : c 78 = c 312
  h468 : c 468 = c 312
  h52 : c 52 = c 299
  h494 : c 494 = c 299
  h182L : c 182 ≠ c 546
  hAL : c 481 ≠ c 546
  hBL : c 312 ≠ c 546
  hCL : c 299 ≠ c 546
  hnotABC : ¬ (c 481 = c 312 ∧ c 312 = c 299)
  hnotABe : ¬ (c 481 = c 182 ∧ c 312 = c 182)
  hnotACe : ¬ (c 481 = c 182 ∧ c 299 = c 182)
  hnotBCe : ¬ (c 312 = c 182 ∧ c 299 = c 182)

private theorem sig905_proj_65 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 65) : proj c x = c 481 := by
  unfold proj; rw [rep_eq_rep546, h]; simp [selected, S.h65]

private theorem sig905_proj_130 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 130) : proj c x = c 481 :=
  (proj_of_matched S.hD (by decide) (by decide) x h).trans S.h130

private theorem sig905_proj_234 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 234) : proj c x = c 312 := by
  unfold proj; rw [rep_eq_rep546, h]; simp [selected, S.h234]

private theorem sig905_proj_78 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 78) : proj c x = c 312 :=
  (proj_of_matched S.hD (by decide) (by decide) x h).trans S.h78

private theorem sig905_proj_247 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 247) : proj c x = c 299 := by
  unfold proj; rw [rep_eq_rep546, h]; simp [selected, S.h247]

private theorem sig905_proj_52 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 52) : proj c x = c 299 :=
  (proj_of_matched S.hD (by decide) (by decide) x h).trans S.h52

private theorem sig905_proj_182 {c : Nat → Fin 6} (S : Sig905Data c) (x : ZMod 546)
    (h : rep546 x.val = 182) : proj c x = c 182 := by
  unfold proj; rw [rep_eq_rep546, h]; simp [selected, S.h182L]

private theorem sig905_tri_classify {c : Nat → Fin 6} (S : Sig905Data c)
    {col : Fin 6} {x y z : ZMod 546} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : proj c (y - x) = col) (h2 : proj c (z - y) = col) (h3 : proj c (z - x) = col) :
    (canonTri x.val y.val z.val = triA ∧ col = c 481) ∨
    (canonTri x.val y.val z.val = triB ∧ col = c 312) ∨
    (canonTri x.val y.val z.val = triC ∧ col = c 299) ∨
    (canonTri x.val y.val z.val = triE ∧ col = c 182) ∨
    (canonTri x.val y.val z.val = triAe ∧ col = c 481 ∧ col = c 182 ∧ c 117 = c 182) := by
  have ha0 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hb0 : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  have hd0 : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have hsum : (y - x) + (z - y) = z - x := by abel
  have hm := mono_two_in_support S.hc S.hD hxy hyz hxz (h1.trans h2.symm) (h1.trans h3.symm)
  have hgeom := geom_tri_of_two_in_support ha0 hb0 hd0 hsum hm
  have hct : canonTri x.val y.val z.val =
      sort3 (rep546 (y - x).val) (rep546 (z - y).val) (rep546 (z - x).val) := by
    unfold canonTri
    rw [cdiff_val, cdiff_val, cdiff_val]
  rw [← hct] at hgeom
  have hasVal : ∀ r : Nat, (rep546 (y - x).val = r ∨ rep546 (z - y).val = r ∨ rep546 (z - x).val = r) →
      ∃ u : ZMod 546, rep546 u.val = r ∧ proj c u = col := by
    intro r hr
    rcases hr with hr | hr | hr
    · exact ⟨y - x, hr, h1⟩
    · exact ⟨z - y, hr, h2⟩
    · exact ⟨z - x, hr, h3⟩
  have hcol_of_matched : ∀ r : Nat, r ∈ labels → r ∉ sig905Support →
      (rep546 (y - x).val = r ∨ rep546 (z - y).val = r ∨ rep546 (z - x).val = r) → c r = col := by
    intro r hrl hrD hr
    obtain ⟨u, hru, hfu⟩ := hasVal r hr
    exact (proj_of_matched S.hD hrl hrD u hru).symm.trans hfu
  have hcol_65 : (rep546 (y - x).val = 65 ∨ rep546 (z - y).val = 65 ∨ rep546 (z - x).val = 65) → col = c 481 := by
    intro hr; obtain ⟨u, hru, hfu⟩ := hasVal 65 hr; exact hfu.symm.trans (sig905_proj_65 S u hru)
  have hcol_130 : (rep546 (y - x).val = 130 ∨ rep546 (z - y).val = 130 ∨ rep546 (z - x).val = 130) → col = c 481 := by
    intro hr; obtain ⟨u, hru, hfu⟩ := hasVal 130 hr; exact hfu.symm.trans (sig905_proj_130 S u hru)
  have hcol_234 : (rep546 (y - x).val = 234 ∨ rep546 (z - y).val = 234 ∨ rep546 (z - x).val = 234) → col = c 312 := by
    intro hr; obtain ⟨u, hru, hfu⟩ := hasVal 234 hr; exact hfu.symm.trans (sig905_proj_234 S u hru)
  have hcol_247 : (rep546 (y - x).val = 247 ∨ rep546 (z - y).val = 247 ∨ rep546 (z - x).val = 247) → col = c 299 := by
    intro hr; obtain ⟨u, hru, hfu⟩ := hasVal 247 hr; exact hfu.symm.trans (sig905_proj_247 S u hru)
  have hcol_52 : (rep546 (y - x).val = 52 ∨ rep546 (z - y).val = 52 ∨ rep546 (z - x).val = 52) → col = c 299 := by
    intro hr; obtain ⟨u, hru, hfu⟩ := hasVal 52 hr; exact hfu.symm.trans (sig905_proj_52 S u hru)
  have hcol_182 : (rep546 (y - x).val = 182 ∨ rep546 (z - y).val = 182 ∨ rep546 (z - x).val = 182) → col = c 182 := by
    intro hr; obtain ⟨u, hru, hfu⟩ := hasVal 182 hr; exact hfu.symm.trans (sig905_proj_182 S u hru)
  simp only [sig905GeomTris, List.mem_cons, List.not_mem_nil, or_false] at hgeom
  rcases hgeom with h | h | h | h | h | h | h | h | h | h | h | h
  · left; exact ⟨h, hcol_65 (sort3_eq_mem (hct.symm.trans h)).1⟩
  · right; left; exact ⟨h, hcol_234 (sort3_eq_mem (hct.symm.trans h)).2.1⟩
  · right; right; left; exact ⟨h, hcol_247 (sort3_eq_mem (hct.symm.trans h)).2.1⟩
  · right; right; right; left; exact ⟨h, hcol_182 (sort3_eq_mem (hct.symm.trans h)).1⟩
  · have hm' := sort3_eq_mem (hct.symm.trans h)
    have hA := hcol_65 hm'.1
    have h117 := hcol_of_matched 117 (by decide) (by decide) hm'.2.1
    have hE := hcol_182 hm'.2.2
    right; right; right; right; exact ⟨h, hA, hE, h117.trans hE⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have h13 := hcol_of_matched 13 (by decide) (by decide) hm'.1
    have hB := hcol_234 hm'.2.1
    have hC := hcol_247 hm'.2.2
    exact S.hc 13 299 (by decide) (by decide) (by decide) ⟨h13.trans hC, hC.symm.trans hB⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have hC := hcol_52 hm'.1; have hE := hcol_182 hm'.2.1; have hB := hcol_234 hm'.2.2
    exact S.hnotBCe ⟨hB.symm.trans hE, hC.symm.trans hE⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have hA := hcol_65 hm'.1
    have h169 := hcol_of_matched 169 (by decide) (by decide) hm'.2.1
    have hB := hcol_234 hm'.2.2
    exact S.hc 169 312 (by decide) (by decide) (by decide) ⟨h169.trans hB, hB.symm.trans hA⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have hA := hcol_65 hm'.1; have hE := hcol_182 hm'.2.1; have hC := hcol_247 hm'.2.2
    exact S.hnotACe ⟨hA.symm.trans hE, hC.symm.trans hE⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have hA := hcol_65 hm'.1; have hB := hcol_234 hm'.2.1; have hC := hcol_247 hm'.2.2
    exact S.hnotABC ⟨hA.symm.trans hB, hB.symm.trans hC⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have h117 := hcol_of_matched 117 (by decide) (by decide) hm'.1
    have hE := hcol_182 hm'.2.1; have hC := hcol_247 hm'.2.2
    exact S.hc 117 182 (by decide) (by decide) (by decide) ⟨h117.trans hE, hE.symm.trans hC⟩
  · exfalso
    have hm' := sort3_eq_mem (hct.symm.trans h)
    have hA := hcol_130 hm'.1; have hE := hcol_182 hm'.2.1; have hB := hcol_234 hm'.2.2
    exact S.hnotABe ⟨hA.symm.trans hE, hB.symm.trans hE⟩

/-- Direct forbidden-colour lemmas derived from `sig905_tri_classify` on explicit triples. -/
private theorem sig905_forb_sum {c : Nat → Fin 6} (S : Sig905Data c) {col : Fin 6}
    {a b : Nat} (ha : a < 546) (hb : b < 546) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : a ≠ b)
    (hnot : canonTri 0 a b ≠ triA ∧ canonTri 0 a b ≠ triB ∧ canonTri 0 a b ≠ triC ∧
            canonTri 0 a b ≠ triE ∧ canonTri 0 a b ≠ triAe)
    (hfa : proj c (a : ZMod 546) = col) (hfb : proj c (b : ZMod 546) = col) :
    proj c ((b : ZMod 546) - (a : ZMod 546)) ≠ col := by
  intro hfab
  have ha' : (0 : ZMod 546) ≠ (a : ZMod 546) := fun h => ha0 (by
    have := congrArg ZMod.val h; simp [Nat.mod_eq_of_lt ha] at this; exact this.symm)
  have hb' : (0 : ZMod 546) ≠ (b : ZMod 546) := fun h => hb0 (by
    have := congrArg ZMod.val h; simp [Nat.mod_eq_of_lt hb] at this; exact this.symm)
  have hab' : (a : ZMod 546) ≠ (b : ZMod 546) := fun h => hab (by
    have := congrArg ZMod.val h; simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this; exact this)
  have hcl := sig905_tri_classify S ha' hab' hb' (by simpa using hfa) hfab (by simpa using hfb)
  have hv0 : (0 : ZMod 546).val = 0 := rfl
  have hva : (a : ZMod 546).val = a := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]
  have hvb : (b : ZMod 546).val = b := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  rw [hv0, hva, hvb] at hcl
  rcases hcl with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact hnot.1 h
  · exact hnot.2.1 h
  · exact hnot.2.2.1 h
  · exact hnot.2.2.2.1 h
  · exact hnot.2.2.2.2 h

private theorem sig905_ban_195_A {c : Nat → Fin 6} (S : Sig905Data c)
    (x : ZMod 546) (hx : rep546 x.val = 195) : proj c x ≠ c 481 := by
  have h := sig905_forb_sum S (col := c 481) (a := 65) (b := 416)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (sig905_proj_65 S 65 (by decide)) (sig905_proj_130 S 416 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (416 : ZMod 546) - 65) (y := x)
    (by rw [hx]; decide)).trans heq

private theorem sig905_ban_260_A {c : Nat → Fin 6} (S : Sig905Data c)
    (x : ZMod 546) (hx : rep546 x.val = 260) : proj c x ≠ c 481 := by
  have h := sig905_forb_sum S (col := c 481) (a := 130) (b := 416)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (sig905_proj_130 S 130 (by decide)) (sig905_proj_130 S 416 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (416 : ZMod 546) - 130) (y := x)
    (by rw [hx]; decide)).trans heq

private theorem sig905_ban_156_B {c : Nat → Fin 6} (S : Sig905Data c)
    (x : ZMod 546) (hx : rep546 x.val = 156) : proj c x ≠ c 312 := by
  have h := sig905_forb_sum S (col := c 312) (a := 78) (b := 468)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (sig905_proj_78 S 78 (by decide)) (sig905_proj_78 S 468 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (468 : ZMod 546) - 78) (y := x)
    (by rw [hx]; decide)).trans heq

private theorem sig905_ban_104_C {c : Nat → Fin 6} (S : Sig905Data c)
    (x : ZMod 546) (hx : rep546 x.val = 104) : proj c x ≠ c 299 := by
  have h := sig905_forb_sum S (col := c 299) (a := 52) (b := 494)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (sig905_proj_52 S 52 (by decide)) (sig905_proj_52 S 494 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (494 : ZMod 546) - 52) (y := x)
    (by rw [hx]; decide)).trans heq

private theorem sig905_ban_195_C {c : Nat → Fin 6} (S : Sig905Data c)
    (x : ZMod 546) (hx : rep546 x.val = 195) : proj c x ≠ c 299 := by
  have h := sig905_forb_sum S (col := c 299) (a := 52) (b := 247)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (sig905_proj_52 S 52 (by decide)) (sig905_proj_247 S 247 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (247 : ZMod 546) - 52) (y := x)
    (by rw [hx]; decide)).trans heq

private theorem sig905_ban_13_AeAe {c : Nat → Fin 6} (S : Sig905Data c)
    (hAe : c 481 = c 182) (h117 : c 117 = c 182)
    (x : ZMod 546) (hx : rep546 x.val = 13) : proj c x ≠ c 481 := by
  have hp117 : proj c (117 : ZMod 546) = c 481 := by
    rw [proj_of_matched S.hD (r := 117) (by decide) (by decide) 117 (by decide), h117, ← hAe]
  have h := sig905_forb_sum S (col := c 481) (a := 117) (b := 130)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hp117 (sig905_proj_130 S 130 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (130 : ZMod 546) - 117) (y := x)
    (by rw [hx]; decide)).trans heq

private theorem sig905_ban_260_BC {c : Nat → Fin 6} (S : Sig905Data c)
    (hBC : c 312 = c 299) (x : ZMod 546) (hx : rep546 x.val = 260) : proj c x ≠ c 312 := by
  have hp52 : proj c (52 : ZMod 546) = c 312 := (sig905_proj_52 S 52 (by decide)).trans hBC.symm
  have h := sig905_forb_sum S (col := c 312) (a := 52) (b := 312)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hp52 (sig905_proj_234 S 312 (by decide))
  intro heq
  apply h
  exact (proj_eq_of_rep546_eq c (x := (312 : ZMod 546) - 52) (y := x)
    (by rw [hx]; decide)).trans heq

/-! ## Section 3: List bridges and soundness of `Signature905ExclusionCert` -/

private theorem mem_insertSorted (x : Nat) (xs : List Nat) (y : Nat) :
    y ∈ insertSorted x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    unfold insertSorted
    split_ifs with h1 h2
    · simp only [List.mem_cons]
    · have hxz : x = z := beq_iff_eq.mp h2
      subst hxz; simp only [List.mem_cons]; tauto
    · simp only [List.mem_cons, ih]; tauto

private theorem pairwise_lt_insertSorted (x : Nat) {xs : List Nat}
    (h : xs.Pairwise (· < ·)) : (insertSorted x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertSorted]
  | cons z zs ih =>
    rw [List.pairwise_cons] at h
    unfold insertSorted
    split_ifs with h1 h2
    · rw [List.pairwise_cons]
      refine ⟨fun w hw => ?_, List.pairwise_cons.mpr h⟩
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact h1
      · exact Nat.lt_trans h1 (h.1 w hw)
    · exact List.pairwise_cons.mpr h
    · have hzx : z < x := by
        have hne : x ≠ z := fun heq => h2 (beq_iff_eq.mpr heq)
        omega
      rw [List.pairwise_cons]
      refine ⟨fun w hw => ?_, ih h.2⟩
      rcases (mem_insertSorted x zs w).mp hw with rfl | hw
      · exact hzx
      · exact h.1 w hw

private theorem nodup_of_pairwise_lt {xs : List Nat} (h : xs.Pairwise (· < ·)) : xs.Nodup :=
  h.imp (fun hlt => Nat.ne_of_lt hlt)

private theorem foldl_insertSorted_mem (acc xs : List Nat) (y : Nat) :
    y ∈ xs.foldl (fun a x => insertSorted x a) acc ↔ y ∈ acc ∨ y ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, mem_insertSorted, List.mem_cons]
    tauto

private theorem foldl_insertSorted_pw (acc xs : List Nat) (h : acc.Pairwise (· < ·)) :
    (xs.foldl (fun a x => insertSorted x a) acc).Pairwise (· < ·) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons x xs ih => exact ih _ (pairwise_lt_insertSorted x h)

private theorem mem_sortUnique (xs : List Nat) (y : Nat) : y ∈ sortUnique xs ↔ y ∈ xs := by
  simpa [sortUnique] using foldl_insertSorted_mem [] xs y

private theorem pw_sortUnique (xs : List Nat) : (sortUnique xs).Pairwise (· < ·) :=
  foldl_insertSorted_pw [] xs List.Pairwise.nil

private theorem mem_unionSorted (a b : List Nat) (y : Nat) : y ∈ unionSorted a b ↔ y ∈ a ∨ y ∈ b :=
  foldl_insertSorted_mem a b y

private theorem pw_unionSorted {a : List Nat} (ha : a.Pairwise (· < ·)) (b : List Nat) :
    (unionSorted a b).Pairwise (· < ·) :=
  foldl_insertSorted_pw a b ha

private theorem mem_ancVerts (anc : List (Nat × Nat)) (y : Nat) :
    y ∈ ancVerts anc ↔ ∃ p ∈ anc, y = p.1 ∨ y = p.2 := by
  unfold ancVerts
  rw [mem_sortUnique]
  have aux : ∀ (acc : List Nat) (l : List (Nat × Nat)),
      y ∈ l.foldl (fun a p => p.1 :: p.2 :: a) acc ↔ y ∈ acc ∨ ∃ p ∈ l, y = p.1 ∨ y = p.2 := by
    intro acc l
    induction l generalizing acc with
    | nil => simp
    | cons p ps ih =>
      simp only [List.foldl_cons, ih, List.mem_cons]
      constructor
      · rintro ((rfl | rfl | ha) | ⟨q, hq, hq'⟩)
        · exact Or.inr ⟨p, Or.inl rfl, Or.inl rfl⟩
        · exact Or.inr ⟨p, Or.inl rfl, Or.inr rfl⟩
        · exact Or.inl ha
        · exact Or.inr ⟨q, Or.inr hq, hq'⟩
      · rintro (ha | ⟨q, (rfl | hq), hq'⟩)
        · exact Or.inl (Or.inr (Or.inr ha))
        · rcases hq' with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr ⟨q, hq, hq'⟩
  simpa using aux [] anc

private theorem mem_allSublists (xs ys : List Nat) : ys ∈ allSublists xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [allSublists, List.mem_singleton]
    exact ⟨fun h => h ▸ List.Sublist.slnil, fun h => List.sublist_nil.mp h⟩
  | cons x xs ih =>
    simp only [allSublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨zs, hzs, rfl⟩)
      · exact List.Sublist.cons x h
      · exact List.Sublist.cons_cons x hzs
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

private theorem eq_of_pw_lt_same_mem {xs ys : List Nat}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·))
    (hmem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases (hmem y).mpr (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => cases (hmem x).mp (by simp)
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      have hxy : x = y := by
        have hx_in : x ∈ y :: ys := (hmem x).mp (by simp)
        have hy_in : y ∈ x :: xs := (hmem y).mpr (by simp)
        simp only [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx_in
        · rfl
        · rcases hy_in with rfl | hy_in
          · rfl
          · have h1 := hy.1 x hx_in
            have h2 := hx.1 y hy_in
            omega
      subst hxy
      congr 1
      apply ih hx.2 hy.2
      intro z
      have hz := hmem z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzs
        have hne : z ≠ x := Nat.ne_of_gt (hx.1 z hzs)
        exact (hz.mp (Or.inr hzs)).resolve_left hne
      · intro hzs
        have hne : z ≠ x := Nat.ne_of_gt (hy.1 z hzs)
        exact (hz.mpr (Or.inr hzs)).resolve_left hne

private theorem mem_allDiffs {xs : List Nat} (hnd : xs.Nodup) (d : Nat) :
    d ∈ allDiffs xs → ∃ a ∈ xs, ∃ b ∈ xs, a ≠ b ∧ d = cdiff a b := by
  induction xs with
  | nil => simp [allDiffs]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [allDiffs]
    have hfold : ∀ (acc : List Nat) (ys : List Nat),
        d ∈ ys.foldl (fun a y => insertSorted (cdiff x y) a) acc →
        d ∈ acc ∨ ∃ y ∈ ys, d = cdiff x y := by
      intro acc ys
      induction ys generalizing acc with
      | nil => intro h; exact Or.inl h
      | cons y ys ihy =>
        intro h
        rcases ihy _ h with h1 | ⟨w, hw, rfl⟩
        · rcases (mem_insertSorted _ _ _).mp h1 with rfl | h2
          · exact Or.inr ⟨y, by simp, rfl⟩
          · exact Or.inl h2
        · exact Or.inr ⟨w, by simp [hw], rfl⟩
    intro h
    rcases hfold _ _ h with h1 | ⟨y, hy, rfl⟩
    · obtain ⟨a, ha, b, hb, hab, rfl⟩ := ih hnd.2 h1
      exact ⟨a, by simp [ha], b, by simp [hb], hab, rfl⟩
    · exact ⟨x, by simp, y, by simp [hy], fun heq => hnd.1 (heq ▸ hy), rfl⟩

private theorem mem_buildForbAux {tris : List Tri} {xs : List Nat} (hnd : xs.Nodup) {t : Tri} :
    t ∈ buildForbAux tris xs →
    ∃ a ∈ xs, ∃ b ∈ xs, ∃ c ∈ xs, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ t = canonTri a b c ∧ t ∉ tris := by
  induction xs with
  | nil => simp [buildForbAux]
  | cons a xs ih =>
    rw [List.nodup_cons] at hnd
    intro ht
    unfold buildForbAux at ht
    rcases List.mem_append.mp ht with hgo | hrest
    · have hgo_lem : ∀ (ys : List Nat), ys.Nodup → (∀ y ∈ ys, y ≠ a) →
          t ∈ buildForbAux.go2 tris a ys →
          ∃ b ∈ ys, ∃ c ∈ ys, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ t = canonTri a b c ∧ t ∉ tris := by
        intro ys hynd hya
        induction ys with
        | nil => simp [buildForbAux.go2]
        | cons b ys ihy =>
          rw [List.nodup_cons] at hynd
          intro h
          unfold buildForbAux.go2 at h
          rcases List.mem_append.mp h with hcur | hys
          · have hfold : ∀ (acc : List Tri) (zs : List Nat),
                t ∈ zs.foldl (fun acc c => let tr := canonTri a b c; if tris.contains tr then acc else tr :: acc) acc →
                t ∈ acc ∨ ∃ c ∈ zs, t = canonTri a b c ∧ t ∉ tris := by
              intro acc zs
              induction zs generalizing acc with
              | nil => intro h'; exact Or.inl h'
              | cons z zs ihz =>
                intro h'
                rcases ihz _ h' with h1 | ⟨w, hw, hw1, hw2⟩
                · dsimp only at h1
                  split_ifs at h1 with hc
                  · exact Or.inl h1
                  · simp only [List.mem_cons] at h1
                    rcases h1 with rfl | h2
                    · exact Or.inr ⟨z, by simp, rfl, fun hm => hc (List.contains_iff_mem.mpr hm)⟩
                    · exact Or.inl h2
                · exact Or.inr ⟨w, by simp [hw], hw1, hw2⟩
            rcases hfold [] ys hcur with hnil | ⟨c, hc, hct, hnot⟩
            · simp at hnil
            · exact ⟨b, by simp, c, by simp [hc], (hya b (by simp)).symm,
                fun heq => hynd.1 (heq ▸ hc), (hya c (by simp [hc])).symm, hct, hnot⟩
          · obtain ⟨b', hb', c', hc', hab, hbc, hac, hct, hnot⟩ :=
              ihy hynd.2 (fun y hy => hya y (by simp [hy])) hys
            exact ⟨b', by simp [hb'], c', by simp [hc'], hab, hbc, hac, hct, hnot⟩
      obtain ⟨b, hb, c, hc, hab, hbc, hac, hct, hnot⟩ :=
        hgo_lem xs hnd.2 (fun y hy heq => hnd.1 (heq ▸ hy)) hgo
      exact ⟨a, by simp, b, by simp [hb], c, by simp [hc], hab, hbc, hac, hct, hnot⟩
    · obtain ⟨a', ha', b', hb', c', hc', hab, hbc, hac, hct, hnot⟩ := ih hnd.2 hrest
      exact ⟨a', by simp [ha'], b', by simp [hb'], c', by simp [hc'], hab, hbc, hac, hct, hnot⟩

private theorem mem_nonAncDiffs {ancI : List (Nat × Nat)} {xs : List Nat} {d : Nat} :
    d ∈ nonAncDiffs ancI xs →
    ∃ u ∈ xs, ∃ v ∈ xs, (u, v) ∉ ancI ∧ d = cdiff u v ∧
      (xs.Pairwise (· < ·) → u < v) := by
  induction xs with
  | nil => simp [nonAncDiffs]
  | cons u rest ih =>
    intro h
    unfold nonAncDiffs at h
    rcases (mem_unionSorted _ _ _).mp h with hcur | hrest
    · have hfold : ∀ (acc : List Nat) (ys : List Nat),
          d ∈ ys.foldl (fun acc v => if ancI.contains (u, v) then acc else insertSorted (cdiff u v) acc) acc →
          d ∈ acc ∨ ∃ v ∈ ys, (u, v) ∉ ancI ∧ d = cdiff u v := by
        intro acc ys
        induction ys generalizing acc with
        | nil => intro h'; exact Or.inl h'
        | cons v ys ihy =>
          intro h'
          rcases ihy _ h' with h1 | ⟨w, hw, hwn, hwd⟩
          · dsimp only at h1
            split_ifs at h1 with hc
            · exact Or.inl h1
            · rcases (mem_insertSorted _ _ _).mp h1 with rfl | h2
              · exact Or.inr ⟨v, by simp, fun hm => hc (List.contains_iff_mem.mpr hm), rfl⟩
              · exact Or.inl h2
          · exact Or.inr ⟨w, by simp [hw], hwn, hwd⟩
      rcases hfold [] rest hcur with hnil | ⟨v, hv, hvn, hvd⟩
      · simp at hnil
      · exact ⟨u, by simp, v, by simp [hv], hvn, hvd, fun hpw => (List.pairwise_cons.mp hpw).1 v hv⟩
    · obtain ⟨a, ha, b, hb, hnot, hdeq, hlt⟩ := ih hrest
      exact ⟨a, by simp [ha], b, by simp [hb], hnot, hdeq, fun hpw => hlt (List.pairwise_cons.mp hpw).2⟩

private theorem mem_shiftAdd (u : Nat) (xs : List Nat) (y : Nat) :
    y ∈ shiftAdd u xs ↔ ∃ w ∈ xs, (u + w) % 546 = y := by
  unfold shiftAdd
  rw [mem_sortUnique, List.mem_map]

private theorem zmod_cast_val {v : Nat} (hv : v < 546) : ((v : ZMod 546)).val = v := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv]

private theorem zmod_cast_eq_iff {a b : Nat} (ha : a < 546) (hb : b < 546) :
    ((a : ZMod 546) = (b : ZMod 546)) ↔ a = b := by
  constructor
  · intro h; have := congrArg ZMod.val h; rwa [zmod_cast_val ha, zmod_cast_val hb] at this
  · intro h; rw [h]

private theorem length_le_card_of_nodup_subset {xs : List Nat} {Y : Finset (ZMod 546)}
    (hnd : xs.Nodup) (hlt : ∀ v ∈ xs, v < 546)
    (hsub : ∀ v ∈ xs, (v : ZMod 546) ∈ Y) : xs.length ≤ Y.card := by
  let fcast : Nat → ZMod 546 := Nat.cast
  have hzs_nd : (xs.map fcast).Nodup := by
    rw [List.nodup_map_iff_inj_on hnd]
    intro a ha b hb heq
    exact (zmod_cast_eq_iff (hlt a ha) (hlt b hb)).mp heq
  have hsubF : (xs.map fcast).toFinset ⊆ Y := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact hsub v hv
  have hcard := card_le_card hsubF
  rw [List.toFinset_card_of_nodup hzs_nd, List.length_map] at hcard
  exact hcard

private theorem anc_complete_sound {tri : Tri} {anc : List (Nat × Nat)}
    (hcert : checkAncComplete tri anc = true)
    {u v : ZMod 546} (hu0 : u ≠ 0) (_hv0 : v ≠ 0) (hlt : u.val < v.val)
    (hct : canonTri 0 u.val v.val = tri) : (u.val, v.val) ∈ anc := by
  rcases tri with ⟨a, b, c⟩
  have hu_pos : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hu0)
  have hv_lt : v.val < 546 := v.val_lt
  have hu_lt : u.val < 546 := u.val_lt
  have hru : cdiff 0 u.val = rep546 u.val := by
    unfold cdiff; rw [rep546_eq, rep546_eq]; simp
  have hrv : cdiff 0 v.val = rep546 v.val := by
    unfold cdiff; rw [rep546_eq, rep546_eq]; simp
  have mem_cand : ∀ w : Nat, w < 546 → (rep546 w = a ∨ rep546 w = b ∨ rep546 w = c) →
      w ∈ ([a, 546 - a, b, 546 - b, c, 546 - c] : List Nat) := by
    intro w hw hrep
    rw [rep546_eq, Nat.mod_eq_of_lt hw] at hrep
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hsort_mem : ∀ x y z : Nat, sort3 x y z = (a, b, c) →
      (x = a ∨ x = b ∨ x = c) ∧ (z = a ∨ z = b ∨ z = c) := by
    intro x y z hs
    rcases sort3_cases x y z with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;>
    · rw [h] at hs; rcases Prod.mk.inj hs with ⟨rfl, hs'⟩; rcases Prod.mk.inj hs' with ⟨rfl, rfl⟩; simp
  have hsm := hsort_mem (rep546 u.val) (cdiff u.val v.val) (rep546 v.val) (by
    rw [← hct]; unfold canonTri; rw [hru, hrv])
  have hu_cand := mem_cand u.val hu_lt hsm.1
  have hv_cand := mem_cand v.val hv_lt hsm.2
  have h1 := List.all_eq_true.mp hcert u.val hu_cand
  have h2 := List.all_eq_true.mp h1 v.val hv_cand
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h2
  rcases h2 with hfail | hin
  · exfalso
    have htrue : (0 < u.val && u.val < v.val && v.val < 546 && (canonTri 0 u.val v.val == (a, b, c))) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨hu_pos, hlt⟩, hv_lt⟩, hct⟩
    rw [htrue] at hfail
    exact Bool.noConfusion hfail
  · exact hin

/-- Soundness of `propClause`, `propList`, `propLoop`, `isUnsat`, and `checkUnsatWith`. -/
private def Agrees (g : Nat → Bool) (s0 s1 : List Nat) : Prop :=
  (∀ d ∈ s0, g d = false) ∧ (∀ d ∈ s1, g d = true)

private def SatClauses (g : Nat → Bool) (col : Bool) (cs : List Tri) : Prop :=
  ∀ c ∈ cs, ¬ (g c.1 = col ∧ g c.2.1 = col ∧ g c.2.2 = col)

private theorem propClause_sound {g : Nat → Bool} {col : Bool} {c : Tri} {s0 s1 : List Nat}
    (hA : Agrees g s0 s1) (hC : ¬ (g c.1 = col ∧ g c.2.1 = col ∧ g c.2.2 = col)) :
    ∃ p, propClause col c s0 s1 = some p ∧ Agrees g p.1 p.2 := by
  rcases c with ⟨a, b, d⟩
  dsimp only at hC
  cases col
  · -- col = false
    have hcur : ∀ x, s0.contains x = true → g x = false := fun x hx => hA.1 x (List.contains_iff_mem.mp hx)
    have hforce : ∀ x y z, g x = false → g y = false →
        (¬ (g x = false ∧ g y = false ∧ g z = false)) → g z = true := by
      intro x y z hx hy hnot; cases hz : g z <;> simp_all
    have hpush : ∀ z, g z = true → Agrees g s0 (z :: s1) := fun z hgz =>
      ⟨hA.1, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hgz
        · exact hA.2 x hx⟩
    unfold propClause
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ha : s0.contains a <;> cases hb : s0.contains b <;> cases hd : s0.contains d
    · exact ⟨(s0, s1), by simp, hA⟩
    · exact ⟨(s0, s1), by simp, hA⟩
    · exact ⟨(s0, s1), by simp, hA⟩
    · cases hmem : s1.contains a
      · exact ⟨(s0, a :: s1), by simp, hpush a (hforce b d a (hcur b hb) (hcur d hd) (fun ⟨h1, h2, h3⟩ => hC ⟨h3, h1, h2⟩))⟩
      · exact ⟨(s0, s1), by simp, hA⟩
    · exact ⟨(s0, s1), by simp, hA⟩
    · cases hmem : s1.contains b
      · exact ⟨(s0, b :: s1), by simp, hpush b (hforce a d b (hcur a ha) (hcur d hd) (fun ⟨h1, h2, h3⟩ => hC ⟨h1, h3, h2⟩))⟩
      · exact ⟨(s0, s1), by simp, hA⟩
    · cases hmem : s1.contains d
      · exact ⟨(s0, d :: s1), by simp, hpush d (hforce a b d (hcur a ha) (hcur b hb) hC)⟩
      · exact ⟨(s0, s1), by simp, hA⟩
    · exact (hC ⟨hcur a ha, hcur b hb, hcur d hd⟩).elim
  · -- col = true
    have hcur : ∀ x, s1.contains x = true → g x = true := fun x hx => hA.2 x (List.contains_iff_mem.mp hx)
    have hforce : ∀ x y z, g x = true → g y = true →
        (¬ (g x = true ∧ g y = true ∧ g z = true)) → g z = false := by
      intro x y z hx hy hnot; cases hz : g z <;> simp_all
    have hpush : ∀ z, g z = false → Agrees g (z :: s0) s1 := fun z hgz =>
      ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hgz
        · exact hA.1 x hx, hA.2⟩
    unfold propClause
    simp only [↓reduceIte]
    cases ha : s1.contains a <;> cases hb : s1.contains b <;> cases hd : s1.contains d
    · exact ⟨(s0, s1), by simp, hA⟩
    · exact ⟨(s0, s1), by simp, hA⟩
    · exact ⟨(s0, s1), by simp, hA⟩
    · cases hmem : s0.contains a
      · exact ⟨(a :: s0, s1), by simp, hpush a (hforce b d a (hcur b hb) (hcur d hd) (fun ⟨h1, h2, h3⟩ => hC ⟨h3, h1, h2⟩))⟩
      · exact ⟨(s0, s1), by simp, hA⟩
    · exact ⟨(s0, s1), by simp, hA⟩
    · cases hmem : s0.contains b
      · exact ⟨(b :: s0, s1), by simp, hpush b (hforce a d b (hcur a ha) (hcur d hd) (fun ⟨h1, h2, h3⟩ => hC ⟨h1, h3, h2⟩))⟩
      · exact ⟨(s0, s1), by simp, hA⟩
    · cases hmem : s0.contains d
      · exact ⟨(d :: s0, s1), by simp, hpush d (hforce a b d (hcur a ha) (hcur b hb) hC)⟩
      · exact ⟨(s0, s1), by simp, hA⟩
    · exact (hC ⟨hcur a ha, hcur b hb, hcur d hd⟩).elim

private theorem propList_sound {g : Nat → Bool} {col : Bool} {cs : List Tri} {s0 s1 : List Nat}
    (hA : Agrees g s0 s1) (hS : SatClauses g col cs) :
    ∃ p, propList col cs s0 s1 = some p ∧ Agrees g p.1 p.2 := by
  induction cs generalizing s0 s1 with
  | nil => exact ⟨(s0, s1), rfl, hA⟩
  | cons c cs ih =>
    obtain ⟨⟨a0, a1⟩, hp, hA'⟩ := propClause_sound hA (hS c (by simp))
    unfold propList
    rw [hp]
    exact ih hA' (fun c' hc' => hS c' (by simp [hc']))

private theorem hasOverlap_false_of_agrees {g : Nat → Bool} {s0 s1 : List Nat}
    (hA : Agrees g s0 s1) : hasOverlap s0 s1 = false := by
  by_contra h
  have ht : hasOverlap s0 s1 = true := by cases hv : hasOverlap s0 s1 <;> simp_all
  obtain ⟨d, hd0, hd1⟩ := List.any_eq_true.mp ht
  have h0 := hA.1 d hd0
  have h1 := hA.2 d (List.contains_iff_mem.mp hd1)
  rw [h0] at h1
  exact Bool.noConfusion h1

private theorem propLoop_sound {g : Nat → Bool} {c0 c1 : List Tri}
    (hS0 : SatClauses g false c0) (hS1 : SatClauses g true c1) :
    ∀ k s0 s1, Agrees g s0 s1 →
      ∃ p, propLoop k c0 c1 s0 s1 = some p ∧ Agrees g p.1 p.2 := by
  intro k
  induction k with
  | zero =>
    intro s0 s1 hA
    unfold propLoop
    rw [hasOverlap_false_of_agrees hA]
    exact ⟨(s0, s1), rfl, hA⟩
  | succ k ih =>
    intro s0 s1 hA
    unfold propLoop
    rw [hasOverlap_false_of_agrees hA]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨a0, a1⟩, hp0, hAa⟩ := propList_sound hA hS0
    rw [hp0]; dsimp only
    obtain ⟨⟨b0, b1⟩, hp1, hAb⟩ := propList_sound hAa hS1
    rw [hp1]; dsimp only
    rw [hasOverlap_false_of_agrees hAb]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · exact ⟨(b0, b1), rfl, hAb⟩
    · exact ih b0 b1 hAb

private theorem isUnsat_sound {g : Nat → Bool} {c0 c1 : List Tri} {free : List Nat}
    (hS0 : SatClauses g false c0) (hS1 : SatClauses g true c1) :
    ∀ depth s0 s1, Agrees g s0 s1 → isUnsat depth c0 c1 free s0 s1 = true → False := by
  intro depth
  induction depth with
  | zero =>
    intro s0 s1 hA hu
    unfold isUnsat at hu
    obtain ⟨⟨s0', s1'⟩, hp, _⟩ := propLoop_sound hS0 hS1 6 s0 s1 hA
    rw [hp] at hu
    exact Bool.noConfusion hu
  | succ depth ih =>
    intro s0 s1 hA hu
    unfold isUnsat at hu
    obtain ⟨⟨s0', s1'⟩, hp, hA'⟩ := propLoop_sound hS0 hS1 6 s0 s1 hA
    rw [hp] at hu
    dsimp only at hu
    cases hff : findFree s0' s1' free with
    | none => rw [hff] at hu; exact Bool.noConfusion hu
    | some u =>
      rw [hff] at hu
      simp only [Bool.and_eq_true] at hu
      cases hgu : g u
      · apply ih (u :: s0') s1' ⟨?_, hA'.2⟩ hu.1
        intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hgu
        · exact hA'.1 d hd
      · apply ih s0' (u :: s1') ⟨hA'.1, ?_⟩ hu.2
        intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hgu
        · exact hA'.2 d hd

private def IsClique (f : ZMod 546 → Fin 6) (A : Finset (Fin 6)) (X : Finset (ZMod 546)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) ∈ A

private theorem f_eq_of_rep546 {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    {x y : ZMod 546} (hx : x ≠ 0) (hy : y ≠ 0) (h : rep546 x.val = rep546 y.val) : f x = f y := by
  have hxlt := x.val_lt
  have hylt := y.val_lt
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hx)
  have hypos : 0 < y.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hy)
  rw [rep546_eq, rep546_eq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] at h
  have hcases : x = y ∨ x = -y := by
    have hval : x.val = y.val ∨ x.val + y.val = 546 := by omega
    rcases hval with h1 | h2
    · exact Or.inl (ZMod.val_injective 546 h1)
    · right
      apply ZMod.val_injective 546
      rw [ZMod.neg_val]; simp [hy]; omega
  rcases hcases with rfl | rfl
  · rfl
  · exact hsym y hy

private theorem rep546_cast_self {d : Nat} (hd : d ≤ 273) : rep546 ((d : ZMod 546)).val = d := by
  rw [zmod_cast_val (by omega), rep546_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem cdiff_le_273 (a b : Nat) : cdiff a b ≤ 273 := by
  unfold cdiff; rw [rep546_eq]
  have h := Nat.mod_lt (b + 546 - a) (by decide : 0 < 546)
  omega

private theorem cdiff_pos_of_ne {a b : Nat} (ha : a < 546) (hb : b < 546) (hab : a ≠ b) :
    0 < cdiff a b := by
  have h1 : cdiff a b = rep546 (((b : ZMod 546) - (a : ZMod 546)).val) := by
    rw [← cdiff_val, zmod_cast_val ha, zmod_cast_val hb]
  rw [h1, rep546_eq]
  have hne : (b : ZMod 546) - (a : ZMod 546) ≠ 0 :=
    sub_ne_zero.mpr (fun heq => hab ((zmod_cast_eq_iff hb ha).mp heq).symm)
  have hpos : 0 < ((b : ZMod 546) - (a : ZMod 546)).val :=
    Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hne)
  have hlt := ((b : ZMod 546) - (a : ZMod 546)).val_lt
  rw [Nat.mod_eq_of_lt hlt]; omega

private theorem checkUnsatWith_sound {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    {trisI trisJ : List Tri} {banI banJ f0 f1 xs : List Nat} {Y : Finset (ZMod 546)}
    (hY : IsClique f {ci, cj} Y)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    (htriI : ∀ a b c : ZMod 546, a ≠ b → b ≠ c → a ≠ c →
      f (b - a) = ci → f (c - b) = ci → f (c - a) = ci → canonTri a.val b.val c.val ∈ trisI)
    (htriJ : ∀ a b c : ZMod 546, a ≠ b → b ≠ c → a ≠ c →
      f (b - a) = cj → f (c - b) = cj → f (c - a) = cj → canonTri a.val b.val c.val ∈ trisJ)
    (hbanI : ∀ d ∈ banI, ∀ x : ZMod 546, rep546 x.val = d → f x ≠ ci)
    (hbanJ : ∀ d ∈ banJ, ∀ x : ZMod 546, rep546 x.val = d → f x ≠ cj)
    (hf0 : ∀ d ∈ f0, ∀ x : ZMod 546, rep546 x.val = d → f x = ci)
    (hf1 : ∀ d ∈ f1, ∀ x : ZMod 546, rep546 x.val = d → f x = cj)
    (hxs_lt : ∀ v ∈ xs, v < 546)
    (hxs_nd : xs.Nodup)
    (hxs_sub : ∀ v ∈ xs, (v : ZMod 546) ∈ Y)
    (hcert : checkUnsatWith trisI trisJ banI banJ f0 f1 xs = true) : False := by
  let g (d : Nat) : Bool := decide (f (d : ZMod 546) = cj)
  have hdiff_col : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b →
      f ((cdiff a b : ZMod 546)) = ci ∨ f ((cdiff a b : ZMod 546)) = cj := by
    intro a ha b hb hab
    have ha' := hxs_lt a ha; have hb' := hxs_lt b hb
    have hneZ : (a : ZMod 546) ≠ (b : ZMod 546) := fun h => hab ((zmod_cast_eq_iff ha' hb').mp h)
    have hmem := hY (a : ZMod 546) (hxs_sub a ha) (b : ZMod 546) (hxs_sub b hb) hneZ
    have hd_pos := cdiff_pos_of_ne ha' hb' hab
    have hd_le := cdiff_le_273 a b
    have hd0 : (cdiff a b : ZMod 546) ≠ 0 := by
      intro h; have := congrArg ZMod.val h; rw [zmod_cast_val (by omega)] at this; simp at this; omega
    have hrep : rep546 ((cdiff a b : ZMod 546)).val = rep546 (((b : ZMod 546) - (a : ZMod 546)).val) := by
      rw [rep546_cast_self hd_le, ← cdiff_val, zmod_cast_val ha', zmod_cast_val hb']
    rw [f_eq_of_rep546 hsym hd0 (sub_ne_zero.mpr hneZ.symm) hrep]
    simpa [mem_insert, mem_singleton] using hmem
  have hds_col : ∀ d ∈ allDiffs xs, f (d : ZMod 546) = ci ∨ f (d : ZMod 546) = cj := by
    intro d hd
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_allDiffs hxs_nd d hd
    exact hdiff_col a ha b hb hab
  have hds_le : ∀ d ∈ allDiffs xs, d ≤ 273 := by
    intro d hd
    obtain ⟨a, _, b, _, _, rfl⟩ := mem_allDiffs hxs_nd d hd
    exact cdiff_le_273 a b
  let ds := allDiffs xs
  let s0 := ds.filter (fun d => banJ.contains d || f0.contains d)
  let s1 := ds.filter (fun d => banI.contains d || f1.contains d)
  have hA : Agrees g s0 s1 := by
    constructor
    · intro d hd
      have hd' := List.mem_filter.mp hd
      have hrep := rep546_cast_self (hds_le d hd'.1)
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hd'
      have hnej : f (d : ZMod 546) ≠ cj := by
        rcases hd'.2 with hbj | h0
        · exact hbanJ d hbj (d : ZMod 546) hrep
        · rw [hf0 d h0 (d : ZMod 546) hrep]; exact hne
      simp [g, hnej]
    · intro d hd
      have hd' := List.mem_filter.mp hd
      have hrep := rep546_cast_self (hds_le d hd'.1)
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hd'
      have hfj : f (d : ZMod 546) = cj := by
        rcases hd'.2 with hbi | h1
        · exact (hds_col d hd'.1).resolve_left (hbanI d hbi (d : ZMod 546) hrep)
        · exact hf1 d h1 (d : ZMod 546) hrep
      simp [g, hfj]
  have hS0 : SatClauses g false (buildForbAux trisI xs) := by
    intro t ht
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl, hnot⟩ := mem_buildForbAux hxs_nd ht
    rintro ⟨hg1, hg2, hg3⟩
    have ha' := hxs_lt a ha; have hb' := hxs_lt b hb; have hc' := hxs_lt c hc
    have hgall : g (cdiff a b) = false ∧ g (cdiff b c) = false ∧ g (cdiff a c) = false := by
      unfold canonTri at hg1 hg2 hg3
      rcases sort3_cases (cdiff a b) (cdiff b c) (cdiff a c) with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;>
      · rw [hs] at hg1 hg2 hg3; exact ⟨by assumption, by assumption, by assumption⟩
    have hgab := hgall.1; have hgbc := hgall.2.1; have hgac := hgall.2.2
    have edgeI : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → g (cdiff u v) = false →
        f ((v : ZMod 546) - (u : ZMod 546)) = ci := by
      intro u hu v hv huv hguv
      have hu' := hxs_lt u hu; have hv' := hxs_lt v hv
      have hnej : f (cdiff u v : ZMod 546) ≠ cj := by simpa [g] using hguv
      have hfi : f (cdiff u v : ZMod 546) = ci := (hdiff_col u hu v hv huv).resolve_right hnej
      have hd_pos := cdiff_pos_of_ne hu' hv' huv
      have hd_le := cdiff_le_273 u v
      have hd0 : (cdiff u v : ZMod 546) ≠ 0 := by
        intro h; have := congrArg ZMod.val h; rw [zmod_cast_val (by omega)] at this; simp at this; omega
      have hneZ : (u : ZMod 546) ≠ (v : ZMod 546) := fun h => huv ((zmod_cast_eq_iff hu' hv').mp h)
      have hrep : rep546 ((cdiff u v : ZMod 546)).val = rep546 (((v : ZMod 546) - (u : ZMod 546)).val) := by
        rw [rep546_cast_self hd_le, ← cdiff_val, zmod_cast_val hu', zmod_cast_val hv']
      exact (f_eq_of_rep546 hsym hd0 (sub_ne_zero.mpr hneZ.symm) hrep).symm.trans hfi
    have habZ : (a : ZMod 546) ≠ (b : ZMod 546) := fun h => hab ((zmod_cast_eq_iff ha' hb').mp h)
    have hbcZ : (b : ZMod 546) ≠ (c : ZMod 546) := fun h => hbc ((zmod_cast_eq_iff hb' hc').mp h)
    have hacZ : (a : ZMod 546) ≠ (c : ZMod 546) := fun h => hac ((zmod_cast_eq_iff ha' hc').mp h)
    have hin := htriI (a : ZMod 546) (b : ZMod 546) (c : ZMod 546) habZ hbcZ hacZ
      (edgeI a ha b hb hab hgab) (edgeI b hb c hc hbc hgbc) (edgeI a ha c hc hac hgac)
    rw [zmod_cast_val ha', zmod_cast_val hb', zmod_cast_val hc'] at hin
    exact hnot hin
  have hS1 : SatClauses g true (buildForbAux trisJ xs) := by
    intro t ht
    obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, rfl, hnot⟩ := mem_buildForbAux hxs_nd ht
    rintro ⟨hg1, hg2, hg3⟩
    have ha' := hxs_lt a ha; have hb' := hxs_lt b hb; have hc' := hxs_lt c hc
    have hgall : g (cdiff a b) = true ∧ g (cdiff b c) = true ∧ g (cdiff a c) = true := by
      unfold canonTri at hg1 hg2 hg3
      rcases sort3_cases (cdiff a b) (cdiff b c) (cdiff a c) with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;>
      · rw [hs] at hg1 hg2 hg3; exact ⟨by assumption, by assumption, by assumption⟩
    have hgab := hgall.1; have hgbc := hgall.2.1; have hgac := hgall.2.2
    have edgeJ : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → g (cdiff u v) = true →
        f ((v : ZMod 546) - (u : ZMod 546)) = cj := by
      intro u hu v hv huv hguv
      have hu' := hxs_lt u hu; have hv' := hxs_lt v hv
      have hfj : f (cdiff u v : ZMod 546) = cj := by simpa [g] using hguv
      have hd_pos := cdiff_pos_of_ne hu' hv' huv
      have hd_le := cdiff_le_273 u v
      have hd0 : (cdiff u v : ZMod 546) ≠ 0 := by
        intro h; have := congrArg ZMod.val h; rw [zmod_cast_val (by omega)] at this; simp at this; omega
      have hneZ : (u : ZMod 546) ≠ (v : ZMod 546) := fun h => huv ((zmod_cast_eq_iff hu' hv').mp h)
      have hrep : rep546 ((cdiff u v : ZMod 546)).val = rep546 (((v : ZMod 546) - (u : ZMod 546)).val) := by
        rw [rep546_cast_self hd_le, ← cdiff_val, zmod_cast_val hu', zmod_cast_val hv']
      exact (f_eq_of_rep546 hsym hd0 (sub_ne_zero.mpr hneZ.symm) hrep).symm.trans hfj
    have habZ : (a : ZMod 546) ≠ (b : ZMod 546) := fun h => hab ((zmod_cast_eq_iff ha' hb').mp h)
    have hbcZ : (b : ZMod 546) ≠ (c : ZMod 546) := fun h => hbc ((zmod_cast_eq_iff hb' hc').mp h)
    have hacZ : (a : ZMod 546) ≠ (c : ZMod 546) := fun h => hac ((zmod_cast_eq_iff ha' hc').mp h)
    have hin := htriJ (a : ZMod 546) (b : ZMod 546) (c : ZMod 546) habZ hbcZ hacZ
      (edgeJ a ha b hb hab hgab) (edgeJ b hb c hc hbc hgbc) (edgeJ a ha c hc hac hgac)
    rw [zmod_cast_val ha', zmod_cast_val hb', zmod_cast_val hc'] at hin
    exact hnot hin
  unfold checkUnsatWith at hcert
  dsimp only at hcert
  rw [hasOverlap_false_of_agrees hA] at hcert
  simp only [Bool.false_eq_true, ↓reduceIte] at hcert
  exact isUnsat_sound hS0 hS1 4 s0 s1 hA hcert


/-! ## Section 4: Clique engine, local degree split, coset closure, and 5-colour DP -/

private theorem isClique_translate {f : ZMod 546 → Fin 6} {A : Finset (Fin 6)}
    {X : Finset (ZMod 546)} (hX : IsClique f A X) (t : ZMod 546) :
    IsClique f A (X.image (· - t)) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  have hxy : x ≠ y := fun h => hab (by rw [h])
  simpa [sub_sub_sub_cancel_right] using hX x hx y hy hxy

private theorem card_translate (X : Finset (ZMod 546)) (t : ZMod 546) :
    (X.image (· - t)).card = X.card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

private theorem clique_cover_step {f : ZMod 546 → Fin 6} {A : Finset (Fin 6)}
    {X : Finset (ZMod 546)} (hX : IsClique f A X) (b : Fin 6 → Nat)
    (hdeg : ∀ x ∈ X, ∀ col ∈ A,
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤ b col) :
    X.card ≤ 1 + ∑ col ∈ A, b col := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · let Y := X.erase x
    have hYcard : Y.card + 1 = X.card := by
      rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x, hx⟩; omega
    have hpart : Y.card = ∑ col ∈ A, (Y.filter fun y => f (y - x) = col).card := by
      rw [← card_biUnion]
      · apply congrArg Finset.card; ext y
        simp only [mem_biUnion, mem_filter, Y, mem_erase]
        constructor
        · intro hy; exact ⟨f (y - x), hX x hx y hy.2 hy.1.symm, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun y hy₁ hy₂ =>
          hne ((mem_filter.mp hy₁).2.symm.trans (mem_filter.mp hy₂).2)
    have hsum : ∑ col ∈ A, (Y.filter fun y => f (y - x) = col).card ≤ ∑ col ∈ A, b col := by
      apply sum_le_sum; intro col hcol
      have heq : Y.filter (fun y => f (y - x) = col) = X.filter (fun y => y ≠ x ∧ f (y - x) = col) := by
        ext y; simp [Y, and_assoc, and_left_comm]
      rw [heq]; exact hdeg x hx col hcol
    omega

private theorem handshake_even {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    (X : Finset (ZMod 546)) (col : Fin 6) :
    (∑ x ∈ X, (X.filter fun y => y ≠ x ∧ f (y - x) = col).card) % 2 = 0 := by
  classical
  let E := (X ×ˢ X).filter fun p => p.1 ≠ p.2 ∧ f (p.2 - p.1) = col
  have hE1 : E.card = ∑ x ∈ X, (X.filter fun y => y ≠ x ∧ f (y - x) = col).card := by
    simp only [E, Finset.card_filter, Finset.sum_product]
    apply sum_congr rfl; intro x _
    apply sum_congr rfl; intro y _
    by_cases h : x ≠ y ∧ f (y - x) = col
    · have h' : y ≠ x ∧ f (y - x) = col := ⟨h.1.symm, h.2⟩
      simp [h, h']
    · have h' : ¬ (y ≠ x ∧ f (y - x) = col) := fun h' => h ⟨h'.1.symm, h'.2⟩
      simp [h, h']
  let Elo := E.filter fun p => p.1.val < p.2.val
  let Ehi := E.filter fun p => p.2.val < p.1.val
  have hEsym : ∀ p ∈ E, (p.2, p.1) ∈ E := by
    intro p hp; have hp' := mem_filter.mp hp; have hmem := mem_product.mp hp'.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hmem.2, hmem.1⟩, hp'.2.1.symm, ?_⟩
    rw [show p.1 - p.2 = -(p.2 - p.1) by abel, hsym _ (sub_ne_zero.mpr hp'.2.1.symm)]
    exact hp'.2.2
  have hun : Elo ∪ Ehi = E := by
    ext p; simp only [mem_union, mem_filter, Elo, Ehi]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1.val ≠ p.2.val := fun h => (mem_filter.mp hp).2.1 (ZMod.val_injective 546 h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, h⟩
  have hdisj : Disjoint Elo Ehi := by
    rw [disjoint_left]; intro p h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have heq : Ehi.card = Elo.card := by
    have himg : Elo.image (fun p => (p.2, p.1)) = Ehi := by
      ext p; simp only [mem_image, mem_filter, Elo, Ehi]
      constructor
      · rintro ⟨q, ⟨hq, hlt⟩, rfl⟩; exact ⟨hEsym q hq, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨(p.2, p.1), ⟨hEsym p hp, hlt⟩, rfl⟩
    rw [← himg, card_image_of_injective _ (fun p q h => by cases p; cases q; simp_all)]
  have hcard : E.card = Elo.card + Ehi.card := by rw [← hun, card_union_of_disjoint hdisj]
  omega

private theorem handshake_drop {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    {A : Finset (Fin 6)} {X : Finset (ZMod 546)} (hX : IsClique f A X) (b : Fin 6 → Nat)
    (hdeg : ∀ x ∈ X, ∀ col ∈ A,
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤ b col)
    (hodd_tot : (1 + ∑ col ∈ A, b col) % 2 = 1)
    {col₀ : Fin 6} (hcol₀ : col₀ ∈ A) (hodd_b : b col₀ % 2 = 1) :
    X.card ≤ ∑ col ∈ A, b col := by
  classical
  have hle := clique_cover_step hX b hdeg
  by_contra hgt
  have hcard : X.card = 1 + ∑ col ∈ A, b col := by omega
  have hreg : ∀ x ∈ X, (X.filter fun y => y ≠ x ∧ f (y - x) = col₀).card = b col₀ := by
    intro x hx
    have hsum_eq : ∑ col ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col).card = ∑ col ∈ A, b col := by
      have hpart : (X.erase x).card = ∑ col ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col).card := by
        rw [← card_biUnion]
        · apply congrArg Finset.card; ext y
          simp only [mem_biUnion, mem_filter, mem_erase]
          constructor
          · intro hy; exact ⟨f (y - x), hX x hx y hy.2 hy.1.symm, hy.2, hy.1, rfl⟩
          · rintro ⟨_, _, hyX, hne, _⟩; exact ⟨hne, hyX⟩
        · intro c₁ _ c₂ _ hne
          exact Finset.disjoint_left.mpr fun y h1 h2 =>
            hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      rw [← hpart, card_erase_of_mem hx, hcard]; omega
    have hsplit_lhs := Finset.add_sum_erase A (fun col => (X.filter fun y => y ≠ x ∧ f (y - x) = col).card) hcol₀
    have hsplit_rhs := Finset.add_sum_erase A b hcol₀
    have h1 := hdeg x hx col₀ hcol₀
    have hrest : ∑ col ∈ A.erase col₀, (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤
        ∑ col ∈ A.erase col₀, b col :=
      sum_le_sum (fun col hcol => hdeg x hx col (mem_erase.mp hcol).2)
    omega
  have hev := handshake_even hsym X col₀
  rw [sum_congr rfl (fun x hx => hreg x hx), sum_const, smul_eq_mul, hcard] at hev
  have hmul_odd : ((1 + ∑ col ∈ A, b col) * b col₀) % 2 = 1 := by
    rw [Nat.mul_mod, hodd_tot, hodd_b]
  omega

private theorem B_empty {f : ZMod 546 → Fin 6} {X : Finset (ZMod 546)} (hX : IsClique f ∅ X) :
    X.card ≤ 1 := by
  simpa using clique_cover_step hX (fun _ => 0) (by intro x _ col hcol; simp at hcol)

private theorem B_clean1 {f : ZMod 546 → Fin 6} {a : Fin 6}
    (hno : ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
      ¬ (f (y - x) = a ∧ f (z - y) = a ∧ f (z - x) = a))
    {X : Finset (ZMod 546)} (hX : IsClique f {a} X) : X.card ≤ 2 := by
  have h := clique_cover_step hX (fun _ => 1) fun x hx col hcol => by
    rw [mem_singleton.mp hcol]
    refine B_empty (f := f) ?_
    intro u hu v hv huv
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have hfuv := mem_singleton.mp (hX u hu'.1 v hv'.1 huv)
    exact (hno x u v hu'.2.1.symm huv hv'.2.1.symm ⟨hu'.2.2, hfuv, hv'.2.2⟩).elim
  simpa using h

private theorem B_clean2 {f : ZMod 546 → Fin 6} {a b : Fin 6} (hab : a ≠ b)
    (hnoA : ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
      ¬ (f (y - x) = a ∧ f (z - y) = a ∧ f (z - x) = a))
    (hnoB : ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
      ¬ (f (y - x) = b ∧ f (z - y) = b ∧ f (z - x) = b))
    {X : Finset (ZMod 546)} (hX : IsClique f {a, b} X) : X.card ≤ 5 := by
  have h := clique_cover_step hX (fun _ => 2) fun x hx col hcol => by
    simp only [mem_insert, mem_singleton] at hcol
    rcases hcol with hcol | hcol
    · rw [hcol]
      refine B_clean1 hnoB ?_
      intro u hu v hv huv
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hmem := hX u hu'.1 v hv'.1 huv
      simp only [mem_insert, mem_singleton] at hmem
      exact mem_singleton.mpr (hmem.resolve_left fun ha =>
        hnoA x u v hu'.2.1.symm huv hv'.2.1.symm ⟨hu'.2.2, ha, hv'.2.2⟩)
    · rw [hcol]
      refine B_clean1 hnoA ?_
      intro u hu v hv huv
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hmem := hX u hu'.1 v hv'.1 huv
      simp only [mem_insert, mem_singleton] at hmem
      exact mem_singleton.mpr (hmem.resolve_right fun hb =>
        hnoB x u v hu'.2.1.symm huv hv'.2.1.symm ⟨hu'.2.2, hb, hv'.2.2⟩)
  have hcard : ({a, b} : Finset (Fin 6)).card = 2 := card_pair hab
  simpa [hcard] using h

private theorem noK4_sound {f : ZMod 546 → Fin 6} {col : Fin 6}
    {tris : List Tri} {anc : List (Nat × Nat)}
    (hcert : checkNoK4 tris anc = true)
    (htri : ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
      f (y - x) = col → f (z - y) = col → f (z - x) = col → canonTri x.val y.val z.val ∈ tris)
    (hanc : ∀ u v : ZMod 546, u ≠ 0 → v ≠ 0 → u.val < v.val →
      f u = col → f v = col → f (v - u) = col → (u.val, v.val) ∈ anc)
    {X : Finset (ZMod 546)} (hX : IsClique f {col} X) : X.card ≤ 3 := by
  classical
  by_contra hgt
  have hne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hne
  let Y := (X.image (· - x0)).erase 0
  have h0in : (0 : ZMod 546) ∈ X.image (· - x0) := mem_image.mpr ⟨x0, hx0, sub_self x0⟩
  have hYcard : Y.card ≥ 3 := by
    rw [card_erase_of_mem h0in, card_translate]; omega
  have hYcl : IsClique f {col} (X.image (· - x0)) := isClique_translate hX x0
  -- Pick 3 distinct elements of Y ordered by `.val`
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ :
      ∃ a ∈ Y, ∃ b ∈ Y, ∃ d ∈ Y, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < Y.card)
    have h1 : (Y.erase a).card ≥ 2 := by rw [card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (Y.erase a).card)
    have h2 : ((Y.erase a).erase b).card ≥ 1 := by rw [card_erase_of_mem hb]; omega
    obtain ⟨d, hd⟩ := card_pos.mp (by omega : 0 < ((Y.erase a).erase b).card)
    exact ⟨a, ha, b, (mem_erase.mp hb).2, d, (mem_erase.mp (mem_erase.mp hd).2).2,
      (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_erase.mp hd).2).1.symm, (mem_erase.mp hd).1.symm⟩
  -- Sort (a, b, d) by `.val` into (u, v, w) with u.val < v.val < w.val
  have hsort3 : ∀ p q r : ZMod 546, p ∈ Y → q ∈ Y → r ∈ Y → p ≠ q → p ≠ r → q ≠ r →
      ∃ u ∈ Y, ∃ v ∈ Y, ∃ w ∈ Y, u.val < v.val ∧ v.val < w.val := by
    intro p q r hp hq hr hpq hpr hqr
    have h1 : p.val ≠ q.val := fun h => hpq (ZMod.val_injective 546 h)
    have h2 : p.val ≠ r.val := fun h => hpr (ZMod.val_injective 546 h)
    have h3 : q.val ≠ r.val := fun h => hqr (ZMod.val_injective 546 h)
    rcases lt_or_gt_of_ne h1 with hpq' | hqp'
    · rcases lt_or_gt_of_ne h3 with hqr' | hrq'
      · exact ⟨p, hp, q, hq, r, hr, hpq', hqr'⟩
      · rcases lt_or_gt_of_ne h2 with hpr' | hrp'
        · exact ⟨p, hp, r, hr, q, hq, hpr', hrq'⟩
        · exact ⟨r, hr, p, hp, q, hq, hrp', hpq'⟩
    · rcases lt_or_gt_of_ne h2 with hpr' | hrp'
      · exact ⟨q, hq, p, hp, r, hr, hqp', hpr'⟩
      · rcases lt_or_gt_of_ne h3 with hqr' | hrq'
        · exact ⟨q, hq, r, hr, p, hp, hqr', hrp'⟩
        · exact ⟨r, hr, q, hq, p, hp, hrq', hqp'⟩
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw⟩ := hsort3 a b d ha hb hd hab had hbd
  have hu0 : u ≠ 0 := (mem_erase.mp hu).1
  have hv0 : v ≠ 0 := (mem_erase.mp hv).1
  have hw0 : w ≠ 0 := (mem_erase.mp hw).1
  have huM := (mem_erase.mp hu).2
  have hvM := (mem_erase.mp hv).2
  have hwM := (mem_erase.mp hw).2
  have huv_ne : u ≠ v := fun h => by rw [h] at huv; omega
  have hvw_ne : v ≠ w := fun h => by rw [h] at hvw; omega
  have huw_ne : u ≠ w := fun h => by rw [h] at huv; omega
  have hfu : f u = col := by simpa using mem_singleton.mp (hYcl 0 h0in u huM hu0.symm)
  have hfv : f v = col := by simpa using mem_singleton.mp (hYcl 0 h0in v hvM hv0.symm)
  have hfw : f w = col := by simpa using mem_singleton.mp (hYcl 0 h0in w hwM hw0.symm)
  have hfuv : f (v - u) = col := mem_singleton.mp (hYcl u huM v hvM huv_ne)
  have hfvw : f (w - v) = col := mem_singleton.mp (hYcl v hvM w hwM hvw_ne)
  have hfuw : f (w - u) = col := mem_singleton.mp (hYcl u huM w hwM huw_ne)
  have hanc_uv := hanc u v hu0 hv0 huv hfu hfv hfuv
  have hanc_vw := hanc v w hv0 hw0 hvw hfv hfw hfvw
  have hverts_mem : ∀ p ∈ anc, p.1 ∈ (anc.foldl (fun acc q =>
      let acc := if acc.contains q.1 then acc else q.1 :: acc
      if acc.contains q.2 then acc else q.2 :: acc) []) ∧
      p.2 ∈ (anc.foldl (fun acc q =>
      let acc := if acc.contains q.1 then acc else q.1 :: acc
      if acc.contains q.2 then acc else q.2 :: acc) []) := by
    have aux : ∀ (acc : List Nat) (l : List (Nat × Nat)) (x : Nat),
        (x ∈ acc ∨ ∃ q ∈ l, x = q.1 ∨ x = q.2) →
        x ∈ l.foldl (fun a q =>
          let a := if a.contains q.1 then a else q.1 :: a
          if a.contains q.2 then a else q.2 :: a) acc := by
      intro acc l x
      induction l generalizing acc with
      | nil => intro h; rcases h with h | ⟨_, h, _⟩; exact h; simp at h
      | cons q qs ih =>
        intro h
        apply ih
        have hstep : ∀ (a : List Nat) (z : Nat),
            (x ∈ a ∨ x = z) → x ∈ (if a.contains z then a else z :: a) := by
          intro a z hx
          split_ifs with hc
          · rcases hx with hx | rfl
            · exact hx
            · exact List.contains_iff_mem.mp hc
          · rcases hx with hx | rfl
            · exact List.mem_cons_of_mem _ hx
            · exact List.mem_cons_self
        rcases h with ha | ⟨r, hr, hrx⟩
        · left; exact hstep _ _ (Or.inl (hstep _ _ (Or.inl ha)))
        · simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · left
            rcases hrx with rfl | rfl
            · exact hstep _ _ (Or.inl (hstep _ _ (Or.inr rfl)))
            · exact hstep _ _ (Or.inr rfl)
          · exact Or.inr ⟨r, hr, hrx⟩
    intro p hp
    exact ⟨aux [] anc p.1 (Or.inr ⟨p, hp, Or.inl rfl⟩), aux [] anc p.2 (Or.inr ⟨p, hp, Or.inr rfl⟩)⟩
  have hu_in := (hverts_mem _ hanc_uv).1
  have hv_in := (hverts_mem _ hanc_uv).2
  have hw_in := (hverts_mem _ hanc_vw).2
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcert u.val hu_in) v.val hv_in) w.val hw_in
  have ht1 : canonTri 0 u.val v.val ∈ tris := htri 0 u v hu0.symm huv_ne hv0.symm (by simpa using hfu) hfuv (by simpa using hfv)
  have ht2 : canonTri 0 u.val w.val ∈ tris := htri 0 u w hu0.symm huw_ne hw0.symm (by simpa using hfu) hfuw (by simpa using hfw)
  have ht3 : canonTri 0 v.val w.val ∈ tris := htri 0 v w hv0.symm hvw_ne hw0.symm (by simpa using hfv) hfvw (by simpa using hfw)
  have ht4 : canonTri u.val v.val w.val ∈ tris := htri u v w huv_ne hvw_ne huw_ne hfuv hfvw hfuw
  simp [huv, hvw, ht1, ht2, ht3, ht4] at hcheck

private theorem cover_nbr_card_le {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    {col : Fin 6} {anc : List (Nat × Nat)} {cov : List Nat}
    (hcert : checkCover anc cov = true)
    (hanc : ∀ u v : ZMod 546, u ≠ 0 → v ≠ 0 → u.val < v.val →
      f u = col → f v = col → f (v - u) = col → (u.val, v.val) ∈ anc)
    {A : Finset (Fin 6)} {X : Finset (ZMod 546)} (hX : IsClique f A X) {x : ZMod 546} {m : Nat}
    (hbound : ∀ Y : Finset (ZMod 546), IsClique f (A.erase col) Y → Y.card ≤ m) :
    (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤ cov.length + m := by
  classical
  let K : Finset (ZMod 546) := (cov.map fun (d : Nat) => (d : ZMod 546) + x).toFinset
  let N := X.filter fun y => y ≠ x ∧ f (y - x) = col
  have hK : K.card ≤ cov.length := (List.toFinset_card_le _).trans (by simp)
  have hcl : IsClique f (A.erase col) (N \ K) := by
    intro a ha b hb hab
    have ha' := mem_sdiff.mp ha; have hb' := mem_sdiff.mp hb
    have haF := mem_filter.mp ha'.1; have hbF := mem_filter.mp hb'.1
    refine mem_erase.mpr ⟨?_, hX a haF.1 b hbF.1 hab⟩
    intro hcol
    have hu0 : a - x ≠ 0 := sub_ne_zero.mpr haF.2.1
    have hv0 : b - x ≠ 0 := sub_ne_zero.mpr hbF.2.1
    have huv_ne : (a - x).val ≠ (b - x).val := fun h => hab (sub_left_inj.mp (ZMod.val_injective 546 h))
    have hit_K : ∀ p : ZMod 546, p - x ≠ 0 → (p - x).val ∈ cov → p ∈ K := by
      intro p _ hp
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p - x).val, hp, ?_⟩)
      rw [ZMod.natCast_zmod_val]; abel
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · have hp := hanc (a - x) (b - x) hu0 hv0 hlt haF.2.2 hbF.2.2 (by rwa [sub_sub_sub_cancel_right])
      have hc := List.all_eq_true.mp hcert _ hp
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · exact ha'.2 (hit_K a hu0 hc)
      · exact hb'.2 (hit_K b hv0 hc)
    · have hcol' : f ((a - x) - (b - x)) = col := by
        rw [show (a - x) - (b - x) = -(b - a) by abel, hsym _ (sub_ne_zero.mpr hab.symm)]
        exact hcol
      have hp := hanc (b - x) (a - x) hv0 hu0 hgt hbF.2.2 haF.2.2 hcol'
      have hc := List.all_eq_true.mp hcert _ hp
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · exact hb'.2 (hit_K b hv0 hc)
      · exact ha'.2 (hit_K a hu0 hc)
  have hle : (N \ K).card ≤ m := hbound (N \ K) hcl
  have hsplit : N.card ≤ (N \ K).card + K.card := by
    have := card_le_card (show N ⊆ (N \ K) ∪ K by intro y hy; by_cases h : y ∈ K <;> simp [hy, h])
    exact this.trans (card_union_le _ _)
  change N.card ≤ cov.length + m
  omega

/-- Local `V_i` split helper: builds the sorted list of `.val`s of `U = X_i ∩ V_i` as a sublist of `ancVerts ancI`. -/
private theorem subU_props {ancI : List (Nat × Nat)} {U : Finset (ZMod 546)}
    (hanc_lt : ∀ p ∈ ancI, p.1 < 546 ∧ p.2 < 546)
    (hUsub : ∀ u ∈ U, u.val ∈ ancVerts ancI) :
    let subU := (ancVerts ancI).filter (fun (v : Nat) => decide ((v : ZMod 546) ∈ U))
    subU ∈ allSublists (ancVerts ancI) ∧
    subU.Pairwise (· < ·) ∧
    subU.length = U.card ∧
    (∀ v, v ∈ subU ↔ v < 546 ∧ (v : ZMod 546) ∈ U) := by
  classical
  have hV_pw : (ancVerts ancI).Pairwise (· < ·) := pw_sortUnique _
  have hV_lt : ∀ v ∈ ancVerts ancI, v < 546 := by
    intro v hv
    obtain ⟨p, hp, rfl | rfl⟩ := (mem_ancVerts ancI v).mp hv
    · exact (hanc_lt p hp).1
    · exact (hanc_lt p hp).2
  let subU := (ancVerts ancI).filter (fun (v : Nat) => decide ((v : ZMod 546) ∈ U))
  have hsub : subU.Sublist (ancVerts ancI) := List.filter_sublist
  have hpw : subU.Pairwise (· < ·) := hV_pw.sublist hsub
  have hmem : ∀ v, v ∈ subU ↔ v < 546 ∧ (v : ZMod 546) ∈ U := by
    intro v
    simp only [subU, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨hvV, hvU⟩; exact ⟨hV_lt v hvV, hvU⟩
    · rintro ⟨hvlt, hvU⟩
      have hval : ((v : ZMod 546)).val = v := zmod_cast_val hvlt
      exact ⟨hval ▸ hUsub (v : ZMod 546) hvU, hvU⟩
  have hlen : subU.length = U.card := by
    let zs : List (ZMod 546) := subU.map (fun (v : Nat) => (v : ZMod 546))
    have hnd : zs.Nodup := by
      dsimp only [zs]
      rw [List.nodup_map_iff_inj_on (nodup_of_pairwise_lt hpw)]
      intro a ha b hb heq
      exact (zmod_cast_eq_iff ((hmem a).mp ha).1 ((hmem b).mp hb).1).mp heq
    have htoF : zs.toFinset = U := by
      ext z
      simp only [List.mem_toFinset, List.mem_map, zs]
      constructor
      · rintro ⟨v, hv, rfl⟩; exact ((hmem v).mp hv).2
      · intro hz
        refine ⟨z.val, (hmem z.val).mpr ⟨z.val_lt, ?_⟩, ZMod.natCast_zmod_val z⟩
        rwa [ZMod.natCast_zmod_val]
    have hc := List.toFinset_card_of_nodup hnd
    rw [htoF] at hc
    simpa [zs] using hc.symm
  exact ⟨(mem_allSublists _ _).mpr hsub, hpw, hlen, hmem⟩

/-- Bundle describing one colour `ci` inside a 2-colour clique `{ci, cj}`. -/
private structure ColSpec (f : ZMod 546 → Fin 6) (col : Fin 6)
    (tris : List Tri) (anc : List (Nat × Nat)) (ban : List Nat) : Prop where
  tri_ok : ∀ a b c : ZMod 546, a ≠ b → b ≠ c → a ≠ c →
    f (b - a) = col → f (c - b) = col → f (c - a) = col → canonTri a.val b.val c.val ∈ tris
  anc_ok : ∀ u v : ZMod 546, u ≠ 0 → v ≠ 0 → u.val < v.val →
    f u = col → f v = col → f (v - u) = col → (u.val, v.val) ∈ anc
  anc_lt : ∀ p ∈ anc, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 546
  ban_ok : ∀ d ∈ ban, ∀ x : ZMod 546, rep546 x.val = d → f x ≠ col
  max_cl : ∀ Y : Finset (ZMod 546), IsClique f {col} Y → Y.card ≤ 3

private theorem deg_split_zero {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y) (h0 : (0 : ZMod 546) ∈ Y)
    {bigU : List (List Nat)} {maxD : Nat}
    (hBigU : checkBigU trisI trisJ ancI banI banJ bigU maxD = true)
    (hNoW : ∀ (U W : Finset (ZMod 546)),
      U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci) → Disjoint U W →
      (∀ u ∈ U, u.val ∈ ancVerts ancI) → (∀ w ∈ W, w.val ∉ ancVerts ancI) →
      W.Nonempty → (U ∪ W).card ≤ 3) :
    let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
    Xi.card ≤ max 3 maxD ∧
    (Xi.card ≤ 3 ∨ ∃ U ∈ bigU, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ Xi) := by
  classical
  let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
  let U := Xi.filter (fun y => y.val ∈ ancVerts ancI)
  let W := Xi.filter (fun y => y.val ∉ ancVerts ancI)
  have hUW : U ∪ W = Xi := by
    ext y; simp only [mem_union, mem_filter, U, W]; by_cases h : y.val ∈ ancVerts ancI <;> simp [h]
  have hdisj : Disjoint U W := by
    rw [disjoint_left]; intro y h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  by_cases hWne : W.Nonempty
  · have hle3 : Xi.card ≤ 3 := by
      rw [← hUW]
      exact hNoW U W hUW hdisj (fun u hu => (mem_filter.mp hu).2) (fun w hw => (mem_filter.mp hw).2) hWne
    exact ⟨le_trans hle3 (le_max_left _ _), Or.inl hle3⟩
  · have hW0 : W = ∅ := not_nonempty_iff_eq_empty.mp hWne
    have hUXi : U = Xi := by rw [← hUW, hW0, union_empty]
    have hXi_sub : ∀ u ∈ Xi, u.val ∈ ancVerts ancI := fun u hu => (mem_filter.mp (show u ∈ U from hUXi.symm ▸ hu)).2
    have hanc_lt' : ∀ p ∈ ancI, p.1 < 546 ∧ p.2 < 546 := fun p hp =>
      ⟨Nat.lt_trans (SI.anc_lt p hp).2.1 (SI.anc_lt p hp).2.2, (SI.anc_lt p hp).2.2⟩
    obtain ⟨hsub_mem, hsub_pw, hsub_len, hsub_iff⟩ := subU_props hanc_lt' hXi_sub
    let subU := (ancVerts ancI).filter (fun (v : Nat) => decide ((v : ZMod 546) ∈ Xi))
    change subU.length = Xi.card at hsub_len
    by_cases hle3 : Xi.card ≤ 3
    · exact ⟨le_trans hle3 (le_max_left _ _), Or.inl hle3⟩
    · have hge4 : ¬ subU.length < 4 := by omega
      simp only [checkBigU, Bool.and_eq_true] at hBigU
      have hUcheck := List.all_eq_true.mp hBigU.2 subU hsub_mem
      simp only [hge4, ↓reduceIte] at hUcheck
      by_cases hin : bigU.contains subU = true
      · have hmemB : subU ∈ bigU := List.contains_iff_mem.mp hin
        have hlenD : subU.length ≤ maxD := decide_eq_true_eq.mp (List.all_eq_true.mp hBigU.1 subU hmemB)
        refine ⟨le_trans (show Xi.card ≤ maxD by omega) (le_max_right _ _), Or.inr ⟨subU, hmemB, hsub_iff⟩⟩
      · exfalso
        simp only [hin, Bool.false_eq_true, ↓reduceIte] at hUcheck
        -- Derive contradiction from `checkUnsatWith_sound` on `insertSorted 0 subU`!
        let xs := insertSorted 0 subU
        have hxs_pw : xs.Pairwise (· < ·) := pairwise_lt_insertSorted 0 hsub_pw
        have hxs_lt : ∀ v ∈ xs, v < 546 := by
          intro v hv
          rcases (mem_insertSorted 0 subU v).mp hv with rfl | hv
          · decide
          · exact ((hsub_iff v).mp hv).1
        have hxs_sub : ∀ v ∈ xs, (v : ZMod 546) ∈ Y := by
          intro v hv
          rcases (mem_insertSorted 0 subU v).mp hv with rfl | hv
          · simpa using h0
          · exact (mem_filter.mp ((hsub_iff v).mp hv).2).1
        have hf0 : ∀ d ∈ sortUnique (subU.map (cdiff 0 ·)), ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
          intro d hd x hrx
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
          obtain ⟨hvlt, hvXi⟩ := (hsub_iff v).mp hv
          have hvF := mem_filter.mp hvXi
          have hv0 : (v : ZMod 546) ≠ 0 := hvF.2.1
          have hrepv : cdiff 0 v = rep546 ((v : ZMod 546)).val := by
            rw [zmod_cast_val hvlt]; unfold cdiff; rw [Nat.sub_zero, rep546_eq, rep546_eq, Nat.add_mod_right]
          rw [hrepv] at hrx
          have hx0 : x ≠ 0 := by
            intro hx0; subst hx0
            have hpos : 0 < ((v : ZMod 546)).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hv0)
            have hlt' := ((v : ZMod 546)).val_lt
            rw [rep546_eq, rep546_eq, ZMod.val_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_eq_of_lt hlt'] at hrx
            omega
          exact (f_eq_of_rep546 hsym hx0 hv0 hrx).trans hvF.2.2
        have hf1 : ∀ d ∈ nonAncDiffs ancI subU, ∀ x : ZMod 546, rep546 x.val = d → f x = cj := by
          intro d hd x hrx
          obtain ⟨u, hu, v, hv, hnot, rfl, hlt_fn⟩ := mem_nonAncDiffs hd
          have huv_lt : u < v := hlt_fn hsub_pw
          obtain ⟨hult, huXi⟩ := (hsub_iff u).mp hu
          obtain ⟨hvlt, hvXi⟩ := (hsub_iff v).mp hv
          have huF := mem_filter.mp huXi; have hvF := mem_filter.mp hvXi
          have hneZ : (u : ZMod 546) ≠ (v : ZMod 546) := fun h => by
            have := (zmod_cast_eq_iff hult hvlt).mp h; omega
          have hcol_uv : f ((v : ZMod 546) - (u : ZMod 546)) = cj := by
            have hmem := hY (u : ZMod 546) huF.1 (v : ZMod 546) hvF.1 hneZ
            simp only [mem_insert, mem_singleton] at hmem
            refine hmem.resolve_left fun hci => hnot ?_
            have hval := SI.anc_ok (u : ZMod 546) (v : ZMod 546) huF.2.1 hvF.2.1
              (by rw [zmod_cast_val hult, zmod_cast_val hvlt]; exact huv_lt) huF.2.2 hvF.2.2 hci
            rwa [zmod_cast_val hult, zmod_cast_val hvlt] at hval
          have hrepuv : cdiff u v = rep546 (((v : ZMod 546) - (u : ZMod 546)).val) := by
            rw [← cdiff_val (u : ZMod 546) (v : ZMod 546), zmod_cast_val hult, zmod_cast_val hvlt]
          rw [hrepuv] at hrx
          have hx0 : x ≠ 0 := by
            intro hx0; subst hx0
            have hpos := cdiff_pos_of_ne hult hvlt (Nat.ne_of_lt huv_lt)
            rw [← hrepuv] at hrx; simp [rep546] at hrx; omega
          exact (f_eq_of_rep546 hsym hx0 (sub_ne_zero.mpr hneZ.symm) hrx).trans hcol_uv
        exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok
          hf0 hf1 hxs_lt (nodup_of_pairwise_lt hxs_pw) hxs_sub hUcheck

/-- Helper: every edge incident to `W = X_i \ V_i` inside `X_i` has colour `cj`. -/
private theorem w_edge_cj {f : ZMod 546 → Fin 6} {ci cj : Fin 6}
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI : List Tri} {ancI : List (Nat × Nat)} {banI : List Nat}
    (SI : ColSpec f ci trisI ancI banI)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y)
    {U W : Finset (ZMod 546)} (hUW : U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hWout : ∀ w ∈ W, w.val ∉ ancVerts ancI)
    {u v : ZMod 546} (hu : u ∈ U ∪ W) (hv : v ∈ U ∪ W) (huv : u ≠ v)
    (hor : u ∈ W ∨ v ∈ W) : f (v - u) = cj := by
  have huF := mem_filter.mp (hUW ▸ hu); have hvF := mem_filter.mp (hUW ▸ hv)
  have hmem := hY u huF.1 v hvF.1 huv
  simp only [mem_insert, mem_singleton] at hmem
  refine hmem.resolve_left fun hci => ?_
  have hneval : u.val ≠ v.val := fun h => huv (ZMod.val_injective 546 h)
  rcases lt_or_gt_of_ne hneval with hlt | hgt
  · have hp := SI.anc_ok u v huF.2.1 hvF.2.1 hlt huF.2.2 hvF.2.2 hci
    rcases hor with huW | hvW
    · exact hWout u huW ((mem_ancVerts ancI u.val).mpr ⟨(u.val, v.val), hp, Or.inl rfl⟩)
    · exact hWout v hvW ((mem_ancVerts ancI v.val).mpr ⟨(u.val, v.val), hp, Or.inr rfl⟩)
  · have hci' : f (u - v) = ci := by
      rw [show u - v = -(v - u) by abel, hsym _ (sub_ne_zero.mpr huv.symm)]; exact hci
    have hp := SI.anc_ok v u hvF.2.1 huF.2.1 hgt hvF.2.2 huF.2.2 hci'
    rcases hor with huW | hvW
    · exact hWout u huW ((mem_ancVerts ancI u.val).mpr ⟨(v.val, u.val), hp, Or.inr rfl⟩)
    · exact hWout v hvW ((mem_ancVerts ancI v.val).mpr ⟨(v.val, u.val), hp, Or.inl rfl⟩)

/-- `W ≠ ∅ → |X_i| ≤ 3` whenever `cj` is clean (zero `cj`-triangles). -/
private theorem noW_of_clean_j {f : ZMod 546 → Fin 6} {ci cj : Fin 6}
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI : List Tri} {ancI : List (Nat × Nat)} {banI : List Nat}
    (SI : ColSpec f ci trisI ancI banI)
    (hnoJ : ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
      ¬ (f (y - x) = cj ∧ f (z - y) = cj ∧ f (z - x) = cj))
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y)
    (U W : Finset (ZMod 546)) (hUW : U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hdisj : Disjoint U W)
    (_ : ∀ u ∈ U, u.val ∈ ancVerts ancI) (hWout : ∀ w ∈ W, w.val ∉ ancVerts ancI)
    (hWne : W.Nonempty) : (U ∪ W).card ≤ 3 := by
  classical
  have hW_cl : IsClique f {cj} W := fun a ha b hb hab =>
    mem_singleton.mpr (w_edge_cj hsym SI hY hUW hWout (mem_union_right U ha) (mem_union_right U hb) hab (Or.inl ha))
  have hWle2 : W.card ≤ 2 := B_clean1 hnoJ hW_cl
  rw [card_union_of_disjoint hdisj]
  by_cases hW1 : W.card = 1
  · obtain ⟨w, hwW⟩ := card_eq_one.mp hW1
    have hw : w ∈ W := hwW ▸ mem_singleton_self w
    have hU0_cl : IsClique f {ci} (insert 0 U) := by
      intro a ha b hb hab
      simp only [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · simpa using mem_singleton.mpr (mem_filter.mp (hUW ▸ mem_union_left W hb)).2.2
      · rw [zero_sub, hsym _ hab]
        exact mem_singleton.mpr (mem_filter.mp (hUW ▸ mem_union_left W ha)).2.2
      · have haF := mem_filter.mp (hUW ▸ mem_union_left W ha)
        have hbF := mem_filter.mp (hUW ▸ mem_union_left W hb)
        have hmem := hY a haF.1 b hbF.1 hab
        simp only [mem_insert, mem_singleton] at hmem
        refine mem_singleton.mpr (hmem.resolve_right fun hcj => ?_)
        have haw : a ≠ w := fun h => (disjoint_left.mp hdisj ha (h ▸ hw))
        have hbw : b ≠ w := fun h => (disjoint_left.mp hdisj hb (h ▸ hw))
        exact hnoJ a b w hab hbw haw ⟨hcj,
          w_edge_cj hsym SI hY hUW hWout (mem_union_left W hb) (mem_union_right U hw) hbw (Or.inr hw),
          w_edge_cj hsym SI hY hUW hWout (mem_union_left W ha) (mem_union_right U hw) haw (Or.inr hw)⟩
    have hle3 : (insert 0 U).card ≤ 3 := SI.max_cl _ hU0_cl
    have h0not : (0 : ZMod 546) ∉ U := fun h => (mem_filter.mp (hUW ▸ mem_union_left W h)).2.1 rfl
    rw [card_insert_of_notMem h0not] at hle3
    omega
  · have hW2 : W.card = 2 := by have := card_pos.mpr hWne; omega
    obtain ⟨w1, w2, hw12, hWeq⟩ := card_eq_two.mp hW2
    have hw1 : w1 ∈ W := hWeq ▸ mem_insert_self w1 {w2}
    have hw2 : w2 ∈ W := hWeq ▸ mem_insert_of_mem (mem_singleton_self w2)
    have hU0 : U = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro u hu
      have hu1 : u ≠ w1 := fun h => disjoint_left.mp hdisj hu (h ▸ hw1)
      have hu2 : u ≠ w2 := fun h => disjoint_left.mp hdisj hu (h ▸ hw2)
      exact hnoJ u w1 w2 hu1 hw12 hu2
        ⟨w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu) (mem_union_right U hw1) hu1 (Or.inr hw1),
         w_edge_cj hsym SI hY hUW hWout (mem_union_right U hw1) (mem_union_right U hw2) hw12 (Or.inl hw1),
         w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu) (mem_union_right U hw2) hu2 (Or.inr hw2)⟩
    rw [hU0]; simp; omega

/-- Helper: `f x = col` from `rep546 x.val = cdiff a b` when `f ((b : ZMod 546) - (a : ZMod 546)) = col`. -/
private theorem f_of_cdiff_eq {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    {col : Fin 6} {a b : Nat} (ha : a < 546) (hb : b < 546) (hab : a ≠ b)
    (hf : f ((b : ZMod 546) - (a : ZMod 546)) = col)
    {x : ZMod 546} (hrx : rep546 x.val = cdiff a b) : f x = col := by
  have hneZ : (a : ZMod 546) ≠ (b : ZMod 546) := fun h => hab ((zmod_cast_eq_iff ha hb).mp h)
  have hrep : cdiff a b = rep546 (((b : ZMod 546) - (a : ZMod 546)).val) := by
    rw [← cdiff_val (a : ZMod 546) (b : ZMod 546), zmod_cast_val ha, zmod_cast_val hb]
  have hx0 : x ≠ 0 := by
    intro hx0; subst hx0
    have hpos := cdiff_pos_of_ne ha hb hab
    simp [rep546] at hrx; omega
  exact (f_eq_of_rep546 hsym hx0 (sub_ne_zero.mpr hneZ.symm) (hrx.trans hrep)).trans hf

/-- Generic `|W| = 1` bound via `checkNoW1` (`|W| = 1 → |U| < minU`). -/
private theorem noW1_sound {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y) (h0 : (0 : ZMod 546) ∈ Y)
    {U W : Finset (ZMod 546)} (hUW : U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hdisj : Disjoint U W)
    (hUsub : ∀ u ∈ U, u.val ∈ ancVerts ancI) (hWout : ∀ w ∈ W, w.val ∉ ancVerts ancI)
    (hW1 : W.card = 1) {minU : Nat} (hmin3 : 3 ≤ minU)
    (hcert : checkNoW1 trisI trisJ ancI ancJ banI banJ minU = true) : U.card < minU := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨w, hwW⟩ := card_eq_one.mp hW1
  have hw : w ∈ W := hwW ▸ mem_singleton_self w
  have hwF := mem_filter.mp (hUW ▸ mem_union_right U hw)
  -- Pick a subset `U0 ⊆ U` of exact cardinality `minU`
  obtain ⟨U0, hU0sub, hU0card⟩ := Finset.exists_subset_card_eq hge
  have hanc_lt' : ∀ p ∈ ancI, p.1 < 546 ∧ p.2 < 546 := fun p hp =>
    ⟨Nat.lt_trans (SI.anc_lt p hp).2.1 (SI.anc_lt p hp).2.2, (SI.anc_lt p hp).2.2⟩
  obtain ⟨hsub_mem, hsub_pw, hsub_len, hsub_iff⟩ :=
    subU_props hanc_lt' (fun u hu => hUsub u (hU0sub hu))
  let subU := (ancVerts ancI).filter (fun (v : Nat) => decide ((v : ZMod 546) ∈ U0))
  have hlen_eq : subU.length = minU := hsub_len.trans hU0card
  have hUcheck := List.all_eq_true.mp hcert subU hsub_mem
  have hne_len : (subU.length != minU) = false := by simp [hlen_eq]
  rw [hne_len] at hUcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hUcheck
  -- Helper: `f0U` and `f1U` are valid for `subU`
  have hf0U : ∀ d ∈ sortUnique (subU.map (cdiff 0 ·)), ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
    intro d hd x hrx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
    obtain ⟨hvlt, hvU0⟩ := (hsub_iff v).mp hv
    have hvF := mem_filter.mp (hUW ▸ mem_union_left W (hU0sub hvU0))
    have hvne0 : (0 : Nat) ≠ v := fun h => hvF.2.1 (by rw [← h]; rfl)
    exact f_of_cdiff_eq hsym (by decide) hvlt hvne0 (by simpa using hvF.2.2) hrx
  have hf1U : ∀ d ∈ nonAncDiffs ancI subU, ∀ x : ZMod 546, rep546 x.val = d → f x = cj := by
    intro d hd x hrx
    obtain ⟨u, hu, v, hv, hnot, rfl, hlt_fn⟩ := mem_nonAncDiffs hd
    have huv_lt : u < v := hlt_fn hsub_pw
    obtain ⟨hult, huU0⟩ := (hsub_iff u).mp hu; obtain ⟨hvlt, hvU0⟩ := (hsub_iff v).mp hv
    have huF := mem_filter.mp (hUW ▸ mem_union_left W (hU0sub huU0))
    have hvF := mem_filter.mp (hUW ▸ mem_union_left W (hU0sub hvU0))
    have hneZ : (u : ZMod 546) ≠ (v : ZMod 546) := fun h => by
      have := (zmod_cast_eq_iff hult hvlt).mp h; omega
    have hcol : f ((v : ZMod 546) - (u : ZMod 546)) = cj := by
      have hmem := hY (u : ZMod 546) huF.1 (v : ZMod 546) hvF.1 hneZ
      simp only [mem_insert, mem_singleton] at hmem
      refine hmem.resolve_left fun hci => hnot ?_
      have hp := SI.anc_ok (u : ZMod 546) (v : ZMod 546) huF.2.1 hvF.2.1
        (by rw [zmod_cast_val hult, zmod_cast_val hvlt]; exact huv_lt) huF.2.2 hvF.2.2 hci
      rwa [zmod_cast_val hult, zmod_cast_val hvlt] at hp
    exact f_of_cdiff_eq hsym hult hvlt (Nat.ne_of_lt huv_lt) hcol hrx
  -- First branch: `{0} ∪ subU` cannot already be unsat
  have h0U_sat : checkUnsatWith trisI trisJ banI banJ (sortUnique (subU.map (cdiff 0 ·)))
      (nonAncDiffs ancI subU) (insertSorted 0 subU) = false := by
    by_contra h
    have ht : checkUnsatWith trisI trisJ banI banJ (sortUnique (subU.map (cdiff 0 ·)))
        (nonAncDiffs ancI subU) (insertSorted 0 subU) = true := Bool.eq_true_of_not_eq_false h
    exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0U hf1U
      (fun v hv => by rcases (mem_insertSorted _ _ _).mp hv with rfl | hv; decide; exact ((hsub_iff v).mp hv).1)
      (nodup_of_pairwise_lt (pairwise_lt_insertSorted 0 hsub_pw))
      (fun v hv => by rcases (mem_insertSorted _ _ _).mp hv with rfl | hv; simpa using h0; exact (mem_filter.mp (hUW ▸ mem_union_left W (hU0sub ((hsub_iff v).mp hv).2))).1)
      ht
  rw [h0U_sat] at hUcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hUcheck
  -- Since `|insert 0 U0| = minU + 1 ≥ 4 > 3`, `insert 0 U0` is NOT a `ci`-clique, so ∃ u < v in `subU` with `f(v - u) = cj`!
  have hex_j : ∃ u ∈ subU, ∃ v ∈ subU, u < v ∧ f ((v : ZMod 546) - (u : ZMod 546)) = cj := by
    by_contra hno
    push Not at hno
    have h0not : (0 : ZMod 546) ∉ U0 := fun h => (mem_filter.mp (hUW ▸ mem_union_left W (hU0sub h))).2.1 rfl
    have hcl : IsClique f {ci} (insert 0 U0) := by
      intro a ha b hb hab
      simp only [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hab rfl).elim
      · simpa using mem_singleton.mpr (mem_filter.mp (hUW ▸ mem_union_left W (hU0sub hb))).2.2
      · rw [zero_sub, hsym _ hab]
        exact mem_singleton.mpr (mem_filter.mp (hUW ▸ mem_union_left W (hU0sub ha))).2.2
      · have haF := mem_filter.mp (hUW ▸ mem_union_left W (hU0sub ha))
        have hbF := mem_filter.mp (hUW ▸ mem_union_left W (hU0sub hb))
        have hmem := hY a haF.1 b hbF.1 hab
        simp only [mem_insert, mem_singleton] at hmem
        refine mem_singleton.mpr (hmem.resolve_right fun hcj => ?_)
        have haS : a.val ∈ subU := (hsub_iff a.val).mpr ⟨a.val_lt, by rwa [ZMod.natCast_zmod_val]⟩
        have hbS : b.val ∈ subU := (hsub_iff b.val).mpr ⟨b.val_lt, by rwa [ZMod.natCast_zmod_val]⟩
        have hne_v : a.val ≠ b.val := fun h => hab (ZMod.val_injective 546 h)
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · exact hno a.val haS b.val hbS hlt (by simpa [ZMod.natCast_zmod_val] using hcj)
        · have hcj' : f (a - b) = cj := by
            rw [show a - b = -(b - a) by abel, hsym _ (sub_ne_zero.mpr hab.symm)]; exact hcj
          exact hno b.val hbS a.val haS hgt (by simpa [ZMod.natCast_zmod_val] using hcj')
    have hle3 := SI.max_cl _ hcl
    rw [card_insert_of_notMem h0not, hU0card] at hle3
    omega
  obtain ⟨u, hu, v, hv, huv_lt, hfuv⟩ := hex_j
  obtain ⟨hult, huU0⟩ := (hsub_iff u).mp hu; obtain ⟨hvlt, hvU0⟩ := (hsub_iff v).mp hv
  have huU := hU0sub huU0; have hvU := hU0sub hvU0
  -- `{u, v, w}` is a `cj`-triangle! Translate by `-u`: `{0, v - u, w - u}` is a `cj`-triangle at `0`!
  let uZ : ZMod 546 := (u : ZMod 546)
  let vZ : ZMod 546 := (v : ZMod 546)
  change uZ ∈ U at huU
  change vZ ∈ U at hvU
  have huw : uZ ≠ w := fun h => disjoint_left.mp hdisj huU (h ▸ hw)
  have hvw : vZ ≠ w := fun h => disjoint_left.mp hdisj hvU (h ▸ hw)
  have huvZ : uZ ≠ vZ := fun h => by have := (zmod_cast_eq_iff hult hvlt).mp h; omega
  have hfuw : f (w - uZ) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_left W huU) (mem_union_right U hw) huw (Or.inr hw)
  have hfvw : f (w - vZ) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_left W hvU) (mem_union_right U hw) hvw (Or.inr hw)
  have htri_uvw : canonTri u v w.val ∈ trisJ := by
    have ht := SJ.tri_ok uZ vZ w huvZ hvw huw hfuv hfvw hfuw
    rwa [zmod_cast_val hult, zmod_cast_val hvlt] at ht
  have hw_in_anc : ∃ q ∈ ancJ, (u + q.1) % 546 = w.val ∨ (u + q.2) % 546 = w.val := by
    have hne1 : (vZ - uZ) ≠ 0 := sub_ne_zero.mpr huvZ.symm
    have hne2 : (w - uZ) ≠ 0 := sub_ne_zero.mpr huw.symm
    have hne_vw : (vZ - uZ).val ≠ (w - uZ).val := fun h => hvw (sub_left_inj.mp (ZMod.val_injective 546 h))
    have hadd_eq : ∀ z : ZMod 546, (u + (z - uZ).val) % 546 = z.val := by
      intro z
      rw [← zmod_cast_val hult, ← ZMod.val_add]; simp [uZ]
    rcases lt_or_gt_of_ne hne_vw with hlt | hgt
    · have hp := SJ.anc_ok (vZ - uZ) (w - uZ) hne1 hne2 hlt hfuv hfuw (by rwa [sub_sub_sub_cancel_right])
      exact ⟨((vZ - uZ).val, (w - uZ).val), hp, Or.inr (hadd_eq w)⟩
    · have hfvw' : f ((vZ - uZ) - (w - uZ)) = cj := by
        rw [show (vZ - uZ) - (w - uZ) = -(w - vZ) by abel, hsym _ (sub_ne_zero.mpr hvw.symm)]; exact hfvw
      have hp := SJ.anc_ok (w - uZ) (vZ - uZ) hne2 hne1 hgt hfuw hfuv hfvw'
      exact ⟨((w - uZ).val, (vZ - uZ).val), hp, Or.inl (hadd_eq w)⟩
  -- Prove `w.val` belongs to `cands` in `hUcheck`
  obtain ⟨q, hq, hqw⟩ := hw_in_anc
  let stepQ (u' v' : Nat) (a : List Nat) (q' : Nat × Nat) : List Nat :=
    let w1 := (u' + q'.1) % 546
    let w2 := (u' + q'.2) % 546
    let a := if w1 != 0 && !(ancVerts ancI).contains w1 && trisJ.contains (canonTri u' v' w1) then insertSorted w1 a else a
    if w2 != 0 && !(ancVerts ancI).contains w2 && trisJ.contains (canonTri u' v' w2) then insertSorted w2 a else a
  let stepV (u' : Nat) (a : List Nat) (v' : Nat) : List Nat :=
    if u' < v' then ancJ.foldl (stepQ u' v') a else a
  let stepU (a : List Nat) (u' : Nat) : List Nat := subU.foldl (stepV u') a
  have hw_cand : w.val ∈ subU.foldl stepU [] := by
    have hmono : ∀ (l : List (Nat × Nat)) (u' v' : Nat) (acc : List Nat) (z : Nat),
        z ∈ acc → z ∈ l.foldl (stepQ u' v') acc := by
      intro l u' v' acc z hz
      induction l generalizing acc with
      | nil => exact hz
      | cons q' qs ih =>
        apply ih
        have h1 : ∀ (a : List Nat) (b : Bool) (y : Nat), z ∈ a → z ∈ (if b then insertSorted y a else a) := by
          intro a b y hza; split_ifs; exact (mem_insertSorted y a z).mpr (Or.inr hza); exact hza
        exact h1 _ _ _ (h1 _ _ _ hz)
    have hhit_q : ∀ (l : List (Nat × Nat)) (acc : List Nat), q ∈ l →
        w.val ∈ l.foldl (stepQ u v) acc := by
      intro l acc hql
      induction l generalizing acc with
      | nil => simp at hql
      | cons q' qs ih =>
        simp only [List.mem_cons] at hql
        rcases hql with rfl | hqs
        · simp only [List.foldl_cons]
          apply hmono
          dsimp only [stepQ]
          have hwne0 : w.val ≠ 0 := (ZMod.val_ne_zero _).mpr hwF.2.1
          have hwnotV : (ancVerts ancI).contains w.val = false := by
            by_contra h; exact hWout w hw (List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false h))
          have hcond : (w.val != 0 && !(ancVerts ancI).contains w.val && trisJ.contains (canonTri u v w.val)) = true := by
            simp [bne_iff_ne, hwne0, hWout w hw, htri_uvw]
          rcases hqw with hq1 | hq2
          · rw [hq1, hcond]; simp only [↓reduceIte]
            split_ifs
            · exact (mem_insertSorted _ _ _).mpr (Or.inr ((mem_insertSorted _ _ _).mpr (Or.inl rfl)))
            · exact (mem_insertSorted _ _ _).mpr (Or.inl rfl)
          · rw [hq2, hcond]; simp only [↓reduceIte]
            exact (mem_insertSorted _ _ _).mpr (Or.inl rfl)
        · exact ih _ hqs
    have hmono_v : ∀ (vs : List Nat) (u' : Nat) (acc : List Nat) (z : Nat), z ∈ acc →
        z ∈ vs.foldl (stepV u') acc := by
      intro vs u' acc z hz
      induction vs generalizing acc with
      | nil => exact hz
      | cons v' vs' ih =>
        apply ih; dsimp only [stepV]; split_ifs; exact hmono _ _ _ _ _ hz; exact hz
    have hhit_v : ∀ (vs : List Nat) (acc : List Nat), v ∈ vs →
        w.val ∈ vs.foldl (stepV u) acc := by
      intro vs acc hvl
      induction vs generalizing acc with
      | nil => simp at hvl
      | cons v' vs' ih =>
        simp only [List.mem_cons] at hvl
        rcases hvl with rfl | hv'
        · simp only [List.foldl_cons]; apply hmono_v; dsimp only [stepV]; simp only [huv_lt, ↓reduceIte]; exact hhit_q ancJ acc hq
        · exact ih _ hv'
    have hmono_u : ∀ (us : List Nat) (acc : List Nat) (z : Nat), z ∈ acc →
        z ∈ us.foldl stepU acc := by
      intro us acc z hz
      induction us generalizing acc with
      | nil => exact hz
      | cons u' us' ih => exact ih _ (hmono_v _ _ _ _ hz)
    have hhit_u : ∀ (us : List Nat) (acc : List Nat), u ∈ us →
        w.val ∈ us.foldl stepU acc := by
      intro us acc hul
      induction us generalizing acc with
      | nil => simp at hul
      | cons u' us' ih =>
        simp only [List.mem_cons] at hul
        rcases hul with rfl | hu'
        · simp only [List.foldl_cons]; exact hmono_u _ _ _ (hhit_v subU acc hv)
        · exact ih _ hu'
    exact hhit_u subU [] hu
  have hw_unsat := List.all_eq_true.mp hUcheck w.val hw_cand
  have hf0_w : ∀ d ∈ insertSorted (cdiff 0 w.val) (sortUnique (subU.map (cdiff 0 ·))),
      ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
    intro d hd x hrx
    rcases (mem_insertSorted _ _ _).mp hd with heq | hd'
    · rw [heq] at hrx
      have hwne0 : (0 : Nat) ≠ w.val := fun h => hwF.2.1 (ZMod.val_injective 546 h.symm)
      exact f_of_cdiff_eq hsym (by decide) w.val_lt hwne0 (by simpa [ZMod.natCast_zmod_val] using hwF.2.2) hrx
    · exact hf0U d hd' x hrx
  have hf1_w : ∀ d ∈ subU.foldl (fun acc u' => insertSorted (cdiff u' w.val) acc) (nonAncDiffs ancI subU),
      ∀ x : ZMod 546, rep546 x.val = d → f x = cj := by
    intro d hd x hrx
    have hfold : ∀ (acc : List Nat) (ls : List Nat),
        d ∈ ls.foldl (fun a u' => insertSorted (cdiff u' w.val) a) acc →
        d ∈ acc ∨ ∃ u' ∈ ls, d = cdiff u' w.val := by
      intro acc ls
      induction ls generalizing acc with
      | nil => intro h; exact Or.inl h
      | cons a ls ih =>
        intro h
        rcases ih _ h with h1 | ⟨b, hb, rfl⟩
        · rcases (mem_insertSorted _ _ _).mp h1 with rfl | h2
          · exact Or.inr ⟨a, by simp, rfl⟩
          · exact Or.inl h2
        · exact Or.inr ⟨b, by simp [hb], rfl⟩
    rcases hfold _ _ hd with hd' | ⟨u', hu', rfl⟩
    · exact hf1U d hd' x hrx
    · obtain ⟨hu'lt, hu'U0⟩ := (hsub_iff u').mp hu'
      have hu'w : (u' : ZMod 546) ≠ w := fun h => disjoint_left.mp hdisj (hU0sub hu'U0) (h ▸ hw)
      have hu'w_nat : u' ≠ w.val := fun h => hu'w (ZMod.val_injective 546 (by rw [zmod_cast_val hu'lt, h]))
      have hcol : f (w - (u' : ZMod 546)) = cj :=
        w_edge_cj hsym SI hY hUW hWout (mem_union_left W (hU0sub hu'U0)) (mem_union_right U hw) hu'w (Or.inr hw)
      exact f_of_cdiff_eq hsym hu'lt w.val_lt hu'w_nat (by simpa [ZMod.natCast_zmod_val] using hcol) hrx
  exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0_w hf1_w
    (fun z hz => by
      rcases (mem_insertSorted _ _ _).mp hz with rfl | hz'
      · decide
      · rcases (mem_insertSorted _ _ _).mp hz' with rfl | hz''
        · exact w.val_lt
        · exact ((hsub_iff z).mp hz'').1)
    (nodup_of_pairwise_lt (pairwise_lt_insertSorted 0 (pairwise_lt_insertSorted w.val hsub_pw)))
    (fun z hz => by
      rcases (mem_insertSorted _ _ _).mp hz with rfl | hz'
      · simpa using h0
      · rcases (mem_insertSorted _ _ _).mp hz' with rfl | hz''
        · simpa [ZMod.natCast_zmod_val] using hwF.1
        · exact (mem_filter.mp (hUW ▸ mem_union_left W (hU0sub ((hsub_iff z).mp hz'').2))).1)
    hw_unsat

/-- Generic `|W| = 2` bound (`|U| ≤ 2`, and `|U| ≤ 1` when `checkNoW2 = true`). -/
private theorem noW2_bound {f : ZMod 546 → Fin 6} {ci cj : Fin 6}
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y)
    {U W : Finset (ZMod 546)} (hUW : U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hdisj : Disjoint U W) (hWout : ∀ w ∈ W, w.val ∉ ancVerts ancI)
    (hW2 : W.card = 2) : U.card ≤ 2 ∧ IsClique f {ci} (insert 0 U) := by
  classical
  obtain ⟨w1, w2, hw12, hWeq⟩ := card_eq_two.mp hW2
  have hw1 : w1 ∈ W := hWeq ▸ mem_insert_self w1 {w2}
  have hw2 : w2 ∈ W := hWeq ▸ mem_insert_of_mem (mem_singleton_self w2)
  have hcl : IsClique f {ci} (insert 0 U) := by
    intro a ha b hb hab
    simp only [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · simpa using mem_singleton.mpr (mem_filter.mp (hUW ▸ mem_union_left W hb)).2.2
    · rw [zero_sub, hsym _ hab]
      exact mem_singleton.mpr (mem_filter.mp (hUW ▸ mem_union_left W ha)).2.2
    · have haF := mem_filter.mp (hUW ▸ mem_union_left W ha)
      have hbF := mem_filter.mp (hUW ▸ mem_union_left W hb)
      have hmem := hY a haF.1 b hbF.1 hab
      simp only [mem_insert, mem_singleton] at hmem
      refine mem_singleton.mpr (hmem.resolve_right fun hcj => ?_)
      -- `{a, b, w1, w2}` would be a `cj`-`K_4`, contradicting `SJ.max_cl`!
      have ha1 : a ≠ w1 := fun h => disjoint_left.mp hdisj ha (h ▸ hw1)
      have ha2 : a ≠ w2 := fun h => disjoint_left.mp hdisj ha (h ▸ hw2)
      have hb1 : b ≠ w1 := fun h => disjoint_left.mp hdisj hb (h ▸ hw1)
      have hb2 : b ≠ w2 := fun h => disjoint_left.mp hdisj hb (h ▸ hw2)
      let K4 : Finset (ZMod 546) := {a, b, w1, w2}
      have hK4_cl : IsClique f {cj} K4 := by
        intro p hp q hq hpq
        have hpU : p ∈ U ∪ W := by
          simp only [K4, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact mem_union_left W ha
          · exact mem_union_left W hb
          · exact mem_union_right U hw1
          · exact mem_union_right U hw2
        have hqU : q ∈ U ∪ W := by
          simp only [K4, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact mem_union_left W ha
          · exact mem_union_left W hb
          · exact mem_union_right U hw1
          · exact mem_union_right U hw2
        simp only [K4, mem_insert, mem_singleton] at hp hq
        by_cases hor : p ∈ W ∨ q ∈ W
        · exact mem_singleton.mpr (w_edge_cj hsym SI hY hUW hWout hpU hqU hpq hor)
        · push Not at hor
          have hpab : p = a ∨ p = b := by rcases hp with rfl | rfl | rfl | rfl <;> tauto
          have hqab : q = a ∨ q = b := by rcases hq with rfl | rfl | rfl | rfl <;> tauto
          rcases hpab with hp' | hp' <;> rcases hqab with hq' | hq'
          · exact (hpq (hp'.trans hq'.symm)).elim
          · rw [hp', hq']; exact mem_singleton.mpr hcj
          · rw [hp', hq', show a - b = -(b - a) by abel, hsym _ (sub_ne_zero.mpr hab.symm)]
            exact mem_singleton.mpr hcj
          · exact (hpq (hp'.trans hq'.symm)).elim
      have hK4_card : K4.card = 4 := by
        simp only [K4]
        rw [card_insert_of_notMem (by simp [hab, ha1, ha2]),
            card_insert_of_notMem (by simp [hb1, hb2]), card_pair hw12]
      have hle3 := SJ.max_cl K4 hK4_cl
      omega
  have hle3 := SI.max_cl _ hcl
  have h0not : (0 : ZMod 546) ∉ U := fun h => (mem_filter.mp (hUW ▸ mem_union_left W h)).2.1 rfl
  rw [card_insert_of_notMem h0not] at hle3
  exact ⟨by omega, hcl⟩

private theorem noW2_sound {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y) (h0 : (0 : ZMod 546) ∈ Y)
    {U W : Finset (ZMod 546)} (hUW : U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hdisj : Disjoint U W) (hWout : ∀ w ∈ W, w.val ∉ ancVerts ancI)
    (hW2 : W.card = 2)
    (hcert : checkNoW2 trisI trisJ ancI ancJ banI banJ = true) : U.card ≤ 1 := by
  classical
  obtain ⟨hUle2, hcl⟩ := noW2_bound hsym SI SJ hY hUW hdisj hWout hW2
  by_contra hgt
  have hU2 : U.card = 2 := by omega
  obtain ⟨a, b, hab, hUeq⟩ := card_eq_two.mp hU2
  have hne_v : a.val ≠ b.val := fun h => hab (ZMod.val_injective 546 h)
  obtain ⟨u1, hu1U, u2, hu2U, hu12_lt⟩ : ∃ u1 ∈ U, ∃ u2 ∈ U, u1.val < u2.val := by
    rcases lt_or_gt_of_ne hne_v with hlt | hgt'
    · exact ⟨a, hUeq ▸ mem_insert_self a {b}, b, hUeq ▸ mem_insert_of_mem (mem_singleton_self b), hlt⟩
    · exact ⟨b, hUeq ▸ mem_insert_of_mem (mem_singleton_self b), a, hUeq ▸ mem_insert_self a {b}, hgt'⟩
  have hu12 : u1 ≠ u2 := fun h => by rw [h] at hu12_lt; omega
  have hu1F := mem_filter.mp (hUW ▸ mem_union_left W hu1U)
  have hu2F := mem_filter.mp (hUW ▸ mem_union_left W hu2U)
  have hf12 : f (u2 - u1) = ci := mem_singleton.mp (hcl u1 (mem_insert_of_mem hu1U) u2 (mem_insert_of_mem hu2U) hu12)
  have hp : (u1.val, u2.val) ∈ ancI := SI.anc_ok u1 u2 hu1F.2.1 hu2F.2.1 hu12_lt hu1F.2.2 hu2F.2.2 hf12
  obtain ⟨w1', w2', hw12', hWeq⟩ := card_eq_two.mp hW2
  have hw1' : w1' ∈ W := hWeq ▸ mem_insert_self w1' {w2'}
  have hw2' : w2' ∈ W := hWeq ▸ mem_insert_of_mem (mem_singleton_self w2')
  have hne_w : (w1' - u1).val ≠ (w2' - u1).val := fun h => hw12' (sub_left_inj.mp (ZMod.val_injective 546 h))
  obtain ⟨w1, hw1, w2, hw2, hw12_lt⟩ : ∃ w1 ∈ W, ∃ w2 ∈ W, (w1 - u1).val < (w2 - u1).val := by
    rcases lt_or_gt_of_ne hne_w with hlt | hgt'
    · exact ⟨w1', hw1', w2', hw2', hlt⟩
    · exact ⟨w2', hw2', w1', hw1', hgt'⟩
  have hw12 : w1 ≠ w2 := fun h => by rw [h] at hw12_lt; omega
  have hu1w1 : u1 ≠ w1 := fun h => disjoint_left.mp hdisj hu1U (h ▸ hw1)
  have hu1w2 : u1 ≠ w2 := fun h => disjoint_left.mp hdisj hu1U (h ▸ hw2)
  have hu2w1 : u2 ≠ w1 := fun h => disjoint_left.mp hdisj hu2U (h ▸ hw1)
  have hu2w2 : u2 ≠ w2 := fun h => disjoint_left.mp hdisj hu2U (h ▸ hw2)
  have hw1F := mem_filter.mp (hUW ▸ mem_union_right U hw1)
  have hw2F := mem_filter.mp (hUW ▸ mem_union_right U hw2)
  have hfw1u1 : f (w1 - u1) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu1U) (mem_union_right U hw1) hu1w1 (Or.inr hw1)
  have hfw2u1 : f (w2 - u1) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu1U) (mem_union_right U hw2) hu1w2 (Or.inr hw2)
  have hfw1u2 : f (w1 - u2) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu2U) (mem_union_right U hw1) hu2w1 (Or.inr hw1)
  have hfw2u2 : f (w2 - u2) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu2U) (mem_union_right U hw2) hu2w2 (Or.inr hw2)
  have hfw12 : f (w2 - w1) = cj := w_edge_cj hsym SI hY hUW hWout (mem_union_right U hw1) (mem_union_right U hw2) hw12 (Or.inl hw1)
  have hq : ((w1 - u1).val, (w2 - u1).val) ∈ ancJ :=
    SJ.anc_ok (w1 - u1) (w2 - u1) (sub_ne_zero.mpr hu1w1.symm) (sub_ne_zero.mpr hu1w2.symm) hw12_lt
      hfw1u1 hfw2u1 (by rwa [sub_sub_sub_cancel_right])
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp hcert (u1.val, u2.val) hp)
    ((w1 - u1).val, (w2 - u1).val) hq
  have hadd1 : (u1.val + (w1 - u1).val) % 546 = w1.val := by rw [← ZMod.val_add]; simp
  have hadd2 : (u1.val + (w2 - u1).val) % 546 = w2.val := by rw [← ZMod.val_add]; simp
  dsimp only at hcheck
  rw [hadd1, hadd2] at hcheck
  have htri_u2 : canonTri u2.val w1.val w2.val ∈ trisJ := SJ.tri_ok u2 w1 w2 hu2w1 hw12 hu2w2 hfw1u2 hfw12 hfw2u2
  have hnotV1 : (ancVerts ancI).contains w1.val = false := by
    by_contra h; exact hWout w1 hw1 (List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false h))
  have hnotV2 : (ancVerts ancI).contains w2.val = false := by
    by_contra h; exact hWout w2 hw2 (List.contains_iff_mem.mp (Bool.eq_true_of_not_eq_false h))
  have hskip1 : (w1.val == 0 || w2.val == 0 || (ancVerts ancI).contains w1.val ||
      (ancVerts ancI).contains w2.val || w1.val == u2.val || w2.val == u2.val) = false := by
    have h1 : w1.val ≠ 0 := (ZMod.val_ne_zero _).mpr hw1F.2.1
    have h2 : w2.val ≠ 0 := (ZMod.val_ne_zero _).mpr hw2F.2.1
    have h3 : w1.val ≠ u2.val := fun h => hu2w1 (ZMod.val_injective 546 h.symm)
    have h4 : w2.val ≠ u2.val := fun h => hu2w2 (ZMod.val_injective 546 h.symm)
    simp [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, hWout w1 hw1, hWout w2 hw2,
      beq_eq_false_iff_ne.mpr h3, beq_eq_false_iff_ne.mpr h4]
  have hskip2 : (!trisJ.contains (canonTri u2.val w1.val w2.val)) = false := by
    have ht : trisJ.contains (canonTri u2.val w1.val w2.val) = true := List.contains_iff_mem.mpr htri_u2
    rw [ht]; rfl
  rw [hskip1, hskip2] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  have hf0 : ∀ d ∈ sortUnique [cdiff 0 u1.val, cdiff 0 u2.val, cdiff 0 w1.val, cdiff 0 w2.val, cdiff u1.val u2.val],
      ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
    intro d hd x hrx
    rw [mem_sortUnique] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with heq | heq | heq | heq | heq
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym (by decide) u1.val_lt (fun h => hu1F.2.1 (ZMod.val_injective 546 h.symm)) (by simpa [ZMod.natCast_zmod_val] using hu1F.2.2) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym (by decide) u2.val_lt (fun h => hu2F.2.1 (ZMod.val_injective 546 h.symm)) (by simpa [ZMod.natCast_zmod_val] using hu2F.2.2) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym (by decide) w1.val_lt (fun h => hw1F.2.1 (ZMod.val_injective 546 h.symm)) (by simpa [ZMod.natCast_zmod_val] using hw1F.2.2) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym (by decide) w2.val_lt (fun h => hw2F.2.1 (ZMod.val_injective 546 h.symm)) (by simpa [ZMod.natCast_zmod_val] using hw2F.2.2) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym u1.val_lt u2.val_lt (Nat.ne_of_lt hu12_lt) (by simpa [ZMod.natCast_zmod_val] using hf12) hrx
  have hf1 : ∀ d ∈ sortUnique [cdiff u1.val w1.val, cdiff u1.val w2.val, cdiff u2.val w1.val, cdiff u2.val w2.val, cdiff w1.val w2.val],
      ∀ x : ZMod 546, rep546 x.val = d → f x = cj := by
    intro d hd x hrx
    rw [mem_sortUnique] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with heq | heq | heq | heq | heq
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym u1.val_lt w1.val_lt (fun h => hu1w1 (ZMod.val_injective 546 h)) (by simpa [ZMod.natCast_zmod_val] using hfw1u1) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym u1.val_lt w2.val_lt (fun h => hu1w2 (ZMod.val_injective 546 h)) (by simpa [ZMod.natCast_zmod_val] using hfw2u1) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym u2.val_lt w1.val_lt (fun h => hu2w1 (ZMod.val_injective 546 h)) (by simpa [ZMod.natCast_zmod_val] using hfw1u2) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym u2.val_lt w2.val_lt (fun h => hu2w2 (ZMod.val_injective 546 h)) (by simpa [ZMod.natCast_zmod_val] using hfw2u2) hrx
    · rw [heq] at hrx; exact f_of_cdiff_eq hsym w1.val_lt w2.val_lt (fun h => hw12 (ZMod.val_injective 546 h)) (by simpa [ZMod.natCast_zmod_val] using hfw12) hrx
  exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0 hf1
    (fun z hz => by
      rw [mem_sortUnique] at hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · decide
      · exact u1.val_lt
      · exact u2.val_lt
      · exact w1.val_lt
      · exact w2.val_lt)
    (nodup_of_pairwise_lt (pw_sortUnique _))
    (fun z hz => by
      rw [mem_sortUnique] at hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · simpa using h0
      · simpa [ZMod.natCast_zmod_val] using hu1F.1
      · simpa [ZMod.natCast_zmod_val] using hu2F.1
      · simpa [ZMod.natCast_zmod_val] using hw1F.1
      · simpa [ZMod.natCast_zmod_val] using hw2F.1)
    hcheck

/-- Full `W ≠ ∅ → |X_i| ≤ 3` for non-clean `cj` using `checkNoW2` + `checkNoW1`. -/
private theorem noW_of_certs {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y) (h0 : (0 : ZMod 546) ∈ Y)
    (hW2 : checkNoW2 trisI trisJ ancI ancJ banI banJ = true)
    (hW1 : checkNoW1 trisI trisJ ancI ancJ banI banJ 3 = true)
    (U W : Finset (ZMod 546)) (hUW : U ∪ W = Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hdisj : Disjoint U W)
    (hUsub : ∀ u ∈ U, u.val ∈ ancVerts ancI) (hWout : ∀ w ∈ W, w.val ∉ ancVerts ancI)
    (hWne : W.Nonempty) : (U ∪ W).card ≤ 3 := by
  classical
  have hW_cl : IsClique f {cj} W := fun a ha b hb hab =>
    mem_singleton.mpr (w_edge_cj hsym SI hY hUW hWout (mem_union_right U ha) (mem_union_right U hb) hab (Or.inl ha))
  have hWle3 : W.card ≤ 3 := SJ.max_cl W hW_cl
  have hWpos : 1 ≤ W.card := card_pos.mpr hWne
  rw [card_union_of_disjoint hdisj]
  by_cases h1 : W.card = 1
  · have := noW1_sound hne hsym SI SJ hY h0 hUW hdisj hUsub hWout h1 (le_refl 3) hW1; omega
  · by_cases h2 : W.card = 2
    · have := noW2_sound hne hsym SI SJ hY h0 hUW hdisj hWout h2 hW2; omega
    · have h3 : W.card = 3 := by omega
      have hU0 : U = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro u hu
        have hK4_cl : IsClique f {cj} (insert u W) := by
          intro p hp q hq hpq
          simp only [mem_insert] at hp hq
          rcases hp with rfl | hp <;> rcases hq with rfl | hq
          · exact (hpq rfl).elim
          · exact mem_singleton.mpr (w_edge_cj hsym SI hY hUW hWout (mem_union_left W hu) (mem_union_right U hq) hpq (Or.inr hq))
          · exact mem_singleton.mpr (w_edge_cj hsym SI hY hUW hWout (mem_union_right U hp) (mem_union_left W hu) hpq (Or.inl hp))
          · exact hW_cl p hp q hq hpq
        have hnotW : u ∉ W := disjoint_left.mp hdisj hu
        have hle := SJ.max_cl _ hK4_cl
        rw [card_insert_of_notMem hnotW, h3] at hle
        omega
      rw [hU0]; simp; omega

/-- Coset closure lemmas: `∀ x ∈ X, x + 78 ∈ X → X.card ≠ 8` and `∀ x ∈ X, x + 182 ∈ X → X.card ≠ 8`. -/
private theorem card_ne_8_of_add78 {X : Finset (ZMod 546)}
    (hcl : ∀ x ∈ X, x + 78 ∈ X) : X.card ≠ 8 := by
  classical
  intro hcard
  have hne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨x0, hx0⟩ := hne
  let coset (a : ZMod 546) : Finset (ZMod 546) :=
    (univ : Finset (Fin 7)).image (fun k => a + ((k.val * 78 : Nat) : ZMod 546))
  have hstep : ∀ a ∈ X, ∀ n : Nat, a + ((n * 78 : Nat) : ZMod 546) ∈ X := by
    intro a ha n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have heq : a + (((n + 1) * 78 : Nat) : ZMod 546) = (a + ((n * 78 : Nat) : ZMod 546)) + 78 := by
        push_cast; ring
      rw [heq]; exact hcl _ ih
  have hcoset_sub : ∀ a ∈ X, coset a ⊆ X := by
    intro a ha z hz
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact hstep a ha k.val
  have hcoset_card : ∀ a : ZMod 546, (coset a).card = 7 := by
    intro a
    rw [card_image_of_injective]
    · simp
    · intro k1 k2 h
      have h1 : ((k1.val * 78 : Nat) : ZMod 546) = ((k2.val * 78 : Nat) : ZMod 546) := add_left_cancel h
      have h2 := congrArg ZMod.val h1
      rw [zmod_cast_val (by have := k1.isLt; omega), zmod_cast_val (by have := k2.isLt; omega)] at h2
      exact Fin.ext (by omega)
  have hsub1 : coset x0 ⊆ X := hcoset_sub x0 hx0
  have hdiff_ne : (X \ coset x0).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset hsub1, hcard, hcoset_card]; omega
  obtain ⟨y, hy⟩ := hdiff_ne
  have hyX := (mem_sdiff.mp hy).1
  have hyNot := (mem_sdiff.mp hy).2
  have hsub2 : coset y ⊆ X := hcoset_sub y hyX
  have hdisj : Disjoint (coset x0) (coset y) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨k1, _, rfl⟩ := mem_image.mp hz1
    obtain ⟨k2, _, heq⟩ := mem_image.mp hz2
    apply hyNot
    let k3 : Fin 7 := ⟨(k1.val + 7 - k2.val) % 7, Nat.mod_lt _ (by decide)⟩
    refine mem_image.mpr ⟨k3, mem_univ _, ?_⟩
    have h7 : ((7 * 78 : Nat) : ZMod 546) = 0 := by
      apply ZMod.val_injective; rw [ZMod.val_natCast]; rfl
    have hmod : ((k3.val * 78 : Nat) : ZMod 546) = ((k1.val * 78 : Nat) : ZMod 546) - ((k2.val * 78 : Nat) : ZMod 546) := by
      apply ZMod.val_injective
      rw [zmod_sub_val, zmod_cast_val (by have := k3.isLt; omega),
          zmod_cast_val (by have := k1.isLt; omega), zmod_cast_val (by have := k2.isLt; omega)]
      have hk1 := k1.isLt; have hk2 := k2.isLt
      dsimp only [k3]; omega
    have hsub_eq : x0 + (((k1.val * 78 : Nat) : ZMod 546) - ((k2.val * 78 : Nat) : ZMod 546)) =
        (x0 + ((k1.val * 78 : Nat) : ZMod 546)) - ((k2.val * 78 : Nat) : ZMod 546) := by abel
    rw [hmod, hsub_eq, ← heq]; abel
  have hun : coset x0 ∪ coset y ⊆ X := union_subset hsub1 hsub2
  have hle := card_le_card hun
  rw [card_union_of_disjoint hdisj, hcoset_card, hcoset_card, hcard] at hle
  omega

private theorem card_ne_8_of_add182 {X : Finset (ZMod 546)}
    (hcl : ∀ x ∈ X, x + 182 ∈ X) : X.card ≠ 8 := by
  classical
  intro hcard
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
  let coset (a : ZMod 546) : Finset (ZMod 546) :=
    (univ : Finset (Fin 3)).image (fun k => a + ((k.val * 182 : Nat) : ZMod 546))
  have hstep : ∀ a ∈ X, ∀ n : Nat, a + ((n * 182 : Nat) : ZMod 546) ∈ X := by
    intro a ha n
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      have heq : a + (((n + 1) * 182 : Nat) : ZMod 546) = (a + ((n * 182 : Nat) : ZMod 546)) + 182 := by
        push_cast; ring
      rw [heq]; exact hcl _ ih
  have hsub : ∀ a ∈ X, coset a ⊆ X := by
    intro a ha z hz
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact hstep a ha k.val
  have hcc : ∀ a : ZMod 546, (coset a).card = 3 := by
    intro a
    rw [card_image_of_injective]
    · simp
    · intro k1 k2 h
      have h1 : ((k1.val * 182 : Nat) : ZMod 546) = ((k2.val * 182 : Nat) : ZMod 546) := add_left_cancel h
      have h2 := congrArg ZMod.val h1
      rw [zmod_cast_val (by have := k1.isLt; omega), zmod_cast_val (by have := k2.isLt; omega)] at h2
      exact Fin.ext (by omega)
  have hdisj_of : ∀ a b : ZMod 546, b ∉ coset a → Disjoint (coset a) (coset b) := by
    intro a b hnot
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨k1, _, rfl⟩ := mem_image.mp hz1
    obtain ⟨k2, _, heq⟩ := mem_image.mp hz2
    apply hnot
    let k3 : Fin 3 := ⟨(k1.val + 3 - k2.val) % 3, Nat.mod_lt _ (by decide)⟩
    refine mem_image.mpr ⟨k3, mem_univ _, ?_⟩
    have hmod : ((k3.val * 182 : Nat) : ZMod 546) = ((k1.val * 182 : Nat) : ZMod 546) - ((k2.val * 182 : Nat) : ZMod 546) := by
      apply ZMod.val_injective
      rw [zmod_sub_val, zmod_cast_val (by have := k3.isLt; omega),
          zmod_cast_val (by have := k1.isLt; omega), zmod_cast_val (by have := k2.isLt; omega)]
      have hk1 := k1.isLt; have hk2 := k2.isLt
      dsimp only [k3]; omega
    have hsub_eq : a + (((k1.val * 182 : Nat) : ZMod 546) - ((k2.val * 182 : Nat) : ZMod 546)) =
        (a + ((k1.val * 182 : Nat) : ZMod 546)) - ((k2.val * 182 : Nat) : ZMod 546) := by abel
    rw [hmod, hsub_eq, ← heq]; abel
  have hs1 := hsub x0 hx0
  obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_sdiff_of_subset hs1, hcard, hcc]; omega : 0 < (X \ coset x0).card)
  have hyX := (mem_sdiff.mp hy).1; have hyN := (mem_sdiff.mp hy).2
  have hs2 := hsub y hyX
  have hd12 := hdisj_of x0 y hyN
  have hs12 : coset x0 ∪ coset y ⊆ X := union_subset hs1 hs2
  have hc12 : (coset x0 ∪ coset y).card = 6 := by rw [card_union_of_disjoint hd12, hcc, hcc]
  obtain ⟨z, hz⟩ := card_pos.mp (by rw [card_sdiff_of_subset hs12, hcard, hc12]; omega : 0 < (X \ (coset x0 ∪ coset y)).card)
  have hzX := (mem_sdiff.mp hz).1; have hzN := (mem_sdiff.mp hz).2
  have hs3 := hsub z hzX
  have hd3 : Disjoint (coset x0 ∪ coset y) (coset z) :=
    disjoint_union_left.mpr ⟨hdisj_of x0 z (fun h => hzN (mem_union_left _ h)),
                             hdisj_of y z (fun h => hzN (mem_union_right _ h))⟩
  have hle := card_le_card (union_subset hs12 hs3)
  rw [card_union_of_disjoint hd3, hc12, hcc, hcard] at hle
  omega

/-- Soundness of `checkNo9` and `checkU0Killed8` / `checkSurv8Step`. -/
private theorem checkNo9_sound {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {ui uj : List (List Nat)}
    (hui_pw : ∀ U ∈ ui, U.Pairwise (· < ·) ∧ ∀ v ∈ U, 0 < v ∧ v < 546)
    (huj_pw : ∀ V ∈ uj, V.Pairwise (· < ·) ∧ ∀ v ∈ V, 0 < v ∧ v < 546)
    (hNo9 : checkNo9 trisI trisJ banI banJ ui uj = true)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y) (h0 : (0 : ZMod 546) ∈ Y)
    {U0 V0 : List Nat} (hU0 : U0 ∈ ui) (hV0 : V0 ∈ uj)
    (hXi : ∀ v : Nat, v ∈ U0 ↔ v < 546 ∧ (v : ZMod 546) ∈ Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hXj : ∀ v : Nat, v ∈ V0 ↔ v < 546 ∧ (v : ZMod 546) ∈ Y.filter (fun y => y ≠ 0 ∧ f y = cj)) :
    False := by
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp hNo9 U0 hU0) V0 hV0
  have hdisj : U0.any (fun u => V0.contains u) = false := by
    by_contra h
    have ht : U0.any (fun u => V0.contains u) = true := Bool.eq_true_of_not_eq_false h
    obtain ⟨u, huU, huV⟩ := List.any_eq_true.mp ht
    have h1 := (mem_filter.mp ((hXi u).mp huU).2).2.2
    have h2 := (mem_filter.mp ((hXj u).mp (List.contains_iff_mem.mp huV)).2).2.2
    exact hne (h1.symm.trans h2)
  rw [hdisj] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hf0 : ∀ d ∈ sortUnique (U0.map (cdiff 0 ·)), ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
    intro d hd x hrx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
    have hvlt := ((hui_pw U0 hU0).2 v hv).2; have hvpos := ((hui_pw U0 hU0).2 v hv).1
    have hvF := mem_filter.mp ((hXi v).mp hv).2
    exact f_of_cdiff_eq hsym (by decide) hvlt (by omega) (by simpa using hvF.2.2) hrx
  have hf1 : ∀ d ∈ sortUnique (V0.map (cdiff 0 ·)), ∀ x : ZMod 546, rep546 x.val = d → f x = cj := by
    intro d hd x hrx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
    have hvlt := ((huj_pw V0 hV0).2 v hv).2; have hvpos := ((huj_pw V0 hV0).2 v hv).1
    have hvF := mem_filter.mp ((hXj v).mp hv).2
    exact f_of_cdiff_eq hsym (by decide) hvlt (by omega) (by simpa using hvF.2.2) hrx
  exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0 hf1
    (fun z hz => by
      rcases (mem_insertSorted _ _ _).mp hz with rfl | hz'
      · decide
      · rcases (mem_unionSorted _ _ _).mp hz' with hzU | hzV
        · exact ((hui_pw U0 hU0).2 z hzU).2
        · exact ((huj_pw V0 hV0).2 z hzV).2)
    (nodup_of_pairwise_lt (pairwise_lt_insertSorted 0 (pw_unionSorted (hui_pw U0 hU0).1 V0)))
    (fun z hz => by
      rcases (mem_insertSorted _ _ _).mp hz with rfl | hz'
      · simpa using h0
      · rcases (mem_unionSorted _ _ _).mp hz' with hzU | hzV
        · exact (mem_filter.mp ((hXi z).mp hzU).2).1
        · exact (mem_filter.mp ((hXj z).mp hzV).2).1)
    hchk

private theorem checkU0Killed8_sound {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {ui uj : List (List Nat)}
    (hui_pw : ∀ U ∈ ui, U.Pairwise (· < ·) ∧ ∀ v ∈ U, 0 < v ∧ v < 546)
    (huj_pw : ∀ V ∈ uj, V.Pairwise (· < ·) ∧ ∀ v ∈ V, 0 < v ∧ v < 546)
    {Y : Finset (ZMod 546)} (hY : IsClique f {ci, cj} Y) (hY8 : Y.card = 8)
    (h0 : (0 : ZMod 546) ∈ Y)
    (hAllBig : ∀ x ∈ Y,
      (∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - x)).filter (fun y => y ≠ 0 ∧ f y = ci)) ∨
      (∃ V ∈ uj, ∀ v : Nat, v ∈ V ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - x)).filter (fun y => y ≠ 0 ∧ f y = cj)))
    {U0 : List Nat} (hU0 : U0 ∈ ui)
    (hXi0 : ∀ v : Nat, v ∈ U0 ↔ v < 546 ∧ (v : ZMod 546) ∈ Y.filter (fun y => y ≠ 0 ∧ f y = ci))
    (hKill : checkU0Killed8 trisI trisJ banI banJ ui uj U0 = true) : False := by
  classical
  let base := insertSorted 0 U0
  let f0Base := sortUnique (U0.map (cdiff 0 ·))
  let forced0 := banJ.filter (fun d => !banI.contains d)
  have hbase_pw : base.Pairwise (· < ·) := pairwise_lt_insertSorted 0 (hui_pw U0 hU0).1
  have hbase_lt : ∀ v ∈ base, v < 546 := fun v hv => by
    rcases (mem_insertSorted _ _ _).mp hv with rfl | hv'
    · decide
    · exact ((hui_pw U0 hU0).2 v hv').2
  have hbase_sub : ∀ v ∈ base, (v : ZMod 546) ∈ Y := fun v hv => by
    rcases (mem_insertSorted _ _ _).mp hv with rfl | hv'
    · simpa using h0
    · exact (mem_filter.mp ((hXi0 v).mp hv').2).1
  have hf0Base : ∀ d ∈ f0Base, ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
    intro d hd x hrx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
    have hvlt := ((hui_pw U0 hU0).2 v hv).2; have hvpos := ((hui_pw U0 hU0).2 v hv).1
    exact f_of_cdiff_eq hsym (by decide) hvlt (by omega) (by simpa using (mem_filter.mp ((hXi0 v).mp hv).2).2.2) hrx
  -- Helper: any `w ∈ Y` with `w ≠ 0` and `cdiff 0 w.val ∈ forced0` must lie in `U0`
  have hforced0_mem : ∀ w : Nat, w < 546 → (w : ZMod 546) ∈ Y → w ≠ 0 →
      forced0.contains (cdiff 0 w) = true → w ∈ U0 := by
    intro w hwlt hwY hw0 hfw
    have hbanJ : cdiff 0 w ∈ banJ := (List.mem_filter.mp (List.contains_iff_mem.mp hfw)).1
    have hwZ0 : (w : ZMod 546) ≠ 0 := fun h => hw0 (by have := congrArg ZMod.val h; rwa [zmod_cast_val hwlt] at this)
    have hrep : rep546 ((w : ZMod 546)).val = cdiff 0 w := by
      rw [zmod_cast_val hwlt]; unfold cdiff; rw [Nat.sub_zero, rep546_eq, rep546_eq, Nat.add_mod_right]
    have hnej : f (w : ZMod 546) ≠ cj := SJ.ban_ok _ hbanJ (w : ZMod 546) hrep
    have hmem := hY 0 h0 (w : ZMod 546) hwY hwZ0.symm
    simp only [sub_zero, mem_insert, mem_singleton] at hmem
    have hfi : f (w : ZMod 546) = ci := hmem.resolve_right hnej
    exact (hXi0 w).mpr ⟨hwlt, mem_filter.mpr ⟨hwY, hwZ0, hfi⟩⟩
  -- For every `u ∈ U0`, construct a real witness `(sh, f0u, f1u)` in `optsFor u`!
  have hex_opt : ∀ u ∈ U0, ∃ sh f0u f1u : List Nat,
      (sh, f0u, f1u) ∈ (
        let oi := ui.foldl (fun acc Uu =>
          let sh := shiftAdd u Uu
          if !sh.contains 0 then acc
          else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc
          else
            let un := unionSorted base sh
            if un.length > 8 then acc
            else
              let f0u := unionSorted f0Base (sortUnique (sh.map (cdiff u ·)))
              if checkUnsatWith trisI trisJ banI banJ f0u [] un then acc
              else (sh, f0u, []) :: acc) []
        uj.foldl (fun acc Vu =>
          let sh := shiftAdd u Vu
          if sh.contains 0 then acc
          else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc
          else
            let un := unionSorted base sh
            if un.length > 8 then acc
            else
              let f1u := sortUnique (sh.map (cdiff u ·))
              if checkUnsatWith trisI trisJ banI banJ f0Base f1u un then acc
              else (sh, f0Base, f1u) :: acc) oi) ∧
      (∀ v ∈ sh, v < 546 ∧ (v : ZMod 546) ∈ Y) ∧
      (∀ d ∈ f0u, ∀ x : ZMod 546, rep546 x.val = d → f x = ci) ∧
      (∀ d ∈ f1u, ∀ x : ZMod 546, rep546 x.val = d → f x = cj) := by
    intro u huU0
    have hult := ((hui_pw U0 hU0).2 u huU0).2
    have hupos := ((hui_pw U0 hU0).2 u huU0).1
    have huF := mem_filter.mp ((hXi0 u).mp huU0).2
    have huY : (u : ZMod 546) ∈ Y := huF.1
    have hu0Z : (u : ZMod 546) ≠ 0 := huF.2.1
    -- Foldl preservation helper
    have hfold_pres : ∀ {α : Type} (l : List α) (g : List (List Nat × List Nat × List Nat) → α → List (List Nat × List Nat × List Nat))
        (hstep : ∀ acc a x, x ∈ acc → x ∈ g acc a) (acc : List (List Nat × List Nat × List Nat)) (x : List Nat × List Nat × List Nat),
        x ∈ acc → x ∈ l.foldl g acc := by
      intro α l g hstep acc x hx
      induction l generalizing acc with
      | nil => exact hx
      | cons a l ih => exact ih _ (hstep acc a x hx)
    have hfold_hit : ∀ {α : Type} (l : List α) (g : List (List Nat × List Nat × List Nat) → α → List (List Nat × List Nat × List Nat))
        (hstep : ∀ acc a x, x ∈ acc → x ∈ g acc a) (acc : List (List Nat × List Nat × List Nat))
        {a : α} (ha : a ∈ l) {x : List Nat × List Nat × List Nat} (hhit : ∀ acc', x ∈ g acc' a),
        x ∈ l.foldl g acc := by
      intro α l g hstep acc a ha x hhit
      induction l generalizing acc with
      | nil => simp at ha
      | cons b bs ih =>
        simp only [List.mem_cons] at ha
        rcases ha with rfl | hb
        · exact hfold_pres bs g hstep _ x (hhit acc)
        · exact ih _ hb
    rcases hAllBig (u : ZMod 546) huY with ⟨Uu, hUu, hXu⟩ | ⟨Vu, hVu, hXv⟩
    · -- Case 1: `u` uses `Uu ∈ ui`
      let sh := shiftAdd u Uu
      have hsh_sub : ∀ v ∈ sh, v < 546 ∧ (v : ZMod 546) ∈ Y ∧ (v : ZMod 546) ≠ (u : ZMod 546) ∧
          f ((v : ZMod 546) - (u : ZMod 546)) = ci := by
        intro v hv
        obtain ⟨w, hwUu, rfl⟩ := (mem_shiftAdd u Uu v).mp hv
        have hwlt := ((hui_pw Uu hUu).2 w hwUu).2
        have hwF := mem_filter.mp ((hXu w).mp hwUu).2
        obtain ⟨y, hyY, hy_eq⟩ := mem_image.mp hwF.1
        have hcast : (((u + w) % 546 : Nat) : ZMod 546) = y := by
          have : (((u + w) % 546 : Nat) : ZMod 546) = (u : ZMod 546) + (w : ZMod 546) := by
            have h1 : (((u + w) % 546 : Nat) : ZMod 546) = ((u + w : Nat) : ZMod 546) := by
              apply ZMod.val_injective; simp
            rw [h1, Nat.cast_add]
          rw [this, ← hy_eq]; abel
        refine ⟨Nat.mod_lt _ (by decide), hcast ▸ hyY, ?_, ?_⟩
        · rw [hcast]; intro heq; apply hwF.2.1; rw [← hy_eq, heq, sub_self]
        · rw [hcast, hy_eq]; exact hwF.2.2
      have h0in : sh.contains 0 = true := by
        rw [List.contains_iff_mem, mem_shiftAdd]
        let w0 : ZMod 546 := -(u : ZMod 546)
        have hw0_in : w0.val ∈ Uu := by
          apply (hXu w0.val).mpr
          refine ⟨w0.val_lt, mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
          · rw [ZMod.natCast_zmod_val]; exact mem_image.mpr ⟨0, h0, by simp [w0]⟩
          · rw [ZMod.natCast_zmod_val]; exact neg_ne_zero.mpr hu0Z
          · rw [ZMod.natCast_zmod_val, hsym _ hu0Z]; exact huF.2.2
        refine ⟨w0.val, hw0_in, ?_⟩
        have : (u + w0.val) % 546 = ((u : ZMod 546) + w0).val := by rw [ZMod.val_add, zmod_cast_val hult]
        rw [this]; simp [w0]
      have hno_bad : sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) = false := by
        by_contra h
        have ht : sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) = true :=
          Bool.eq_true_of_not_eq_false h
        obtain ⟨w, hwsh, hcond⟩ := List.any_eq_true.mp ht
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcond
        have hwU0 := hforced0_mem w (hsh_sub w hwsh).1 (hsh_sub w hwsh).2.1 hcond.1.1 hcond.1.2
        have hc : U0.contains w = true := List.contains_iff_mem.mpr hwU0
        rw [hc] at hcond; exact Bool.noConfusion hcond.2
      let un := unionSorted base sh
      have hun_le : ¬ un.length > 8 := by
        have hlen := length_le_card_of_nodup_subset (Y := Y)
          (nodup_of_pairwise_lt (pw_unionSorted hbase_pw sh))
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_lt v hv; exact (hsh_sub v hv).1)
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_sub v hv; exact (hsh_sub v hv).2.1)
        change un.length ≤ Y.card at hlen
        omega
      let f0u := unionSorted f0Base (sortUnique (sh.map (cdiff u ·)))
      have hf0u : ∀ d ∈ f0u, ∀ x : ZMod 546, rep546 x.val = d → f x = ci := by
        intro d hd x hrx
        rcases (mem_unionSorted _ _ _).mp hd with hd1 | hd2
        · exact hf0Base d hd1 x hrx
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd2)
          have hv' := hsh_sub v hv
          have huv_nat : u ≠ v := fun h => hv'.2.2.1 (by rw [h])
          exact f_of_cdiff_eq hsym hult hv'.1 huv_nat hv'.2.2.2 hrx
      have hsat : checkUnsatWith trisI trisJ banI banJ f0u [] un = false := by
        by_contra h
        have ht : checkUnsatWith trisI trisJ banI banJ f0u [] un = true := Bool.eq_true_of_not_eq_false h
        exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0u
          (by intro d hd; simp at hd)
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_lt v hv; exact (hsh_sub v hv).1)
          (nodup_of_pairwise_lt (pw_unionSorted hbase_pw sh))
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_sub v hv; exact (hsh_sub v hv).2.1)
          ht
      refine ⟨sh, f0u, [], ?_, fun v hv => ⟨(hsh_sub v hv).1, (hsh_sub v hv).2.1⟩, hf0u, by intro d hd; simp at hd⟩
      apply hfold_pres
      · intro acc Vu' x hx; dsimp only; split_ifs <;> first | exact hx | exact List.mem_cons_of_mem _ hx
      · refine hfold_hit ui _ ?_ [] hUu ?_
        · intro acc Uu' x hx; dsimp only; split_ifs <;> first | exact hx | exact List.mem_cons_of_mem _ hx
        · intro acc'
          dsimp only
          change (sh, f0u, []) ∈ (if !sh.contains 0 then acc'
            else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc'
            else if un.length > 8 then acc'
            else if checkUnsatWith trisI trisJ banI banJ f0u [] un then acc'
            else (sh, f0u, []) :: acc')
          have h1 : (!sh.contains 0) = false := by rw [h0in]; rfl
          rw [h1, hno_bad, hsat]
          simp only [Bool.false_eq_true, ↓reduceIte, hun_le]
          exact List.mem_cons_self
    · -- Case 2: `u` uses `Vu ∈ uj`
      let sh := shiftAdd u Vu
      have hsh_sub : ∀ v ∈ sh, v < 546 ∧ (v : ZMod 546) ∈ Y ∧ (v : ZMod 546) ≠ (u : ZMod 546) ∧
          f ((v : ZMod 546) - (u : ZMod 546)) = cj := by
        intro v hv
        obtain ⟨w, hwVu, rfl⟩ := (mem_shiftAdd u Vu v).mp hv
        have hwlt := ((huj_pw Vu hVu).2 w hwVu).2
        have hwF := mem_filter.mp ((hXv w).mp hwVu).2
        obtain ⟨y, hyY, hy_eq⟩ := mem_image.mp hwF.1
        have hcast : (((u + w) % 546 : Nat) : ZMod 546) = y := by
          have : (((u + w) % 546 : Nat) : ZMod 546) = (u : ZMod 546) + (w : ZMod 546) := by
            have h1 : (((u + w) % 546 : Nat) : ZMod 546) = ((u + w : Nat) : ZMod 546) := by
              apply ZMod.val_injective; simp
            rw [h1, Nat.cast_add]
          rw [this, ← hy_eq]; abel
        refine ⟨Nat.mod_lt _ (by decide), hcast ▸ hyY, ?_, ?_⟩
        · rw [hcast]; intro heq; apply hwF.2.1; rw [← hy_eq, heq, sub_self]
        · rw [hcast, hy_eq]; exact hwF.2.2
      have h0not : sh.contains 0 = false := by
        by_contra h
        have ht : sh.contains 0 = true := Bool.eq_true_of_not_eq_false h
        have h0s := hsh_sub 0 (List.contains_iff_mem.mp ht)
        have hfj : f (-(u : ZMod 546)) = cj := by simpa using h0s.2.2.2
        rw [hsym _ hu0Z] at hfj
        exact hne (huF.2.2.symm.trans hfj)
      have hno_bad : sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) = false := by
        by_contra h
        have ht : sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) = true :=
          Bool.eq_true_of_not_eq_false h
        obtain ⟨w, hwsh, hcond⟩ := List.any_eq_true.mp ht
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hcond
        have hwU0 := hforced0_mem w (hsh_sub w hwsh).1 (hsh_sub w hwsh).2.1 hcond.1.1 hcond.1.2
        have hc : U0.contains w = true := List.contains_iff_mem.mpr hwU0
        rw [hc] at hcond; exact Bool.noConfusion hcond.2
      let un := unionSorted base sh
      have hun_le : ¬ un.length > 8 := by
        have hlen := length_le_card_of_nodup_subset (Y := Y)
          (nodup_of_pairwise_lt (pw_unionSorted hbase_pw sh))
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_lt v hv; exact (hsh_sub v hv).1)
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_sub v hv; exact (hsh_sub v hv).2.1)
        change un.length ≤ Y.card at hlen
        omega
      let f1u := sortUnique (sh.map (cdiff u ·))
      have hf1u : ∀ d ∈ f1u, ∀ x : ZMod 546, rep546 x.val = d → f x = cj := by
        intro d hd x hrx
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
        have hv' := hsh_sub v hv
        have huv_nat : u ≠ v := fun h => hv'.2.2.1 (by rw [h])
        exact f_of_cdiff_eq hsym hult hv'.1 huv_nat hv'.2.2.2 hrx
      have hsat : checkUnsatWith trisI trisJ banI banJ f0Base f1u un = false := by
        by_contra h
        have ht : checkUnsatWith trisI trisJ banI banJ f0Base f1u un = true := Bool.eq_true_of_not_eq_false h
        exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0Base hf1u
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_lt v hv; exact (hsh_sub v hv).1)
          (nodup_of_pairwise_lt (pw_unionSorted hbase_pw sh))
          (fun v hv => by rcases (mem_unionSorted _ _ _).mp hv with hv | hv; exact hbase_sub v hv; exact (hsh_sub v hv).2.1)
          ht
      refine ⟨sh, f0Base, f1u, ?_, fun v hv => ⟨(hsh_sub v hv).1, (hsh_sub v hv).2.1⟩, hf0Base, hf1u⟩
      refine hfold_hit uj _ ?_ _ hVu ?_
      · intro acc Vu' x hx; dsimp only; split_ifs <;> first | exact hx | exact List.mem_cons_of_mem _ hx
      · intro acc'
        dsimp only
        change (sh, f0Base, f1u) ∈ (if sh.contains 0 then acc'
          else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc'
          else if un.length > 8 then acc'
          else if checkUnsatWith trisI trisJ banI banJ f0Base f1u un then acc'
          else (sh, f0Base, f1u) :: acc')
        rw [h0not, hno_bad, hsat]
        simp only [Bool.false_eq_true, ↓reduceIte, hun_le]
        exact List.mem_cons_self
  -- Induct on `rest` in `checkU0Killed8.dfs`
  let optsFor (u : Nat) : List (List Nat × List Nat × List Nat) :=
    let oi := ui.foldl (fun acc Uu =>
      let sh := shiftAdd u Uu
      if !sh.contains 0 then acc
      else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc
      else
        let un := unionSorted base sh
        if un.length > 8 then acc
        else
          let f0u := unionSorted f0Base (sortUnique (sh.map (cdiff u ·)))
          if checkUnsatWith trisI trisJ banI banJ f0u [] un then acc
          else (sh, f0u, []) :: acc) []
    uj.foldl (fun acc Vu =>
      let sh := shiftAdd u Vu
      if sh.contains 0 then acc
      else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc
      else
        let un := unionSorted base sh
        if un.length > 8 then acc
        else
          let f1u := sortUnique (sh.map (cdiff u ·))
          if checkUnsatWith trisI trisJ banI banJ f0Base f1u un then acc
          else (sh, f0Base, f1u) :: acc) oi
  have hdfs : ∀ (rest curSet curF0 curF1 : List Nat),
      (∀ u ∈ rest, u ∈ U0) →
      curSet.Pairwise (· < ·) →
      (∀ v ∈ curSet, v < 546 ∧ (v : ZMod 546) ∈ Y) →
      (∀ d ∈ curF0, ∀ x : ZMod 546, rep546 x.val = d → f x = ci) →
      (∀ d ∈ curF1, ∀ x : ZMod 546, rep546 x.val = d → f x = cj) →
      checkU0Killed8.dfs trisI trisJ banI banJ optsFor curSet curF0 curF1 rest = true →
      False := by
    intro rest
    induction rest with
    | nil =>
      intro curSet curF0 curF1 _ hpw hsub hf0 hf1 hres
      exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0 hf1
        (fun v hv => (hsub v hv).1) (nodup_of_pairwise_lt hpw) (fun v hv => (hsub v hv).2) hres
    | cons u rest ih =>
      intro curSet curF0 curF1 hrest hpw hsub hf0 hf1 hres
      obtain ⟨sh, f0u, f1u, hopt, hsh_sub, hf0u, hf1u⟩ := hex_opt u (hrest u (by simp))
      unfold checkU0Killed8.dfs at hres
      have hbranch := List.all_eq_true.mp hres (sh, f0u, f1u) hopt
      dsimp only at hbranch
      let ns := unionSorted curSet sh
      have hns_pw : ns.Pairwise (· < ·) := pw_unionSorted hpw sh
      have hns_sub : ∀ v ∈ ns, v < 546 ∧ (v : ZMod 546) ∈ Y := fun v hv => by
        rcases (mem_unionSorted _ _ _).mp hv with hv | hv
        · exact hsub v hv
        · exact hsh_sub v hv
      have hns_le : ¬ ns.length > 8 := by
        have hlen := length_le_card_of_nodup_subset (Y := Y) (nodup_of_pairwise_lt hns_pw)
          (fun v hv => (hns_sub v hv).1) (fun v hv => (hns_sub v hv).2)
        change ns.length ≤ Y.card at hlen
        omega
      change (if ns.length > 8 then true else checkU0Killed8.dfs trisI trisJ banI banJ optsFor
        ns (unionSorted curF0 f0u) (unionSorted curF1 f1u) rest) = true at hbranch
      simp only [hns_le, ↓reduceIte] at hbranch
      exact ih ns (unionSorted curF0 f0u) (unionSorted curF1 f1u)
        (fun u' hu' => hrest u' (by simp [hu'])) hns_pw hns_sub
        (fun d hd x hrx => by rcases (mem_unionSorted _ _ _).mp hd with hd | hd; exact hf0 d hd x hrx; exact hf0u d hd x hrx)
        (fun d hd x hrx => by rcases (mem_unionSorted _ _ _).mp hd with hd | hd; exact hf1 d hd x hrx; exact hf1u d hd x hrx)
        hbranch
  exact hdfs U0 base f0Base [] (fun _ h => h) hbase_pw (fun v hv => ⟨hbase_lt v hv, hbase_sub v hv⟩)
    hf0Base (by intro d hd; simp at hd) hKill

/-- Master `B ≤ 6` theorem from `cert_hs6_*` (clean `cj`, `bigU = []`). -/
private theorem two_col_le_6_of_hs6 {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI : List Tri} {ancI : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI)
    (hnoJ : ∀ a b c : ZMod 546, a ≠ b → b ≠ c → a ≠ c →
      ¬ (f (b - a) = cj ∧ f (c - b) = cj ∧ f (c - a) = cj))
    (hbanJ : ∀ d ∈ banJ, ∀ x : ZMod 546, rep546 x.val = d → f x ≠ cj)
    (hcert : checkBigU trisI [] ancI banI banJ [] 3 = true)
    {X : Finset (ZMod 546)} (hX : IsClique f {ci, cj} X) : X.card ≤ 6 := by
  classical
  have SJ : ColSpec f cj [] [] banJ :=
    ⟨fun a b c hab hbc hac h1 h2 h3 => (hnoJ a b c hab hbc hac ⟨h1, h2, h3⟩).elim,
     fun u v hu0 hv0 hlt h1 h2 h3 => (hnoJ 0 u v hu0.symm (fun h => by rw [h] at hlt; omega) hv0.symm
       ⟨by simpa using h1, h3, by simpa using h2⟩).elim,
     by intro p hp; simp at hp, hbanJ, fun Y hY => (B_clean1 hnoJ hY).trans (by decide)⟩
  have hdeg : ∀ x ∈ X, ∀ col ∈ ({ci, cj} : Finset (Fin 6)),
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤ 3 := by
    intro x hx col hcol
    simp only [mem_insert, mem_singleton] at hcol
    rcases hcol with hcol | hcol
    · rw [hcol]
      let Y := X.image (· - x)
      have hY : IsClique f {ci, cj} Y := isClique_translate hX x
      have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
      have hcard_eq : (Y.filter fun y => y ≠ 0 ∧ f y = ci).card =
          (X.filter fun y => y ≠ x ∧ f (y - x) = ci).card := by
        have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = ci).image (· - x) =
            Y.filter fun y => y ≠ 0 ∧ f y = ci := by
          ext u; simp only [mem_image, mem_filter, Y]
          constructor
          · rintro ⟨y, ⟨hy, hne', hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne', hf⟩
          · rintro ⟨⟨y, hy, rfl⟩, hne', hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne', hf⟩, rfl⟩
        rw [← himg, card_translate]
      rw [← hcard_eq]
      exact (deg_split_zero hne hsym SI SJ hY h0 hcert (noW_of_clean_j hsym SI hnoJ hY)).1
    · rw [hcol]
      refine SI.max_cl _ ?_
      intro u hu v hv huv
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hmem := hX u hu'.1 v hv'.1 huv
      simp only [mem_insert, mem_singleton] at hmem
      exact mem_singleton.mpr (hmem.resolve_right fun hcj =>
        hnoJ x u v hu'.2.1.symm huv hv'.2.1.symm ⟨hu'.2.2, hcj, hv'.2.2⟩)
  have hsum : ∑ col ∈ ({ci, cj} : Finset (Fin 6)), (fun _ => 3) col = 6 := by
    rw [sum_pair hne]
  have h := handshake_drop hsym hX (fun _ => 3) hdeg (by rw [hsum]) (mem_insert_self ci {cj}) (by decide)
  rwa [hsum] at h

/-- Master `B ≤ 7` theorem for two non-clean colours (`deg_i ≤ 4, deg_j ≤ 4`, `checkNo9`, `step = 78`). -/
private theorem two_col_le_7_both {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {ui uj : List (List Nat)}
    (hui_pw : ∀ U ∈ ui, U.Pairwise (· < ·) ∧ ∀ v ∈ U, 0 < v ∧ v < 546)
    (huj_pw : ∀ V ∈ uj, V.Pairwise (· < ·) ∧ ∀ v ∈ V, 0 < v ∧ v < 546)
    (hcert : (checkNoW2 trisI trisJ ancI ancJ banI banJ &&
      checkNoW1 trisI trisJ ancI ancJ banI banJ 3 &&
      checkNoW2 trisJ trisI ancJ ancI banJ banI &&
      checkNoW1 trisJ trisI ancJ ancI banJ banI 3 &&
      checkBigU trisI trisJ ancI banI banJ ui 4 &&
      checkBigU trisJ trisI ancJ banJ banI uj 4 &&
      checkNo9 trisI trisJ banI banJ ui uj &&
      checkSurv8Step trisI trisJ banI banJ ui uj 78 &&
      checkSurv8Step trisJ trisI banJ banI uj ui 78) = true)
    {X : Finset (ZMod 546)} (hX : IsClique f {ci, cj} X) : X.card ≤ 7 := by
  classical
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hW2i, hW1i⟩, hW2j⟩, hW1j⟩, hBi⟩, hBj⟩, hNo9⟩, hSi⟩, hSj⟩ := hcert
  have hXswap : IsClique f {cj, ci} X := fun a ha b hb hab => by
    simpa [pair_comm] using hX a ha b hb hab
  have hsplit_i : ∀ x ∈ X,
      let Y := X.image (· - x)
      let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
      Xi.card ≤ 4 ∧ (Xi.card ≤ 3 ∨ ∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ Xi) := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hX x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    exact deg_split_zero hne hsym SI SJ hY h0 hBi (noW_of_certs hne hsym SI SJ hY h0 hW2i hW1i)
  have hsplit_j : ∀ x ∈ X,
      let Y := X.image (· - x)
      let Xj := Y.filter (fun y => y ≠ 0 ∧ f y = cj)
      Xj.card ≤ 4 ∧ (Xj.card ≤ 3 ∨ ∃ V ∈ uj, ∀ v : Nat, v ∈ V ↔ v < 546 ∧ (v : ZMod 546) ∈ Xj) := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hXswap x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    exact deg_split_zero hne.symm hsym SJ SI hY h0 hBj (noW_of_certs hne.symm hsym SJ SI hY h0 hW2j hW1j)
  have hdeg_eq : ∀ x ∈ X, ∀ col,
      ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = col).card =
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card := by
    intro x _ col
    have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = col).image (· - x) =
        (X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = col := by
      ext u; simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hne', hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne', hf⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne', hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne', hf⟩, rfl⟩
    rw [← himg, card_translate]
  have hle9 : X.card ≤ 9 := by
    have h := clique_cover_step hX (fun _ => 4) fun x hx col hcol => by
      simp only [mem_insert, mem_singleton] at hcol
      rcases hcol with hcol | hcol
      · rw [hcol, ← hdeg_eq x hx ci]; exact (hsplit_i x hx).1
      · rw [hcol, ← hdeg_eq x hx cj]; exact (hsplit_j x hx).1
    rw [sum_pair hne] at h; omega
  -- Helper: for any `x ∈ X`, `deg_i(x) + deg_j(x) = X.card - 1`
  have hdeg_sum : ∀ x ∈ X,
      ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = ci).card +
      ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = cj).card = X.card - 1 := by
    intro x hx
    rw [hdeg_eq x hx ci, hdeg_eq x hx cj]
    have hun : (X.filter fun y => y ≠ x ∧ f (y - x) = ci) ∪
        (X.filter fun y => y ≠ x ∧ f (y - x) = cj) = X.erase x := by
      ext y; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hy, hne', _⟩ | ⟨hy, hne', _⟩) <;> exact ⟨hne', hy⟩
      · rintro ⟨hne', hy⟩
        have hmem := hX x hx y hy hne'.symm
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl ⟨hy, hne', h⟩
        · exact Or.inr ⟨hy, hne', h⟩
    have hdisj : Disjoint (X.filter fun y => y ≠ x ∧ f (y - x) = ci)
        (X.filter fun y => y ≠ x ∧ f (y - x) = cj) := by
      rw [disjoint_left]; intro y h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    rw [← card_union_of_disjoint hdisj, hun, card_erase_of_mem hx]
  -- Eliminate `|X| = 9` via `checkNo9`
  have hne9 : X.card ≠ 9 := by
    intro h9
    obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
    have hsi := hsplit_i x0 hx0; have hsj := hsplit_j x0 hx0
    have hsum := hdeg_sum x0 hx0
    have hdi4 : ((X.image (· - x0)).filter fun y => y ≠ 0 ∧ f y = ci).card = 4 := by omega
    have hdj4 : ((X.image (· - x0)).filter fun y => y ≠ 0 ∧ f y = cj).card = 4 := by omega
    obtain ⟨U0, hU0, hXi⟩ := hsi.2.resolve_left (by omega)
    obtain ⟨V0, hV0, hXj⟩ := hsj.2.resolve_left (by omega)
    exact checkNo9_sound hne hsym SI SJ hui_pw huj_pw hNo9 (isClique_translate hX x0)
      (mem_image.mpr ⟨x0, hx0, sub_self x0⟩) hU0 hV0 hXi hXj
  -- Eliminate `|X| = 8` via `checkSurv8Step` + `card_ne_8_of_add78`!
  have hne8 : X.card ≠ 8 := by
    intro h8
    apply card_ne_8_of_add78 (X := X) _ h8
    intro x hx
    let Y := X.image (· - x)
    have hY : IsClique f {ci, cj} Y := isClique_translate hX x
    have hYswap : IsClique f {cj, ci} Y := isClique_translate hXswap x
    have hY8 : Y.card = 8 := by rw [card_translate, h8]
    have h0Y : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    have hAllBig : ∀ y ∈ Y,
        (∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - y)).filter (fun z => z ≠ 0 ∧ f z = ci)) ∨
        (∃ V ∈ uj, ∀ v : Nat, v ∈ V ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - y)).filter (fun z => z ≠ 0 ∧ f z = cj)) := by
      intro y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hy
      have himg_eq : Y.image (· - (x' - x)) = X.image (· - x') := by
        ext z; simp only [mem_image, Y]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by abel⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w - x, ⟨w, hw, rfl⟩, by abel⟩
      rw [himg_eq]
      have hsi := hsplit_i x' hx'; have hsj := hsplit_j x' hx'; have hsum := hdeg_sum x' hx'
      by_cases h4 : ((X.image (· - x')).filter fun z => z ≠ 0 ∧ f z = ci).card ≤ 3
      · right; exact hsj.2.resolve_left (by omega)
      · left; exact hsi.2.resolve_left h4
    have hsi := hsplit_i x hx; have hsj := hsplit_j x hx; have hsum := hdeg_sum x hx
    have h78_in_Y : (78 : ZMod 546) ∈ Y := by
      by_cases h4 : ((X.image (· - x)).filter fun z => z ≠ 0 ∧ f z = ci).card ≤ 3
      · obtain ⟨V0, hV0, hXj0⟩ := hsj.2.resolve_left (by omega)
        have hsurv := List.all_eq_true.mp hSj V0 hV0
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hsurv
        rcases hsurv with ⟨_, h78⟩ | hkill
        · exact (mem_filter.mp ((hXj0 78).mp h78).2).1
        · exfalso
          exact checkU0Killed8_sound hne.symm hsym SJ SI huj_pw hui_pw hYswap hY8 h0Y
            (fun y hy => (hAllBig y hy).symm) hV0 hXj0 hkill
      · obtain ⟨U0, hU0, hXi0⟩ := hsi.2.resolve_left h4
        have hsurv := List.all_eq_true.mp hSi U0 hU0
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hsurv
        rcases hsurv with ⟨_, h78⟩ | hkill
        · exact (mem_filter.mp ((hXi0 78).mp h78).2).1
        · exfalso
          exact checkU0Killed8_sound hne hsym SI SJ hui_pw huj_pw hY hY8 h0Y
            hAllBig hU0 hXi0 hkill
    obtain ⟨w, hwX, hw_eq⟩ := mem_image.mp h78_in_Y
    have : x + 78 = w := by rw [← hw_eq]; abel
    rwa [this]
  omega

/-- Master `B ≤ 7` theorem for `AeAe_C` (`deg_i ≤ 5, deg_j ≤ 3`, handshaking kills 9, `step = 182` kills 8). -/
private theorem two_col_le_7_AeAe_C {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    {ui : List (List Nat)}
    (hui_pw : ∀ U ∈ ui, U.Pairwise (· < ·) ∧ ∀ v ∈ U, 0 < v ∧ v < 546)
    (hcert : (checkNoW2 trisI trisJ ancI ancJ banI banJ &&
      checkNoW1 trisI trisJ ancI ancJ banI banJ 3 &&
      checkNoW2 trisJ trisI ancJ ancI banJ banI &&
      checkNoW1 trisJ trisI ancJ ancI banJ banI 3 &&
      checkBigU trisI trisJ ancI banI banJ ui 5 &&
      checkBigU trisJ trisI ancJ banJ banI [] 3 &&
      checkSurv8Step trisI trisJ banI banJ ui [] 182) = true)
    {X : Finset (ZMod 546)} (hX : IsClique f {ci, cj} X) : X.card ≤ 7 := by
  classical
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨hW2i, hW1i⟩, hW2j⟩, hW1j⟩, hBi⟩, hBj⟩, hSi⟩ := hcert
  have hXswap : IsClique f {cj, ci} X := fun a ha b hb hab => by simpa [pair_comm] using hX a ha b hb hab
  have hsplit_i : ∀ x ∈ X,
      let Y := X.image (· - x)
      let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
      Xi.card ≤ 5 ∧ (Xi.card ≤ 3 ∨ ∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ Xi) := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hX x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    exact deg_split_zero hne hsym SI SJ hY h0 hBi (noW_of_certs hne hsym SI SJ hY h0 hW2i hW1i)
  have hdeg_j : ∀ x ∈ X, ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = cj).card ≤ 3 := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hXswap x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    exact (deg_split_zero hne.symm hsym SJ SI hY h0 hBj (noW_of_certs hne.symm hsym SJ SI hY h0 hW2j hW1j)).1
  have hdeg_eq : ∀ x ∈ X, ∀ col,
      ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = col).card =
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card := by
    intro x _ col
    have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = col).image (· - x) =
        (X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = col := by
      ext u; simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hne', hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne', hf⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne', hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne', hf⟩, rfl⟩
    rw [← himg, card_translate]
  -- Handshaking drops `1 + 5 + 3 = 9` to `≤ 8`!
  have hle8 : X.card ≤ 8 := by
    let b : Fin 6 → Nat := fun col => if col = ci then 5 else 3
    have hsum : ∑ col ∈ ({ci, cj} : Finset (Fin 6)), b col = 8 := by
      rw [sum_pair hne]; simp [b, hne.symm]
    have h := handshake_drop hsym hX b (fun x hx col hcol => by
      simp only [mem_insert, mem_singleton] at hcol
      rcases hcol with hcol | hcol
      · rw [hcol, ← hdeg_eq x hx ci]; simpa [b] using (hsplit_i x hx).1
      · rw [hcol, ← hdeg_eq x hx cj]; simpa [b, hne.symm] using hdeg_j x hx)
      (by rw [hsum]) (mem_insert_self ci {cj}) (by simp [b])
    rwa [hsum] at h
  have hne8 : X.card ≠ 8 := by
    intro h8
    apply card_ne_8_of_add182 (X := X) _ h8
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hX x
    have hY8 : Y.card = 8 := by rw [card_translate, h8]
    have h0Y : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    have hdeg_ge4 : ∀ x' ∈ X, ¬ ((X.image (· - x')).filter fun z => z ≠ 0 ∧ f z = ci).card ≤ 3 := by
      intro x' hx' hle3
      have hdj := hdeg_j x' hx'
      rw [hdeg_eq x' hx' ci] at hle3; rw [hdeg_eq x' hx' cj] at hdj
      have hun : (X.filter fun y => y ≠ x' ∧ f (y - x') = ci) ∪
          (X.filter fun y => y ≠ x' ∧ f (y - x') = cj) = X.erase x' := by
        ext y; simp only [mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hy, hne', _⟩ | ⟨hy, hne', _⟩) <;> exact ⟨hne', hy⟩
        · rintro ⟨hne', hy⟩
          have hmem := hX x' hx' y hy hne'.symm
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl ⟨hy, hne', h⟩
          · exact Or.inr ⟨hy, hne', h⟩
      have hdisj : Disjoint (X.filter fun y => y ≠ x' ∧ f (y - x') = ci)
          (X.filter fun y => y ≠ x' ∧ f (y - x') = cj) := by
        rw [disjoint_left]; intro y h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hc := card_union_of_disjoint hdisj
      rw [hun, card_erase_of_mem hx', h8] at hc
      omega
    have hAllBig : ∀ y ∈ Y,
        (∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - y)).filter (fun z => z ≠ 0 ∧ f z = ci)) ∨
        (∃ V ∈ ([] : List (List Nat)), ∀ v : Nat, v ∈ V ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - y)).filter (fun z => z ≠ 0 ∧ f z = cj)) := by
      intro y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hy
      have himg_eq : Y.image (· - (x' - x)) = X.image (· - x') := by
        ext z; simp only [mem_image, Y]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by abel⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w - x, ⟨w, hw, rfl⟩, by abel⟩
      rw [himg_eq]
      exact Or.inl ((hsplit_i x' hx').2.resolve_left (hdeg_ge4 x' hx'))
    obtain ⟨U0, hU0, hXi0⟩ := (hsplit_i x hx).2.resolve_left (hdeg_ge4 x hx)
    have hsurv := List.all_eq_true.mp hSi U0 hU0
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hsurv
    rcases hsurv with ⟨_, h182⟩ | hkill
    · have h182Y : (182 : ZMod 546) ∈ Y := (mem_filter.mp ((hXi0 182).mp h182).2).1
      obtain ⟨w, hwX, hw_eq⟩ := mem_image.mp h182Y
      have : x + 182 = w := by rw [← hw_eq]; abel
      rwa [this]
    · exfalso
      exact checkU0Killed8_sound hne hsym SI SJ hui_pw (by intro V hV; simp at hV) hY hY8 h0Y
        hAllBig hU0 hXi0 hkill
  omega

/-- Master `B ≤ 7` theorem for `AeAe_cl` (`deg_i ≤ 4, deg_j ≤ 3`, `step = 0` kills all `U0` at 8). -/
private theorem two_col_le_7_clean_j {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    {trisI : List Tri} {ancI : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI)
    (hnoJ : ∀ a b c : ZMod 546, a ≠ b → b ≠ c → a ≠ c →
      ¬ (f (b - a) = cj ∧ f (c - b) = cj ∧ f (c - a) = cj))
    (hbanJ : ∀ d ∈ banJ, ∀ x : ZMod 546, rep546 x.val = d → f x ≠ cj)
    {ui : List (List Nat)}
    (hui_pw : ∀ U ∈ ui, U.Pairwise (· < ·) ∧ ∀ v ∈ U, 0 < v ∧ v < 546)
    (hcert : (checkBigU trisI [] ancI banI banJ ui 4 &&
      checkSurv8Step trisI [] banI banJ ui [] 0) = true)
    {X : Finset (ZMod 546)} (hX : IsClique f {ci, cj} X) : X.card ≤ 7 := by
  classical
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨hBi, hSi⟩ := hcert
  have SJ : ColSpec f cj [] [] banJ :=
    ⟨fun a b c hab hbc hac h1 h2 h3 => (hnoJ a b c hab hbc hac ⟨h1, h2, h3⟩).elim,
     fun u v hu0 hv0 hlt h1 h2 h3 => (hnoJ 0 u v hu0.symm (fun h => by rw [h] at hlt; omega) hv0.symm
       ⟨by simpa using h1, h3, by simpa using h2⟩).elim,
     by intro p hp; simp at hp, hbanJ, fun Y hY => (B_clean1 hnoJ hY).trans (by decide)⟩
  have hsplit_i : ∀ x ∈ X,
      let Y := X.image (· - x)
      let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
      Xi.card ≤ 4 ∧ (Xi.card ≤ 3 ∨ ∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ Xi) := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hX x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    exact deg_split_zero hne hsym SI SJ hY h0 hBi (noW_of_clean_j hsym SI hnoJ hY)
  have hdeg_j : ∀ x ∈ X, (X.filter fun y => y ≠ x ∧ f (y - x) = cj).card ≤ 3 := by
    intro x _
    refine SI.max_cl _ ?_
    intro u hu v hv huv
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    have hmem := hX u hu'.1 v hv'.1 huv
    simp only [mem_insert, mem_singleton] at hmem
    exact mem_singleton.mpr (hmem.resolve_right fun hcj =>
      hnoJ x u v hu'.2.1.symm huv hv'.2.1.symm ⟨hu'.2.2, hcj, hv'.2.2⟩)
  have hdeg_eq : ∀ x ∈ X,
      ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = ci).card =
      (X.filter fun y => y ≠ x ∧ f (y - x) = ci).card := by
    intro x _
    have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = ci).image (· - x) =
        (X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = ci := by
      ext u; simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hne', hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne', hf⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne', hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne', hf⟩, rfl⟩
    rw [← himg, card_translate]
  have hle8 : X.card ≤ 8 := by
    let b : Fin 6 → Nat := fun col => if col = ci then 4 else 3
    have h := clique_cover_step hX b fun x hx col hcol => by
      simp only [mem_insert, mem_singleton] at hcol
      rcases hcol with hcol | hcol
      · rw [hcol, ← hdeg_eq x hx]; simpa [b] using (hsplit_i x hx).1
      · rw [hcol]; simpa [b, hne.symm] using hdeg_j x hx
    rw [sum_pair hne] at h; simp [b, hne.symm] at h; omega
  have hne8 : X.card ≠ 8 := by
    intro h8
    obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
    let Y := X.image (· - x0)
    have hY := isClique_translate hX x0
    have hY8 : Y.card = 8 := by rw [card_translate, h8]
    have h0Y : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x0, hx0, sub_self x0⟩
    have hdeg_ge4 : ∀ x' ∈ X, ¬ ((X.image (· - x')).filter fun z => z ≠ 0 ∧ f z = ci).card ≤ 3 := by
      intro x' hx' hle3
      have hdj := hdeg_j x' hx'
      rw [hdeg_eq x' hx'] at hle3
      have hun : (X.filter fun y => y ≠ x' ∧ f (y - x') = ci) ∪
          (X.filter fun y => y ≠ x' ∧ f (y - x') = cj) = X.erase x' := by
        ext y; simp only [mem_union, mem_filter, mem_erase]
        constructor
        · rintro (⟨hy, hne', _⟩ | ⟨hy, hne', _⟩) <;> exact ⟨hne', hy⟩
        · rintro ⟨hne', hy⟩
          have hmem := hX x' hx' y hy hne'.symm
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact Or.inl ⟨hy, hne', h⟩
          · exact Or.inr ⟨hy, hne', h⟩
      have hdisj : Disjoint (X.filter fun y => y ≠ x' ∧ f (y - x') = ci)
          (X.filter fun y => y ≠ x' ∧ f (y - x') = cj) := by
        rw [disjoint_left]; intro y h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hc := card_union_of_disjoint hdisj
      rw [hun, card_erase_of_mem hx', h8] at hc
      omega
    have hAllBig : ∀ y ∈ Y,
        (∃ U ∈ ui, ∀ v : Nat, v ∈ U ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - y)).filter (fun z => z ≠ 0 ∧ f z = ci)) ∨
        (∃ V ∈ ([] : List (List Nat)), ∀ v : Nat, v ∈ V ↔ v < 546 ∧ (v : ZMod 546) ∈ (Y.image (· - y)).filter (fun z => z ≠ 0 ∧ f z = cj)) := by
      intro y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hy
      have himg_eq : Y.image (· - (x' - x0)) = X.image (· - x') := by
        ext z; simp only [mem_image, Y]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, by abel⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w - x0, ⟨w, hw, rfl⟩, by abel⟩
      rw [himg_eq]
      exact Or.inl ((hsplit_i x' hx').2.resolve_left (hdeg_ge4 x' hx'))
    obtain ⟨U0, hU0, hXi0⟩ := (hsplit_i x0 hx0).2.resolve_left (hdeg_ge4 x0 hx0)
    have hkill := List.all_eq_true.mp hSi U0 hU0
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq, not_true_eq_false, false_and, false_or] at hkill
    exact checkU0Killed8_sound hne hsym SI SJ hui_pw (by intro V hV; simp at hV) hY hY8 h0Y
      hAllBig hU0 hXi0 hkill
  omega

/-- Special `B ≤ 10` theorem for `AeAe_BC` (`deg_0 ≤ 6` with unique 6-set `[65,117,182,364,429,481]`, `deg_1 ≤ 4`). -/
private theorem two_col_le_10_AeAe_BC {f : ZMod 546 → Fin 6} {ci cj : Fin 6} (hne : ci ≠ cj)
    (hsym : ∀ x ≠ 0, f (-x) = f x)
    (hf130 : f (130 : ZMod 546) = ci)
    {trisI trisJ : List Tri} {ancI ancJ : List (Nat × Nat)} {banI banJ : List Nat}
    (SI : ColSpec f ci trisI ancI banI) (SJ : ColSpec f cj trisJ ancJ banJ)
    (hcert : (checkNoW1 trisI trisJ ancI ancJ banI banJ 5 &&
      (allSublists (ancVerts ancI)).all (fun U =>
        if U.length != 6 then true
        else if U == uniq6_AeAe_BC then true
        else
          let f0 := sortUnique (U.map (cdiff 0 ·))
          let f1 := nonAncDiffs ancI U
          checkUnsatWith trisI trisJ banI banJ f0 f1 (insertSorted 0 U)) &&
      checkNoW1 trisJ trisI ancJ ancI banJ banI 4 &&
      checkBigU trisJ trisI ancJ banJ banI bigU_AeAe_BC_j 4) = true)
    {X : Finset (ZMod 546)} (hX : IsClique f {ci, cj} X) : X.card ≤ 10 := by
  classical
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨hW1i, hU6⟩, hW1j⟩, hBj⟩ := hcert
  have hXswap : IsClique f {cj, ci} X := fun a ha b hb hab => by simpa [pair_comm] using hX a ha b hb hab
  -- Side j: `deg_j ≤ 4`!
  have hdeg_j : ∀ x ∈ X, ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = cj).card ≤ 4 := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hXswap x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    let Xj := Y.filter (fun y => y ≠ 0 ∧ f y = cj)
    let U := Xj.filter (fun y => y.val ∈ ancVerts ancJ)
    let W := Xj.filter (fun y => y.val ∉ ancVerts ancJ)
    have hUW : U ∪ W = Xj := by
      ext y; simp only [mem_union, mem_filter, U, W]; by_cases h : y.val ∈ ancVerts ancJ <;> simp [h]
    have hdisj : Disjoint U W := by
      rw [disjoint_left]; intro y h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    by_cases hWne : W.Nonempty
    · have hW_cl : IsClique f {ci} W := fun a ha b hb hab =>
        mem_singleton.mpr (w_edge_cj hsym SJ hY hUW (fun w hw => (mem_filter.mp hw).2)
          (mem_union_right U ha) (mem_union_right U hb) hab (Or.inl ha))
      have hWle3 : W.card ≤ 3 := SI.max_cl W hW_cl
      have hWpos : 1 ≤ W.card := card_pos.mpr hWne
      change Xj.card ≤ 4
      rw [← hUW, card_union_of_disjoint hdisj]
      by_cases h1 : W.card = 1
      · have := noW1_sound hne.symm hsym SJ SI hY h0 hUW hdisj
          (fun u hu => (mem_filter.mp hu).2) (fun w hw => (mem_filter.mp hw).2) h1 (by decide) hW1j
        omega
      · by_cases h2 : W.card = 2
        · have := (noW2_bound hsym SJ SI hY hUW hdisj (fun w hw => (mem_filter.mp hw).2) h2).1
          omega
        · have h3 : W.card = 3 := by omega
          have hU0 : U = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro u hu
            have hK4 : IsClique f {ci} (insert u W) := by
              intro p hp q hq hpq
              simp only [mem_insert] at hp hq
              rcases hp with rfl | hp <;> rcases hq with rfl | hq
              · exact (hpq rfl).elim
              · exact mem_singleton.mpr (w_edge_cj hsym SJ hY hUW (fun w hw => (mem_filter.mp hw).2) (mem_union_left W hu) (mem_union_right U hq) hpq (Or.inr hq))
              · exact mem_singleton.mpr (w_edge_cj hsym SJ hY hUW (fun w hw => (mem_filter.mp hw).2) (mem_union_right U hp) (mem_union_left W hu) hpq (Or.inl hp))
              · exact hW_cl p hp q hq hpq
            have hle := SI.max_cl _ hK4
            rw [card_insert_of_notMem (disjoint_left.mp hdisj hu), h3] at hle; omega
          rw [hU0]; simp; omega
    · have hW0 : W = ∅ := not_nonempty_iff_eq_empty.mp hWne
      have hUXj : U = Xj := by rw [← hUW, hW0, union_empty]
      have hsub : ∀ u ∈ Xj, u.val ∈ ancVerts ancJ := fun u hu => (mem_filter.mp (show u ∈ U from hUXj.symm ▸ hu)).2
      exact (deg_split_zero hne.symm hsym SJ SI hY h0 hBj
        (fun U' W' hUW' _ _ hWout' hWne' => by
          obtain ⟨w, hw⟩ := hWne'
          have hwXj : w ∈ Xj := by
            change w ∈ (X.image (· - x)).filter (fun y => y ≠ 0 ∧ f y = cj)
            rw [← hUW']; exact mem_union_right U' hw
          exact (hWout' w hw (hsub w hwXj)).elim)).1
  -- Side i: `deg_0 ≤ 6`, and if `deg_0 = 6` then `X_0 = uniq6_AeAe_BC`!
  have hsplit_i : ∀ x ∈ X,
      let Y := X.image (· - x)
      let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
      Xi.card ≤ 6 ∧ (Xi.card ≤ 5 ∨ ∀ v : Nat, v ∈ uniq6_AeAe_BC ↔ v < 546 ∧ (v : ZMod 546) ∈ Xi) := by
    intro x hx
    let Y := X.image (· - x)
    have hY := isClique_translate hX x
    have h0 : (0 : ZMod 546) ∈ Y := mem_image.mpr ⟨x, hx, sub_self x⟩
    let Xi := Y.filter (fun y => y ≠ 0 ∧ f y = ci)
    let U := Xi.filter (fun y => y.val ∈ ancVerts ancI)
    let W := Xi.filter (fun y => y.val ∉ ancVerts ancI)
    have hUW : U ∪ W = Xi := by
      ext y; simp only [mem_union, mem_filter, U, W]; by_cases h : y.val ∈ ancVerts ancI <;> simp [h]
    have hdisj : Disjoint U W := by
      rw [disjoint_left]; intro y h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    by_cases hWne : W.Nonempty
    · have hle5 : Xi.card ≤ 5 := by
        have hW_cl : IsClique f {cj} W := fun a ha b hb hab =>
          mem_singleton.mpr (w_edge_cj hsym SI hY hUW (fun w hw => (mem_filter.mp hw).2)
            (mem_union_right U ha) (mem_union_right U hb) hab (Or.inl ha))
        have hWle3 : W.card ≤ 3 := SJ.max_cl W hW_cl
        have hWpos : 1 ≤ W.card := card_pos.mpr hWne
        rw [← hUW, card_union_of_disjoint hdisj]
        by_cases h1 : W.card = 1
        · have := noW1_sound hne hsym SI SJ hY h0 hUW hdisj
            (fun u hu => (mem_filter.mp hu).2) (fun w hw => (mem_filter.mp hw).2) h1 (by decide) hW1i
          omega
        · by_cases h2 : W.card = 2
          · have := (noW2_bound hsym SI SJ hY hUW hdisj (fun w hw => (mem_filter.mp hw).2) h2).1
            omega
          · have h3 : W.card = 3 := by omega
            have hU0 : U = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro u hu
              have hK4 : IsClique f {cj} (insert u W) := by
                intro p hp q hq hpq
                simp only [mem_insert] at hp hq
                rcases hp with rfl | hp <;> rcases hq with rfl | hq
                · exact (hpq rfl).elim
                · exact mem_singleton.mpr (w_edge_cj hsym SI hY hUW (fun w hw => (mem_filter.mp hw).2) (mem_union_left W hu) (mem_union_right U hq) hpq (Or.inr hq))
                · exact mem_singleton.mpr (w_edge_cj hsym SI hY hUW (fun w hw => (mem_filter.mp hw).2) (mem_union_right U hp) (mem_union_left W hu) hpq (Or.inl hp))
                · exact hW_cl p hp q hq hpq
              have hle := SJ.max_cl _ hK4
              rw [card_insert_of_notMem (disjoint_left.mp hdisj hu), h3] at hle; omega
            rw [hU0]; simp; omega
      change Xi.card ≤ 6 ∧ (Xi.card ≤ 5 ∨ _)
      exact ⟨by omega, Or.inl hle5⟩
    · have hW0 : W = ∅ := not_nonempty_iff_eq_empty.mp hWne
      have hUXi : U = Xi := by rw [← hUW, hW0, union_empty]
      have hXi_sub : ∀ u ∈ Xi, u.val ∈ ancVerts ancI := fun u hu => (mem_filter.mp (show u ∈ U from hUXi.symm ▸ hu)).2
      have hanc_lt' : ∀ p ∈ ancI, p.1 < 546 ∧ p.2 < 546 := fun p hp =>
        ⟨Nat.lt_trans (SI.anc_lt p hp).2.1 (SI.anc_lt p hp).2.2, (SI.anc_lt p hp).2.2⟩
      -- Any 6-subset `S ⊆ Xi` MUST equal `uniq6_AeAe_BC`!
      have h6_uniq : ∀ S : Finset (ZMod 546), S ⊆ Xi → S.card = 6 →
          ∀ v : Nat, v ∈ uniq6_AeAe_BC ↔ v < 546 ∧ (v : ZMod 546) ∈ S := by
        intro S hSsub hScard
        obtain ⟨hsub_mem, hsub_pw, hsub_len, hsub_iff⟩ :=
          subU_props hanc_lt' (fun u hu => hXi_sub u (hSsub hu))
        let subS := (ancVerts ancI).filter (fun (v : Nat) => decide ((v : ZMod 546) ∈ S))
        have hlen6 : subS.length = 6 := hsub_len.trans hScard
        have hchk := List.all_eq_true.mp hU6 subS hsub_mem
        have hne6 : (subS.length != 6) = false := by simp [hlen6]
        simp only [hne6, Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases heq : (subS == uniq6_AeAe_BC) = true
        · have heq' : subS = uniq6_AeAe_BC := beq_iff_eq.mp heq
          rw [← heq']; exact hsub_iff
        · exfalso
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hchk
          have hf0 : ∀ d ∈ sortUnique (subS.map (cdiff 0 ·)), ∀ z : ZMod 546, rep546 z.val = d → f z = ci := by
            intro d hd z hrz
            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortUnique _ _).mp hd)
            obtain ⟨hvlt, hvS⟩ := (hsub_iff v).mp hv
            have hvF := mem_filter.mp (hSsub hvS)
            exact f_of_cdiff_eq hsym (by decide) hvlt (fun h => hvF.2.1 (by rw [← h]; rfl)) (by simpa using hvF.2.2) hrz
          have hf1 : ∀ d ∈ nonAncDiffs ancI subS, ∀ z : ZMod 546, rep546 z.val = d → f z = cj := by
            intro d hd z hrz
            obtain ⟨u, hu, v, hv, hnot, rfl, hlt_fn⟩ := mem_nonAncDiffs hd
            have huv_lt : u < v := hlt_fn hsub_pw
            obtain ⟨hult, huS⟩ := (hsub_iff u).mp hu; obtain ⟨hvlt, hvS⟩ := (hsub_iff v).mp hv
            have huF := mem_filter.mp (hSsub huS); have hvF := mem_filter.mp (hSsub hvS)
            have hneZ : (u : ZMod 546) ≠ (v : ZMod 546) := fun h => by
              have := (zmod_cast_eq_iff hult hvlt).mp h; omega
            have hcol : f ((v : ZMod 546) - (u : ZMod 546)) = cj := by
              have hmem := hY (u : ZMod 546) huF.1 (v : ZMod 546) hvF.1 hneZ
              simp only [mem_insert, mem_singleton] at hmem
              refine hmem.resolve_left fun hci => hnot ?_
              have hp := SI.anc_ok (u : ZMod 546) (v : ZMod 546) huF.2.1 hvF.2.1
                (by rw [zmod_cast_val hult, zmod_cast_val hvlt]; exact huv_lt) huF.2.2 hvF.2.2 hci
              rwa [zmod_cast_val hult, zmod_cast_val hvlt] at hp
            exact f_of_cdiff_eq hsym hult hvlt (Nat.ne_of_lt huv_lt) hcol hrz
          exact checkUnsatWith_sound hne hY hsym SI.tri_ok SJ.tri_ok SI.ban_ok SJ.ban_ok hf0 hf1
            (fun v hv => by rcases (mem_insertSorted _ _ _).mp hv with rfl | hv; decide; exact ((hsub_iff v).mp hv).1)
            (nodup_of_pairwise_lt (pairwise_lt_insertSorted 0 hsub_pw))
            (fun v hv => by rcases (mem_insertSorted _ _ _).mp hv with rfl | hv; rw [Nat.cast_zero]; exact h0; exact (mem_filter.mp (hSsub ((hsub_iff v).mp hv).2)).1)
            hchk
      have hle6 : Xi.card ≤ 6 := by
        by_contra hgt6
        obtain ⟨S7, hS7sub, hS7card⟩ := Finset.exists_subset_card_eq (by omega : 7 ≤ Xi.card)
        obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < S7.card)
        obtain ⟨b, hb⟩ := card_pos.mp (by rw [card_erase_of_mem ha, hS7card]; omega : 0 < (S7.erase a).card)
        have hba : b ≠ a := (mem_erase.mp hb).1
        have hbS7 : b ∈ S7 := (mem_erase.mp hb).2
        have heqa := h6_uniq (S7.erase a) ((erase_subset a S7).trans hS7sub) (by rw [card_erase_of_mem ha, hS7card])
        have heqb := h6_uniq (S7.erase b) ((erase_subset b S7).trans hS7sub) (by rw [card_erase_of_mem hbS7, hS7card])
        have ha_in : a.val ∈ uniq6_AeAe_BC := (heqb a.val).mpr ⟨a.val_lt, by
          rw [ZMod.natCast_zmod_val]; exact mem_erase.mpr ⟨hba.symm, ha⟩⟩
        have ha_not := ((heqa a.val).mp ha_in).2
        rw [ZMod.natCast_zmod_val] at ha_not
        exact (mem_erase.mp ha_not).1 rfl
      by_cases hle5 : Xi.card ≤ 5
      · exact ⟨hle6, Or.inl hle5⟩
      · exact ⟨hle6, Or.inr (h6_uniq Xi (Subset.refl Xi) (by omega))⟩
  have hdeg_eq : ∀ x ∈ X, ∀ col,
      ((X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = col).card =
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card := by
    intro x _ col
    have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = col).image (· - x) =
        (X.image (· - x)).filter fun y => y ≠ 0 ∧ f y = col := by
      ext u; simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hne', hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne', hf⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne', hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne', hf⟩, rfl⟩
    rw [← himg, card_translate]
  have hle11 : X.card ≤ 11 := by
    let b : Fin 6 → Nat := fun col => if col = ci then 6 else 4
    have h := clique_cover_step hX b fun x hx col hcol => by
      simp only [mem_insert, mem_singleton] at hcol
      rcases hcol with hcol | hcol
      · rw [hcol, ← hdeg_eq x hx ci]; simpa [b] using (hsplit_i x hx).1
      · rw [hcol, ← hdeg_eq x hx cj]; simpa [b, hne.symm] using hdeg_j x hx
    rw [sum_pair hne] at h; simp [b, hne.symm] at h; omega
  by_contra hgt10
  have h11 : X.card = 11 := by omega
  -- Every `x ∈ X` has `deg_0(x) = 6`, hence `X_0(x) = x + uniq6_AeAe_BC`!
  have hall6 : ∀ x ∈ X, ∀ v : Nat, v ∈ uniq6_AeAe_BC ↔
      v < 546 ∧ (v : ZMod 546) ∈ (X.image (· - x)).filter (fun y => y ≠ 0 ∧ f y = ci) := by
    intro x hx
    refine (hsplit_i x hx).2.resolve_left ?_
    intro hle5
    have hdj := hdeg_j x hx
    rw [hdeg_eq x hx ci] at hle5; rw [hdeg_eq x hx cj] at hdj
    have hun : (X.filter fun y => y ≠ x ∧ f (y - x) = ci) ∪
        (X.filter fun y => y ≠ x ∧ f (y - x) = cj) = X.erase x := by
      ext y; simp only [mem_union, mem_filter, mem_erase]
      constructor
      · rintro (⟨hy, hne', _⟩ | ⟨hy, hne', _⟩) <;> exact ⟨hne', hy⟩
      · rintro ⟨hne', hy⟩
        have hmem := hX x hx y hy hne'.symm
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h | h
        · exact Or.inl ⟨hy, hne', h⟩
        · exact Or.inr ⟨hy, hne', h⟩
    have hdisj : Disjoint (X.filter fun y => y ≠ x ∧ f (y - x) = ci)
        (X.filter fun y => y ≠ x ∧ f (y - x) = cj) := by
      rw [disjoint_left]; intro y h1 h2; exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    have hc := card_union_of_disjoint hdisj
    rw [hun, card_erase_of_mem hx, h11] at hc
    omega
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
  have h65_in : (65 : ZMod 546) ∈ X.image (· - x0) :=
    (mem_filter.mp ((hall6 x0 hx0 65).mp (by decide)).2).1
  obtain ⟨x1, hx1, hx1_eq⟩ := mem_image.mp h65_in
  have hx1_val : x1 = x0 + 65 := by rw [← hx1_eq]; abel
  have h65_in1 : (65 : ZMod 546) ∈ X.image (· - x1) :=
    (mem_filter.mp ((hall6 x1 hx1 65).mp (by decide)).2).1
  obtain ⟨x2, hx2, hx2_eq⟩ := mem_image.mp h65_in1
  have hx2_eq' : x2 - x0 = (130 : ZMod 546) := by
    have : x2 - x0 = (x2 - x1) + (x1 - x0) := by abel
    rw [this, hx2_eq, hx1_eq]; decide
  have h130_in : (130 : ZMod 546) ∈ (X.image (· - x0)).filter (fun y => y ≠ 0 ∧ f y = ci) :=
    mem_filter.mpr ⟨mem_image.mpr ⟨x2, hx2, hx2_eq'⟩, by decide, hf130⟩
  have h130_mem : 130 ∈ uniq6_AeAe_BC := (hall6 x0 hx0 130).mpr ⟨by decide, h130_in⟩
  exact absurd h130_mem (by decide)

/-! ### Generic 5-colour DP contradiction engine (`five_col_contradiction`) -/

private theorem card_even_of_neg_inv {S : Finset (ZMod 546)}
    (h0 : (0 : ZMod 546) ∉ S) (h273 : (273 : ZMod 546) ∉ S)
    (hsym : ∀ x ∈ S, -x ∈ S) : S.card % 2 = 0 := by
  classical
  let Slo := S.filter fun x => x.val < 273
  let Shi := S.filter fun x => 273 < x.val
  have hun : Slo ∪ Shi = S := by
    ext x; simp only [mem_union, mem_filter, Slo, Shi]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hx273 : x.val ≠ 273 := fun h =>
        h273 ((ZMod.val_injective 546 (show x.val = (273 : ZMod 546).val from h)) ▸ hx)
      rcases lt_or_gt_of_ne hx273 with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint Slo Shi := by
    rw [disjoint_left]; intro x h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have heq : Shi.card = Slo.card := by
    have himg : Slo.image (fun x => -x) = Shi := by
      ext y; simp only [mem_image, mem_filter, Slo, Shi]
      constructor
      · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
        have hx0 : x ≠ 0 := fun h => h0 (h ▸ hx)
        have hnv : (-x).val = 546 - x.val := by rw [ZMod.neg_val]; simp [hx0]
        have hxpos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hx0)
        exact ⟨hsym x hx, by omega⟩
      · rintro ⟨hy, hgt⟩
        refine ⟨-y, ⟨hsym y hy, ?_⟩, neg_neg y⟩
        have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
        have hnv : (-y).val = 546 - y.val := by rw [ZMod.neg_val]; simp [hy0]
        have hylt : y.val < 546 := y.val_lt
        omega
    rw [← himg, card_image_of_injective _ neg_injective]
  have htot : S.card = Slo.card + Shi.card := by rw [← hun, card_union_of_disjoint hdisj]
  omega

private def hsDrop (tot : Nat) (hasOdd : Bool) : Nat :=
  if tot % 2 == 1 && hasOdd then tot - 1 else tot

private def dpCap3 (clen : Fin 5 → Nat) (b2 : Fin 5 → Fin 5 → Nat) (i j k : Fin 5) : Nat :=
  let d1 := clen i + b2 j k
  let d2 := clen j + b2 i k
  let d3 := clen k + b2 i j
  hsDrop (1 + d1 + d2 + d3) (d1 % 2 == 1 || d2 % 2 == 1 || d3 % 2 == 1)

private def dpCap4 (clen : Fin 5 → Nat) (b2 : Fin 5 → Fin 5 → Nat) (i j k l : Fin 5) : Nat :=
  let d1 := clen i + dpCap3 clen b2 j k l
  let d2 := clen j + dpCap3 clen b2 i k l
  let d3 := clen k + dpCap3 clen b2 i j l
  let d4 := clen l + dpCap3 clen b2 i j k
  hsDrop (1 + d1 + d2 + d3 + d4) (d1 % 2 == 1 || d2 % 2 == 1 || d3 % 2 == 1 || d4 % 2 == 1)

private def dpDeg5 (clen : Fin 5 → Nat) (b2 : Fin 5 → Fin 5 → Nat) : Fin 5 → Nat
  | 0 => clen 0 + dpCap4 clen b2 1 2 3 4
  | 1 => clen 1 + dpCap4 clen b2 0 2 3 4
  | 2 => clen 2 + dpCap4 clen b2 0 1 3 4
  | 3 => clen 3 + dpCap4 clen b2 0 1 2 4
  | 4 => clen 4 + dpCap4 clen b2 0 1 2 3

private def dpNegCap5 (clen : Fin 5 → Nat) (b2 : Fin 5 → Fin 5 → Nat) : Nat :=
  let d := dpDeg5 clen b2
  let evenSum := (d 0 - d 0 % 2) + (d 1 - d 1 % 2) + (d 2 - d 2 % 2) + (d 3 - d 3 % 2) + (d 4 - d 4 % 2)
  let hasOdd := d 0 % 2 == 1 || d 1 % 2 == 1 || d 2 % 2 == 1 || d 3 % 2 == 1 || d 4 % 2 == 1
  if hasOdd then evenSum + 2 else evenSum

private theorem clique3_le_dpCap3 {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    {cols : Fin 5 → Fin 6} (hinj : Function.Injective cols)
    {clen : Fin 5 → Nat} {b2 : Fin 5 → Fin 5 → Nat}
    (hcov : ∀ (i : Fin 5) (A : Finset (Fin 6)) (X : Finset (ZMod 546)) (x : ZMod 546) (m : Nat),
      IsClique f A X → (∀ Y, IsClique f (A.erase (cols i)) Y → Y.card ≤ m) →
      (X.filter fun y => y ≠ x ∧ f (y - x) = cols i).card ≤ clen i + m)
    (hb2 : ∀ i j : Fin 5, i ≠ j → ∀ X, IsClique f {cols i, cols j} X → X.card ≤ b2 i j)
    {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {X : Finset (ZMod 546)} (hX : IsClique f {cols i, cols j, cols k} X) :
    X.card ≤ dpCap3 clen b2 i j k := by
  classical
  let d1 := clen i + b2 j k
  let d2 := clen j + b2 i k
  let d3 := clen k + b2 i j
  let b : Fin 6 → Nat := fun col => if col = cols i then d1 else if col = cols j then d2 else d3
  have hci : cols i ≠ cols j := fun h => hij (hinj h)
  have hck : cols i ≠ cols k := fun h => hik (hinj h)
  have hjk' : cols j ≠ cols k := fun h => hjk (hinj h)
  have hdeg : ∀ x ∈ X, ∀ col ∈ ({cols i, cols j, cols k} : Finset (Fin 6)),
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤ b col := by
    intro x _ col hcol
    simp only [mem_insert, mem_singleton] at hcol
    rcases hcol with hcol | hcol | hcol
    · rw [hcol]; simp only [b, ↓reduceIte]
      refine hcov i _ X x (b2 j k) hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k} : Finset (Fin 6)).erase (cols i) = {cols j, cols k} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact hb2 j k hjk Y hY
    · rw [hcol]; simp only [b, hci.symm, ↓reduceIte]
      refine hcov j _ X x (b2 i k) hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k} : Finset (Fin 6)).erase (cols j) = {cols i, cols k} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact hb2 i k hik Y hY
    · rw [hcol]; simp only [b, hck.symm, hjk'.symm, ↓reduceIte]
      refine hcov k _ X x (b2 i j) hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k} : Finset (Fin 6)).erase (cols k) = {cols i, cols j} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact hb2 i j hij Y hY
  have hsum : ∑ col ∈ ({cols i, cols j, cols k} : Finset (Fin 6)), b col = d1 + d2 + d3 := by
    rw [sum_insert (by simp [hci, hck]), sum_pair hjk']
    simp [b, hci.symm, hck.symm, hjk'.symm]; omega
  have hbase := clique_cover_step hX b hdeg
  rw [hsum] at hbase
  unfold dpCap3 hsDrop
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    have hodd_tot : (1 + ∑ col ∈ ({cols i, cols j, cols k} : Finset (Fin 6)), b col) % 2 = 1 := by
      rw [hsum]; omega
    rcases hcond.2 with (h1 | h2) | h3
    · have := handshake_drop (col₀ := cols i) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, ↓reduceIte]; exact h1); rw [hsum] at this; omega
    · have := handshake_drop (col₀ := cols j) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, hci.symm, ↓reduceIte]; exact h2); rw [hsum] at this; omega
    · have := handshake_drop (col₀ := cols k) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, hck.symm, hjk'.symm, ↓reduceIte]; exact h3); rw [hsum] at this; omega
  · omega

private theorem clique4_le_dpCap4 {f : ZMod 546 → Fin 6} (hsym : ∀ x ≠ 0, f (-x) = f x)
    {cols : Fin 5 → Fin 6} (hinj : Function.Injective cols)
    {clen : Fin 5 → Nat} {b2 : Fin 5 → Fin 5 → Nat}
    (hcov : ∀ (i : Fin 5) (A : Finset (Fin 6)) (X : Finset (ZMod 546)) (x : ZMod 546) (m : Nat),
      IsClique f A X → (∀ Y, IsClique f (A.erase (cols i)) Y → Y.card ≤ m) →
      (X.filter fun y => y ≠ x ∧ f (y - x) = cols i).card ≤ clen i + m)
    (hb2 : ∀ i j : Fin 5, i ≠ j → ∀ X, IsClique f {cols i, cols j} X → X.card ≤ b2 i j)
    {i j k l : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {X : Finset (ZMod 546)} (hX : IsClique f {cols i, cols j, cols k, cols l} X) :
    X.card ≤ dpCap4 clen b2 i j k l := by
  classical
  let d1 := clen i + dpCap3 clen b2 j k l
  let d2 := clen j + dpCap3 clen b2 i k l
  let d3 := clen k + dpCap3 clen b2 i j l
  let d4 := clen l + dpCap3 clen b2 i j k
  let b : Fin 6 → Nat := fun col =>
    if col = cols i then d1 else if col = cols j then d2 else if col = cols k then d3 else d4
  have hci : cols i ≠ cols j := fun h => hij (hinj h)
  have hck : cols i ≠ cols k := fun h => hik (hinj h)
  have hcl : cols i ≠ cols l := fun h => hil (hinj h)
  have hjk' : cols j ≠ cols k := fun h => hjk (hinj h)
  have hjl' : cols j ≠ cols l := fun h => hjl (hinj h)
  have hkl' : cols k ≠ cols l := fun h => hkl (hinj h)
  have hdeg : ∀ x ∈ X, ∀ col ∈ ({cols i, cols j, cols k, cols l} : Finset (Fin 6)),
      (X.filter fun y => y ≠ x ∧ f (y - x) = col).card ≤ b col := by
    intro x _ col hcol
    simp only [mem_insert, mem_singleton] at hcol
    rcases hcol with hcol | hcol | hcol | hcol
    · rw [hcol]; simp only [b, ↓reduceIte]
      refine hcov i _ X x _ hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k, cols l} : Finset (Fin 6)).erase (cols i) = {cols j, cols k, cols l} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact clique3_le_dpCap3 hsym hinj hcov hb2 hjk hjl hkl hY
    · rw [hcol]; simp only [b, hci.symm, ↓reduceIte]
      refine hcov j _ X x _ hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k, cols l} : Finset (Fin 6)).erase (cols j) = {cols i, cols k, cols l} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact clique3_le_dpCap3 hsym hinj hcov hb2 hik hil hkl hY
    · rw [hcol]; simp only [b, hck.symm, hjk'.symm, ↓reduceIte]
      refine hcov k _ X x _ hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k, cols l} : Finset (Fin 6)).erase (cols k) = {cols i, cols j, cols l} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact clique3_le_dpCap3 hsym hinj hcov hb2 hij hil hjl hY
    · rw [hcol]; simp only [b, hcl.symm, hjl'.symm, hkl'.symm, ↓reduceIte]
      refine hcov l _ X x _ hX (fun Y hY => ?_)
      have heq : ({cols i, cols j, cols k, cols l} : Finset (Fin 6)).erase (cols l) = {cols i, cols j, cols k} := by
        ext u; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [heq] at hY; exact clique3_le_dpCap3 hsym hinj hcov hb2 hij hik hjk hY
  have hsum : ∑ col ∈ ({cols i, cols j, cols k, cols l} : Finset (Fin 6)), b col = d1 + d2 + d3 + d4 := by
    rw [sum_insert (by simp [hci, hck, hcl]), sum_insert (by simp [hjk', hjl']), sum_pair hkl']
    simp [b, hci.symm, hck.symm, hcl.symm, hjk'.symm, hjl'.symm, hkl'.symm]; omega
  have hbase := clique_cover_step hX b hdeg
  rw [hsum] at hbase
  unfold dpCap4 hsDrop
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
    have hodd_tot : (1 + ∑ col ∈ ({cols i, cols j, cols k, cols l} : Finset (Fin 6)), b col) % 2 = 1 := by
      rw [hsum]; omega
    rcases hcond.2 with ((h1 | h2) | h3) | h4
    · have := handshake_drop (col₀ := cols i) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, ↓reduceIte]; exact h1); rw [hsum] at this; omega
    · have := handshake_drop (col₀ := cols j) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, hci.symm, ↓reduceIte]; exact h2); rw [hsum] at this; omega
    · have := handshake_drop (col₀ := cols k) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, hck.symm, hjk'.symm, ↓reduceIte]; exact h3); rw [hsum] at this; omega
    · have := handshake_drop (col₀ := cols l) hsym hX b hdeg hodd_tot (by simp) (by simp only [b, hcl.symm, hjl'.symm, hkl'.symm, ↓reduceIte]; exact h4); rw [hsum] at this; omega
  · omega

/-- Master 5-colour negation-parity contradiction theorem: `dpNegCap5 clen b2 < 546 → False`. -/
private theorem five_col_contradiction {f : ZMod 546 → Fin 6} {L : Fin 6}
    (hsym : ∀ x ≠ 0, f (-x) = f x) (havoidL : ∀ x ≠ 0, f x ≠ L)
    {cols : Fin 5 → Fin 6} (hinj : Function.Injective cols) (hneL : ∀ i, cols i ≠ L)
    {clen : Fin 5 → Nat} {b2 : Fin 5 → Fin 5 → Nat}
    (hcov : ∀ (i : Fin 5) (A : Finset (Fin 6)) (X : Finset (ZMod 546)) (x : ZMod 546) (m : Nat),
      IsClique f A X → (∀ Y, IsClique f (A.erase (cols i)) Y → Y.card ≤ m) →
      (X.filter fun y => y ≠ x ∧ f (y - x) = cols i).card ≤ clen i + m)
    (hb2 : ∀ i j : Fin 5, i ≠ j → ∀ X, IsClique f {cols i, cols j} X → X.card ≤ b2 i j)
    (hcap : dpNegCap5 clen b2 < 546) : False := by
  classical
  let F : Finset (Fin 6) := {cols 0, cols 1, cols 2, cols 3, cols 4}
  have hF_eq : F = univ.erase L := by
    have hcard : F.card = 5 := by
      have hne : ∀ a b : Fin 5, a ≠ b → cols a ≠ cols b := fun a b h heq => h (hinj heq)
      simp only [F]
      rw [card_insert_of_notMem (by simp [hne 0 1, hne 0 2, hne 0 3, hne 0 4]),
          card_insert_of_notMem (by simp [hne 1 2, hne 1 3, hne 1 4]),
          card_insert_of_notMem (by simp [hne 2 3, hne 2 4]),
          card_pair (hne 3 4 (by decide))]
    have hsub : F ⊆ univ.erase L := by
      intro u hu
      simp only [F, mem_insert, mem_singleton] at hu
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> exact hneL _
    exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_univ L), card_univ, Fintype.card_fin]; omega)
  have hUcl : IsClique f F univ := fun x _ y _ hxy => by
    rw [hF_eq]; exact mem_erase.mpr ⟨havoidL _ (sub_ne_zero.mpr hxy.symm), mem_univ _⟩
  let D (i : Fin 5) : Finset (ZMod 546) := (univ : Finset (ZMod 546)).filter fun y => y ≠ 0 ∧ f y = cols i
  have hD_le : ∀ i : Fin 5, (D i).card ≤ dpDeg5 clen b2 i := by
    intro i
    have hne : ∀ a b : Fin 5, a ≠ b → cols a ≠ cols b := fun a b h heq => h (hinj heq)
    fin_cases i
    · have h := hcov 0 F univ 0 (dpCap4 clen b2 1 2 3 4) hUcl (fun Y hY => by
        have heq : F.erase (cols 0) = {cols 1, cols 2, cols 3, cols 4} := by
          ext u; simp only [F, mem_erase, mem_insert, mem_singleton]
          have := hne 0 1; have := hne 0 2; have := hne 0 3; have := hne 0 4; grind
        rw [heq] at hY; exact clique4_le_dpCap4 hsym hinj hcov hb2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hY)
      simpa [D, dpDeg5] using h
    · have h := hcov 1 F univ 0 (dpCap4 clen b2 0 2 3 4) hUcl (fun Y hY => by
        have heq : F.erase (cols 1) = {cols 0, cols 2, cols 3, cols 4} := by
          ext u; simp only [F, mem_erase, mem_insert, mem_singleton]
          have := hne 0 1; have := hne 1 2; have := hne 1 3; have := hne 1 4; grind
        rw [heq] at hY; exact clique4_le_dpCap4 hsym hinj hcov hb2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hY)
      simpa [D, dpDeg5] using h
    · have h := hcov 2 F univ 0 (dpCap4 clen b2 0 1 3 4) hUcl (fun Y hY => by
        have heq : F.erase (cols 2) = {cols 0, cols 1, cols 3, cols 4} := by
          ext u; simp only [F, mem_erase, mem_insert, mem_singleton]
          have := hne 0 2; have := hne 1 2; have := hne 2 3; have := hne 2 4; grind
        rw [heq] at hY; exact clique4_le_dpCap4 hsym hinj hcov hb2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hY)
      simpa [D, dpDeg5] using h
    · have h := hcov 3 F univ 0 (dpCap4 clen b2 0 1 2 4) hUcl (fun Y hY => by
        have heq : F.erase (cols 3) = {cols 0, cols 1, cols 2, cols 4} := by
          ext u; simp only [F, mem_erase, mem_insert, mem_singleton]
          have := hne 0 3; have := hne 1 3; have := hne 2 3; have := hne 3 4; grind
        rw [heq] at hY; exact clique4_le_dpCap4 hsym hinj hcov hb2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hY)
      simpa [D, dpDeg5] using h
    · have h := hcov 4 F univ 0 (dpCap4 clen b2 0 1 2 3) hUcl (fun Y hY => by
        have heq : F.erase (cols 4) = {cols 0, cols 1, cols 2, cols 3} := by
          ext u; simp only [F, mem_erase, mem_insert, mem_singleton]
          have := hne 0 4; have := hne 1 4; have := hne 2 4; have := hne 3 4; grind
        rw [heq] at hY; exact clique4_le_dpCap4 hsym hinj hcov hb2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hY)
      simpa [D, dpDeg5] using h
  have hD_even : ∀ i : Fin 5, f 273 ≠ cols i → (D i).card % 2 = 0 := by
    intro i h273
    apply card_even_of_neg_inv (by simp [D]) (by simp [D, h273])
    intro x hx; have hx' := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr hx'.2.1, ?_⟩
    rw [hsym _ hx'.2.1]; exact hx'.2.2
  have hD_odd : ∀ i : Fin 5, f 273 = cols i → (D i).card % 2 = 1 := by
    intro i h273
    have hmem : (273 : ZMod 546) ∈ D i := mem_filter.mpr ⟨mem_univ _, by decide, h273⟩
    have hev : ((D i).erase 273).card % 2 = 0 := by
      apply card_even_of_neg_inv (by simp [D]) (by simp)
      intro x hx
      have hx' := mem_erase.mp hx; have hxF := mem_filter.mp hx'.2
      refine mem_erase.mpr ⟨fun h => hx'.1 (by
        have hneg273 : -(273 : ZMod 546) = 273 := by decide
        have := congrArg (fun z : ZMod 546 => -z) h
        simpa [hneg273] using this),
        mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr hxF.2.1, by rw [hsym _ hxF.2.1]; exact hxF.2.2⟩⟩
    have hc := card_erase_of_mem hmem
    have hpos : 0 < (D i).card := card_pos.mpr ⟨273, hmem⟩
    omega
  have hsum545 : (D 0).card + (D 1).card + (D 2).card + (D 3).card + (D 4).card = 545 := by
    have hpart : ((univ : Finset (ZMod 546)).erase 0).card = ∑ i : Fin 5, (D i).card := by
      rw [← card_biUnion]
      · apply congrArg Finset.card; ext y
        simp only [mem_biUnion, mem_univ, true_and, mem_filter, mem_erase, D]
        constructor
        · rintro ⟨hy0, _⟩
          have hmem : f y ∈ F := hF_eq ▸ mem_erase.mpr ⟨havoidL y hy0, mem_univ _⟩
          simp only [F, mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h | h | h
          · exact ⟨0, hy0, h⟩
          · exact ⟨1, hy0, h⟩
          · exact ⟨2, hy0, h⟩
          · exact ⟨3, hy0, h⟩
          · exact ⟨4, hy0, h⟩
        · rintro ⟨_, hy0, _⟩; exact ⟨hy0, trivial⟩
      · intro i _ j _ hij
        exact Finset.disjoint_left.mpr fun y h1 h2 =>
          hij (hinj ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))
    have hcard : ((univ : Finset (ZMod 546)).erase 0).card = 545 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    rw [hcard, Fin.sum_univ_five] at hpart
    omega
  have h273_in : ∃ i0 : Fin 5, f 273 = cols i0 := by
    have hmem : f 273 ∈ F := hF_eq ▸ mem_erase.mpr ⟨havoidL 273 (by decide), mem_univ _⟩
    simp only [F, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  obtain ⟨i0, hi0⟩ := h273_in
  have hle_ev : ∀ i : Fin 5, i ≠ i0 → (D i).card ≤ dpDeg5 clen b2 i - dpDeg5 clen b2 i % 2 := by
    intro i hi
    have h1 := hD_le i
    have h2 := hD_even i (fun h => hi (hinj (h.symm.trans hi0)))
    omega
  have h0 := hD_le 0; have h1 := hD_le 1; have h2 := hD_le 2; have h3 := hD_le 3; have h4 := hD_le 4
  have hodd0 := hD_odd i0 hi0
  unfold dpNegCap5 at hcap
  dsimp only at hcap
  split_ifs at hcap with hhas
  · fin_cases i0
    · have := hle_ev 1 (by decide); have := hle_ev 2 (by decide); have := hle_ev 3 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 2 (by decide); have := hle_ev 3 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 1 (by decide); have := hle_ev 3 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 1 (by decide); have := hle_ev 2 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 1 (by decide); have := hle_ev 2 (by decide); have := hle_ev 3 (by decide); omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hhas
    fin_cases i0
    · have := hle_ev 1 (by decide); have := hle_ev 2 (by decide); have := hle_ev 3 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 2 (by decide); have := hle_ev 3 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 1 (by decide); have := hle_ev 3 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 1 (by decide); have := hle_ev 2 (by decide); have := hle_ev 4 (by decide); omega
    · have := hle_ev 0 (by decide); have := hle_ev 1 (by decide); have := hle_ev 2 (by decide); have := hle_ev 3 (by decide); omega

/-! ## Section 5: 12-partition dispatch and public `no_signature905` theorem -/

private theorem bigU_pw_check (ls : List (List Nat))
    (h : ls.all (fun U => U.Pairwise (· < ·) && U.all (fun v => decide (0 < v && v < 546))) = true) :
    ∀ U ∈ ls, U.Pairwise (· < ·) ∧ ∀ v ∈ U, 0 < v ∧ v < 546 := by
  intro U hU
  have h1 := List.all_eq_true.mp h U hU
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h1
  exact ⟨h1.1, fun v hv => by simpa [Bool.and_eq_true] using h1.2 v hv⟩

private theorem anc_lt_check (anc : List (Nat × Nat))
    (h : anc.all (fun p => decide (0 < p.1 && p.1 < p.2 && p.2 < 546)) = true) :
    ∀ p ∈ anc, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 546 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [decide_eq_true_eq, Bool.and_eq_true] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

/-- Unpack remaining colours of `Fin 6` (sizes 1, 2, or 3). -/
private theorem fin6_rem3 {x y z : Fin 6} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b d : Fin 6, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      ∀ u, u ∈ ({a, b, d} : Finset (Fin 6)) → u ≠ x ∧ u ≠ y ∧ u ≠ z := by
  classical
  let rem : Finset (Fin 6) := ((univ : Finset (Fin 6)).erase x).erase y |>.erase z
  have hcard : rem.card = 3 := by simp [rem, card_erase_of_mem, hxy.symm, hxz.symm, hyz.symm]
  obtain ⟨a, b, d, hab, had, hbd, heq⟩ := card_eq_three.mp hcard
  refine ⟨a, b, d, hab, had, hbd, fun u hu => ?_⟩
  have hu' := heq ▸ hu
  simp only [rem, mem_erase, mem_univ, and_true] at hu'
  exact ⟨hu'.2.2, hu'.2.1, hu'.1⟩

private theorem fin6_rem2 {x y z w : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    ∃ a b : Fin 6, a ≠ b ∧
      ∀ u, u ∈ ({a, b} : Finset (Fin 6)) → u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ u ≠ w := by
  classical
  let rem : Finset (Fin 6) := (((univ : Finset (Fin 6)).erase x).erase y).erase z |>.erase w
  have hcard : rem.card = 2 := by
    simp [rem, card_erase_of_mem, hxy.symm, hxz.symm, hxw.symm, hyz.symm, hyw.symm, hzw.symm]
  obtain ⟨a, b, hab, heq⟩ := card_eq_two.mp hcard
  refine ⟨a, b, hab, fun u hu => ?_⟩
  have hu' := heq ▸ hu
  simp only [rem, mem_erase, mem_univ, and_true] at hu'
  exact ⟨hu'.2.2.2, hu'.2.2.1, hu'.2.1, hu'.1⟩

private theorem fin6_rem1 {x y z w t : Fin 6}
    (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : x ≠ t)
    (h5 : y ≠ z) (h6 : y ≠ w) (h7 : y ≠ t) (h8 : z ≠ w) (h9 : z ≠ t) (h10 : w ≠ t) :
    ∃ a : Fin 6, a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ a ≠ w ∧ a ≠ t := by
  classical
  let rem : Finset (Fin 6) := ((((univ : Finset (Fin 6)).erase x).erase y).erase z).erase w |>.erase t
  have hcard : rem.card = 1 := by
    simp [rem, card_erase_of_mem, h1.symm, h2.symm, h3.symm, h4.symm,
      h5.symm, h6.symm, h7.symm, h8.symm, h9.symm, h10.symm]
  obtain ⟨a, heq⟩ := card_eq_one.mp hcard
  have ha : a ∈ rem := heq ▸ mem_singleton_self a
  simp only [rem, mem_erase, mem_univ, and_true] at ha
  exact ⟨a, ha.2.2.2.2, ha.2.2.2.1, ha.2.2.1, ha.2.1, ha.1⟩

/-- Helper to build `ColSpec` from `Sig905Data` and simple colour non-equalities. -/
private theorem mkColSpec_of_S {c : Nat → Fin 6} (S : Sig905Data c) {col : Fin 6}
    {tris : List Tri} {anc : List (Nat × Nat)} {ban : List Nat}
    (hA : col = c 481 → triA ∈ tris ∧ (∀ p ∈ ancA, p ∈ anc))
    (hB : col = c 312 → triB ∈ tris ∧ (∀ p ∈ ancB, p ∈ anc))
    (hC : col = c 299 → triC ∈ tris ∧ (∀ p ∈ ancC, p ∈ anc))
    (hE : col = c 182 → triE ∈ tris ∧ (∀ p ∈ ancE, p ∈ anc))
    (hAe : col = c 481 → col = c 182 → c 117 = c 182 → triAe ∈ tris ∧ (∀ p ∈ ancAe, p ∈ anc))
    (hanc_lt : ∀ p ∈ anc, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 546)
    (hban : ∀ d ∈ ban, ∀ x : ZMod 546, rep546 x.val = d → proj c x ≠ col)
    (hmax : ∀ Y : Finset (ZMod 546), IsClique (proj c) {col} Y → Y.card ≤ 3) :
    ColSpec (proj c) col tris anc ban := by
  refine ⟨?_, ?_, hanc_lt, hban, hmax⟩
  · intro a b d hab hbd had h1 h2 h3
    rcases sig905_tri_classify S hab hbd had h1 h2 h3 with
      ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc1, hc2, h117⟩
    · rw [ht]; exact (hA hc).1
    · rw [ht]; exact (hB hc).1
    · rw [ht]; exact (hC hc).1
    · rw [ht]; exact (hE hc).1
    · rw [ht]; exact (hAe hc1 hc2 h117).1
  · intro u v hu0 hv0 hlt h1 h2 h3
    have huv : u ≠ v := fun h => by rw [h] at hlt; omega
    rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1) h3 (by simpa using h2) with
      ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc1, hc2, h117⟩
    · exact (hA hc).2 _ (anc_complete_sound cert_ancA_complete hu0 hv0 hlt ht)
    · exact (hB hc).2 _ (anc_complete_sound cert_ancB_complete hu0 hv0 hlt ht)
    · exact (hC hc).2 _ (anc_complete_sound cert_ancC_complete hu0 hv0 hlt ht)
    · exact (hE hc).2 _ (anc_complete_sound cert_ancE_complete hu0 hv0 hlt ht)
    · exact (hAe hc1 hc2 h117).2 _ (anc_complete_sound cert_ancAe_complete hu0 hv0 hlt ht)

/-- Universal `m_col ≤ 3` for EVERY colour `col` in `Sig905Data` (via our 6 `cert_noK4_*` theorems!). -/
private theorem sig905_max_cl3 {c : Nat → Fin 6} (S : Sig905Data c) (col : Fin 6) :
    ∀ Y : Finset (ZMod 546), IsClique (proj c) {col} Y → Y.card ≤ 3 := by
  intro Y hY
  have h1 : col = c 481 → col = c 312 → col ≠ c 299 := fun hA hB hC => S.hnotABC ⟨hA.symm.trans hB, hB.symm.trans hC⟩
  have h2 : col = c 481 → col = c 182 → col ≠ c 312 := fun hA hE hB => S.hnotABe ⟨hA.symm.trans hE, hB.symm.trans hE⟩
  have h3 : col = c 481 → col = c 182 → col ≠ c 299 := fun hA hE hC => S.hnotACe ⟨hA.symm.trans hE, hC.symm.trans hE⟩
  have h4 : col = c 312 → col = c 182 → col ≠ c 299 := fun hB hE hC => S.hnotBCe ⟨hB.symm.trans hE, hC.symm.trans hE⟩
  by_cases hA : col = c 481
  · by_cases hE : col = c 182
    · refine noK4_sound cert_noK4_AeAe (fun x y z hxy hyz hxz h1' h2' h3' => ?_) (fun u v hu0 hv0 hlt h1' h2' h3' => ?_) hY
      · rcases sig905_tri_classify S hxy hyz hxz h1' h2' h3' with ⟨ht, _⟩ | ⟨_, hB⟩ | ⟨_, hC⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
        · simp [ht]
        · exact (h2 hA hE hB).elim
        · exact (h3 hA hE hC).elim
        · simp [ht]
        · simp [ht]
      · have huv : u ≠ v := fun h => by rw [h] at hlt; omega
        rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1') h3' (by simpa using h2') with
          ⟨ht, _⟩ | ⟨_, hB⟩ | ⟨_, hC⟩ | ⟨ht, _⟩ | ⟨ht, _⟩
        · exact List.mem_append_left _ (List.mem_append_left _ (anc_complete_sound cert_ancA_complete hu0 hv0 hlt ht))
        · exact (h2 hA hE hB).elim
        · exact (h3 hA hE hC).elim
        · exact List.mem_append_left _ (List.mem_append_right _ (anc_complete_sound cert_ancE_complete hu0 hv0 hlt ht))
        · exact List.mem_append_right _ (anc_complete_sound cert_ancAe_complete hu0 hv0 hlt ht)
    · by_cases hB : col = c 312
      · refine noK4_sound cert_noK4_AB (fun x y z hxy hyz hxz h1' h2' h3' => ?_) (fun u v hu0 hv0 hlt h1' h2' h3' => ?_) hY
        · rcases sig905_tri_classify S hxy hyz hxz h1' h2' h3' with ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hC⟩ | ⟨_, hE'⟩ | ⟨_, _, hE', _⟩
          · simp [ht]
          · simp [ht]
          · exact (h1 hA hB hC).elim
          · exact (hE hE').elim
          · exact (hE hE').elim
        · have huv : u ≠ v := fun h => by rw [h] at hlt; omega
          rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1') h3' (by simpa using h2') with
            ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hC⟩ | ⟨_, hE'⟩ | ⟨_, _, hE', _⟩
          · exact List.mem_append_left _ (anc_complete_sound cert_ancA_complete hu0 hv0 hlt ht)
          · exact List.mem_append_right _ (anc_complete_sound cert_ancB_complete hu0 hv0 hlt ht)
          · exact (h1 hA hB hC).elim
          · exact (hE hE').elim
          · exact (hE hE').elim
      · refine noK4_sound cert_noK4_AC (fun x y z hxy hyz hxz h1' h2' h3' => ?_) (fun u v hu0 hv0 hlt h1' h2' h3' => ?_) hY
        · rcases sig905_tri_classify S hxy hyz hxz h1' h2' h3' with ⟨ht, _⟩ | ⟨_, hB'⟩ | ⟨ht, _⟩ | ⟨_, hE'⟩ | ⟨_, _, hE', _⟩
          · simp [ht]
          · exact (hB hB').elim
          · simp [ht]
          · exact (hE hE').elim
          · exact (hE hE').elim
        · have huv : u ≠ v := fun h => by rw [h] at hlt; omega
          rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1') h3' (by simpa using h2') with
            ⟨ht, _⟩ | ⟨_, hB'⟩ | ⟨ht, _⟩ | ⟨_, hE'⟩ | ⟨_, _, hE', _⟩
          · exact List.mem_append_left _ (anc_complete_sound cert_ancA_complete hu0 hv0 hlt ht)
          · exact (hB hB').elim
          · exact List.mem_append_right _ (anc_complete_sound cert_ancC_complete hu0 hv0 hlt ht)
          · exact (hE hE').elim
          · exact (hE hE').elim
  · by_cases hB : col = c 312
    · by_cases hE : col = c 182
      · refine noK4_sound cert_noK4_Be (fun x y z hxy hyz hxz h1' h2' h3' => ?_) (fun u v hu0 hv0 hlt h1' h2' h3' => ?_) hY
        · rcases sig905_tri_classify S hxy hyz hxz h1' h2' h3' with ⟨_, hA'⟩ | ⟨ht, _⟩ | ⟨_, hC⟩ | ⟨ht, _⟩ | ⟨_, hA', _, _⟩
          · exact (hA hA').elim
          · simp [ht]
          · exact (h4 hB hE hC).elim
          · simp [ht]
          · exact (hA hA').elim
        · have huv : u ≠ v := fun h => by rw [h] at hlt; omega
          rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1') h3' (by simpa using h2') with
            ⟨_, hA'⟩ | ⟨ht, _⟩ | ⟨_, hC⟩ | ⟨ht, _⟩ | ⟨_, hA', _, _⟩
          · exact (hA hA').elim
          · exact List.mem_append_left _ (anc_complete_sound cert_ancB_complete hu0 hv0 hlt ht)
          · exact (h4 hB hE hC).elim
          · exact List.mem_append_right _ (anc_complete_sound cert_ancE_complete hu0 hv0 hlt ht)
          · exact (hA hA').elim
      · refine noK4_sound cert_noK4_BC (fun x y z hxy hyz hxz h1' h2' h3' => ?_) (fun u v hu0 hv0 hlt h1' h2' h3' => ?_) hY
        · rcases sig905_tri_classify S hxy hyz hxz h1' h2' h3' with ⟨_, hA'⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hE'⟩ | ⟨_, hA', _, _⟩
          · exact (hA hA').elim
          · simp [ht]
          · simp [ht]
          · exact (hE hE').elim
          · exact (hA hA').elim
        · have huv : u ≠ v := fun h => by rw [h] at hlt; omega
          rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1') h3' (by simpa using h2') with
            ⟨_, hA'⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hE'⟩ | ⟨_, hA', _, _⟩
          · exact (hA hA').elim
          · exact List.mem_append_left _ (anc_complete_sound cert_ancB_complete hu0 hv0 hlt ht)
          · exact List.mem_append_right _ (anc_complete_sound cert_ancC_complete hu0 hv0 hlt ht)
          · exact (hE hE').elim
          · exact (hA hA').elim
    · refine noK4_sound cert_noK4_Ce (fun x y z hxy hyz hxz h1' h2' h3' => ?_) (fun u v hu0 hv0 hlt h1' h2' h3' => ?_) hY
      · rcases sig905_tri_classify S hxy hyz hxz h1' h2' h3' with ⟨_, hA'⟩ | ⟨_, hB'⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hA', _, _⟩
        · exact (hA hA').elim
        · exact (hB hB').elim
        · simp [ht]
        · simp [ht]
        · exact (hA hA').elim
      · have huv : u ≠ v := fun h => by rw [h] at hlt; omega
        rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1') h3' (by simpa using h2') with
          ⟨_, hA'⟩ | ⟨_, hB'⟩ | ⟨ht, _⟩ | ⟨ht, _⟩ | ⟨_, hA', _, _⟩
        · exact (hA hA').elim
        · exact (hB hB').elim
        · exact List.mem_append_left _ (anc_complete_sound cert_ancC_complete hu0 hv0 hlt ht)
        · exact List.mem_append_right _ (anc_complete_sound cert_ancE_complete hu0 hv0 hlt ht)
        · exact (hA hA').elim

/-- Clean colour has zero monochromatic triangles. -/
private theorem sig905_clean_no_tri {c : Nat → Fin 6} (S : Sig905Data c) {col : Fin 6}
    (hA : col ≠ c 481) (hB : col ≠ c 312) (hC : col ≠ c 299) (hE : col ≠ c 182) :
    ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
      ¬ (proj c (y - x) = col ∧ proj c (z - y) = col ∧ proj c (z - x) = col) := by
  intro x y z hxy hyz hxz ⟨h1, h2, h3⟩
  rcases sig905_tri_classify S hxy hyz hxz h1 h2 h3 with
    ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _, _⟩
  · exact hA h
  · exact hB h
  · exact hC h
  · exact hE h
  · exact hA h

private theorem list_sub_check {α : Type} [DecidableEq α] (l1 l2 : List α)
    (h : l1.all (fun x => l2.contains x) = true) : ∀ x ∈ l1, x ∈ l2 :=
  fun x hx => List.contains_iff_mem.mp (List.all_eq_true.mp h x hx)

private def vec5 {α : Type*} (a b c d e : α) : Fin 5 → α
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private theorem vec5_ne {α : Type*} {a b c d e x : α}
    (h0 : a ≠ x) (h1 : b ≠ x) (h2 : c ≠ x) (h3 : d ≠ x) (h4 : e ≠ x) :
    ∀ i : Fin 5, vec5 a b c d e i ≠ x := by
  intro i; fin_cases i <;> dsimp only [vec5] <;> assumption

private theorem fin5_inj {α : Type*} {a b c d e : α}
    (h01 : a ≠ b) (h02 : a ≠ c) (h03 : a ≠ d) (h04 : a ≠ e)
    (h12 : b ≠ c) (h13 : b ≠ d) (h14 : b ≠ e)
    (h23 : c ≠ d) (h24 : c ≠ e) (h34 : d ≠ e) :
    Function.Injective (vec5 a b c d e) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    dsimp only [vec5] at hij <;>
    first
    | rfl
    | exact (h01 hij).elim | exact (h01 hij.symm).elim
    | exact (h02 hij).elim | exact (h02 hij.symm).elim
    | exact (h03 hij).elim | exact (h03 hij.symm).elim
    | exact (h04 hij).elim | exact (h04 hij.symm).elim
    | exact (h12 hij).elim | exact (h12 hij.symm).elim
    | exact (h13 hij).elim | exact (h13 hij.symm).elim
    | exact (h14 hij).elim | exact (h14 hij.symm).elim
    | exact (h23 hij).elim | exact (h23 hij.symm).elim
    | exact (h24 hij).elim | exact (h24 hij.symm).elim
    | exact (h34 hij).elim | exact (h34 hij.symm).elim

private abbrev ancAeS : List (Nat × Nat) :=
  [(65, 130), (65, 481), (182, 364), (416, 481)]
private abbrev ancBCS : List (Nat × Nat) :=
  [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)]
private abbrev ancBeS : List (Nat × Nat) :=
  [(78, 312), (182, 364), (234, 312), (234, 468)]
private abbrev ancACS : List (Nat × Nat) :=
  [(52, 299), (65, 130), (65, 481), (247, 299), (247, 494), (416, 481)]
private abbrev ancCeS : List (Nat × Nat) :=
  [(52, 299), (182, 364), (247, 299), (247, 494)]
private abbrev ancABS : List (Nat × Nat) :=
  [(65, 130), (65, 481), (78, 312), (234, 312), (234, 468), (416, 481)]
private abbrev ancAeAeS : List (Nat × Nat) :=
  [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)]

/-- Universal `B ≤ 7` for any pair `{ci, cj}` fitting one of the 3 master splits `{Ae|BC, Be|AC, Ce|AB}`
    (i.e. whenever neither `ci` nor `cj` uses `triAe`). -/
private theorem master_le_7 {c : Nat → Fin 6} (S : Sig905Data c) {ci cj : Fin 6} (hne : ci ≠ cj)
    (hnoAe_i : ¬ (ci = c 481 ∧ ci = c 182 ∧ c 117 = c 182))
    (hnoAe_j : ¬ (cj = c 481 ∧ cj = c 182 ∧ c 117 = c 182))
    {X : Finset (ZMod 546)} (hX : IsClique (proj c) {ci, cj} X) : X.card ≤ 7 := by
  have hXswap : IsClique (proj c) {cj, ci} X := fun a ha b hb hab => by simpa [pair_comm] using hX a ha b hb hab
  have hsym : ∀ x ≠ 0, proj c (-x) = proj c x := fun x hx => proj_neg c hx
  -- Build each of the 3 split handlers
  have use_Ae_BC : ∀ {p q : Fin 6}, p ≠ q →
      ¬ (p = c 481 ∧ p = c 182 ∧ c 117 = c 182) →
      p ≠ c 312 → p ≠ c 299 → q ≠ c 481 → q ≠ c 182 →
      IsClique (proj c) {p, q} X → X.card ≤ 7 := by
    intro p q hpq hpAe hpB hpC hqA hqE hXp
    have Sp : ColSpec (proj c) p [triA, triE] ancAeS [52, 78, 234, 247] :=
      mkColSpec_of_S S (fun _ => ⟨by simp, list_sub_check ancA ancAeS (by decide)⟩)
        (fun h => (hpB h).elim) (fun h => (hpC h).elim)
        (fun _ => ⟨by simp, list_sub_check ancE ancAeS (by decide)⟩)
        (fun h1 h2 h3 => (hpAe ⟨h1, h2, h3⟩).elim)
        (anc_lt_check ancAeS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · rw [sig905_proj_52 S x hrx]; exact hpC.symm
          · rw [sig905_proj_78 S x hrx]; exact hpB.symm
          · rw [sig905_proj_234 S x hrx]; exact hpB.symm
          · rw [sig905_proj_247 S x hrx]; exact hpC.symm)
        (sig905_max_cl3 S p)
    have Sq : ColSpec (proj c) q [triB, triC] ancBCS [65, 130, 182] :=
      mkColSpec_of_S S (fun h => (hqA h).elim)
        (fun _ => ⟨by simp, list_sub_check ancB ancBCS (by decide)⟩)
        (fun _ => ⟨by simp, list_sub_check ancC ancBCS (by decide)⟩)
        (fun h => (hqE h).elim)
        (fun h _ _ => (hqA h).elim)
        (anc_lt_check ancBCS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · rw [sig905_proj_65 S x hrx]; exact hqA.symm
          · rw [sig905_proj_130 S x hrx]; exact hqA.symm
          · rw [sig905_proj_182 S x hrx]; exact hqE.symm)
        (sig905_max_cl3 S q)
    exact two_col_le_7_both hpq hsym Sp Sq (bigU_pw_check bigU_Ae_BC_i (by decide)) (bigU_pw_check bigU_Ae_BC_j (by decide))
      cert_b7_Ae_BC hXp
  have use_Be_AC : ∀ {p q : Fin 6}, p ≠ q →
      p ≠ c 481 → p ≠ c 299 → q ≠ c 312 → q ≠ c 182 →
      IsClique (proj c) {p, q} X → X.card ≤ 7 := by
    intro p q hpq hpA hpC hqB hqE hXp
    have Sp : ColSpec (proj c) p [triB, triE] ancBeS [65, 130, 52, 247] :=
      mkColSpec_of_S S (fun h => (hpA h).elim)
        (fun _ => ⟨by simp, list_sub_check ancB ancBeS (by decide)⟩)
        (fun h => (hpC h).elim)
        (fun _ => ⟨by simp, list_sub_check ancE ancBeS (by decide)⟩)
        (fun h _ _ => (hpA h).elim)
        (anc_lt_check ancBeS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · rw [sig905_proj_65 S x hrx]; exact hpA.symm
          · rw [sig905_proj_130 S x hrx]; exact hpA.symm
          · rw [sig905_proj_52 S x hrx]; exact hpC.symm
          · rw [sig905_proj_247 S x hrx]; exact hpC.symm)
        (sig905_max_cl3 S p)
    have Sq : ColSpec (proj c) q [triA, triC] ancACS [78, 234, 182] :=
      mkColSpec_of_S S (fun _ => ⟨by simp, list_sub_check ancA ancACS (by decide)⟩)
        (fun h => (hqB h).elim)
        (fun _ => ⟨by simp, list_sub_check ancC ancACS (by decide)⟩)
        (fun h => (hqE h).elim)
        (fun _ h _ => (hqE h).elim)
        (anc_lt_check ancACS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · rw [sig905_proj_78 S x hrx]; exact hqB.symm
          · rw [sig905_proj_234 S x hrx]; exact hqB.symm
          · rw [sig905_proj_182 S x hrx]; exact hqE.symm)
        (sig905_max_cl3 S q)
    exact two_col_le_7_both hpq hsym Sp Sq (bigU_pw_check bigU_Be_AC_i (by decide)) (bigU_pw_check bigU_Be_AC_j (by decide))
      cert_b7_Be_AC hXp
  have use_Ce_AB : ∀ {p q : Fin 6}, p ≠ q →
      p ≠ c 481 → p ≠ c 312 → q ≠ c 299 → q ≠ c 182 →
      IsClique (proj c) {p, q} X → X.card ≤ 7 := by
    intro p q hpq hpA hpB hqC hqE hXp
    have Sp : ColSpec (proj c) p [triC, triE] ancCeS [65, 130, 78, 234] :=
      mkColSpec_of_S S (fun h => (hpA h).elim) (fun h => (hpB h).elim)
        (fun _ => ⟨by simp, list_sub_check ancC ancCeS (by decide)⟩)
        (fun _ => ⟨by simp, list_sub_check ancE ancCeS (by decide)⟩)
        (fun h _ _ => (hpA h).elim)
        (anc_lt_check ancCeS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · rw [sig905_proj_65 S x hrx]; exact hpA.symm
          · rw [sig905_proj_130 S x hrx]; exact hpA.symm
          · rw [sig905_proj_78 S x hrx]; exact hpB.symm
          · rw [sig905_proj_234 S x hrx]; exact hpB.symm)
        (sig905_max_cl3 S p)
    have Sq : ColSpec (proj c) q [triA, triB] ancABS [52, 247, 182] :=
      mkColSpec_of_S S (fun _ => ⟨by simp, list_sub_check ancA ancABS (by decide)⟩)
        (fun _ => ⟨by simp, list_sub_check ancB ancABS (by decide)⟩)
        (fun h => (hqC h).elim) (fun h => (hqE h).elim)
        (fun _ h _ => (hqE h).elim)
        (anc_lt_check ancABS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl
          · rw [sig905_proj_52 S x hrx]; exact hqC.symm
          · rw [sig905_proj_247 S x hrx]; exact hqC.symm
          · rw [sig905_proj_182 S x hrx]; exact hqE.symm)
        (sig905_max_cl3 S q)
    exact two_col_le_7_both hpq hsym Sp Sq (bigU_pw_check bigU_Ce_AB_i (by decide)) (bigU_pw_check bigU_Ce_AB_j (by decide))
      cert_b7_Ce_AB hXp
  -- Exhaustive dispatch into one of the 3 splits (6 orientations)!
  by_cases hiE : ci = c 182
  · have hjE : cj ≠ c 182 := fun h => hne (hiE.trans h.symm)
    by_cases hiA : ci = c 481
    · exact use_Ae_BC hne hnoAe_i (fun h => S.hnotABe ⟨hiA.symm.trans hiE, h.symm.trans hiE⟩)
        (fun h => S.hnotACe ⟨hiA.symm.trans hiE, h.symm.trans hiE⟩) (fun h => hne (hiA.trans h.symm)) hjE hX
    · by_cases hiB : ci = c 312
      · exact use_Be_AC hne hiA (fun h => S.hnotBCe ⟨hiB.symm.trans hiE, h.symm.trans hiE⟩)
          (fun h => hne (hiB.trans h.symm)) hjE hX
      · by_cases hiC : ci = c 299
        · exact use_Ce_AB hne hiA hiB (fun h => hne (hiC.trans h.symm)) hjE hX
        · by_cases hjA : cj = c 481
          · by_cases hjB : cj = c 312
            · exact use_Ce_AB hne hiA hiB (fun h => S.hnotABC ⟨hjA.symm.trans hjB, hjB.symm.trans h⟩) hjE hX
            · exact use_Be_AC hne hiA hiC hjB hjE hX
          · exact use_Ae_BC hne hnoAe_i hiB hiC hjA hjE hX
  · by_cases hjE : cj = c 182
    · by_cases hjA : cj = c 481
      · exact use_Ae_BC hne.symm hnoAe_j (fun h => S.hnotABe ⟨hjA.symm.trans hjE, h.symm.trans hjE⟩)
          (fun h => S.hnotACe ⟨hjA.symm.trans hjE, h.symm.trans hjE⟩) (fun h => hne (h.trans hjA.symm)) hiE hXswap
      · by_cases hjB : cj = c 312
        · exact use_Be_AC hne.symm hjA (fun h => S.hnotBCe ⟨hjB.symm.trans hjE, h.symm.trans hjE⟩)
            (fun h => hne (h.trans hjB.symm)) hiE hXswap
        · by_cases hjC : cj = c 299
          · exact use_Ce_AB hne.symm hjA hjB (fun h => hne (h.trans hjC.symm)) hiE hXswap
          · by_cases hiA : ci = c 481
            · by_cases hiB : ci = c 312
              · exact use_Ce_AB hne.symm hjA hjB (fun h => S.hnotABC ⟨hiA.symm.trans hiB, hiB.symm.trans h⟩) hiE hXswap
              · exact use_Be_AC hne.symm hjA hjC hiB hiE hXswap
            · exact use_Ae_BC hne.symm hnoAe_j hjB hjC hiA hiE hXswap
    · -- Neither `ci` nor `cj` equals `e`!
      by_cases hiA : ci = c 481
      · by_cases hiB : ci = c 312
        · exact use_Ce_AB hne.symm (fun h => hne (hiA.trans h.symm)) (fun h => hne (hiB.trans h.symm))
            (fun h => S.hnotABC ⟨hiA.symm.trans hiB, hiB.symm.trans h⟩) hiE hXswap
        · by_cases hiC : ci = c 299
          · exact use_Be_AC hne.symm (fun h => hne (hiA.trans h.symm)) (fun h => hne (hiC.trans h.symm)) hiB hiE hXswap
          · exact use_Ae_BC hne hnoAe_i hiB hiC (fun h => hne (hiA.trans h.symm)) hjE hX
      · by_cases hiB : ci = c 312
        · by_cases hiC : ci = c 299
          · exact use_Ae_BC hne.symm hnoAe_j (fun h => hne (hiB.trans h.symm)) (fun h => hne (hiC.trans h.symm)) hiA hiE hXswap
          · exact use_Be_AC hne hiA hiC (fun h => hne (hiB.trans h.symm)) hjE hX
        · by_cases hiC : ci = c 299
          · exact use_Ce_AB hne hiA hiB (fun h => hne (hiC.trans h.symm)) hjE hX
          · -- `ci` is clean!
            by_cases hjA : cj = c 481
            · by_cases hjB : cj = c 312
              · exact use_Ce_AB hne hiA hiB (fun h => S.hnotABC ⟨hjA.symm.trans hjB, hjB.symm.trans h⟩) hjE hX
              · exact use_Be_AC hne hiA hiC hjB hjE hX
            · exact use_Ae_BC hne hnoAe_i hiB hiC hjA hjE hX

/-- Helper: `cover_nbr_card_le` specialized to a colour bundle in `Sig905Data`. -/
private theorem sig905_cov_le {c : Nat → Fin 6} (S : Sig905Data c) {col : Fin 6}
    {anc : List (Nat × Nat)} {cov : List Nat}
    (hcert : checkCover anc cov = true)
    (hA : col = c 481 → ∀ p ∈ ancA, p ∈ anc)
    (hB : col = c 312 → ∀ p ∈ ancB, p ∈ anc)
    (hC : col = c 299 → ∀ p ∈ ancC, p ∈ anc)
    (hE : col = c 182 → ∀ p ∈ ancE, p ∈ anc)
    (hAe : col = c 481 → col = c 182 → c 117 = c 182 → ∀ p ∈ ancAe, p ∈ anc)
    {A : Finset (Fin 6)} {X : Finset (ZMod 546)} {x : ZMod 546} {m : Nat}
    (hX : IsClique (proj c) A X)
    (hbound : ∀ Y : Finset (ZMod 546), IsClique (proj c) (A.erase col) Y → Y.card ≤ m) :
    (X.filter fun y => y ≠ x ∧ proj c (y - x) = col).card ≤ cov.length + m := by
  refine cover_nbr_card_le (fun z hz => proj_neg c hz) hcert ?_ hX hbound
  intro u v hu0 hv0 hlt h1 h2 h3
  have huv : u ≠ v := fun h => by rw [h] at hlt; omega
  rcases sig905_tri_classify S hu0.symm huv hv0.symm (by simpa using h1) h3 (by simpa using h2) with
    ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc⟩ | ⟨ht, hc1, hc2, h117⟩
  · exact hA hc _ (anc_complete_sound cert_ancA_complete hu0 hv0 hlt ht)
  · exact hB hc _ (anc_complete_sound cert_ancB_complete hu0 hv0 hlt ht)
  · exact hC hc _ (anc_complete_sound cert_ancC_complete hu0 hv0 hlt ht)
  · exact hE hc _ (anc_complete_sound cert_ancE_complete hu0 hv0 hlt ht)
  · exact hAe hc1 hc2 h117 _ (anc_complete_sound cert_ancAe_complete hu0 hv0 hlt ht)

private theorem sig905_cov_clean {c : Nat → Fin 6} (S : Sig905Data c) {col : Fin 6}
    (hA : col ≠ c 481) (hB : col ≠ c 312) (hC : col ≠ c 299) (hE : col ≠ c 182)
    {A : Finset (Fin 6)} {X : Finset (ZMod 546)} {x : ZMod 546} {m : Nat}
    (hX : IsClique (proj c) A X)
    (hbound : ∀ Y : Finset (ZMod 546), IsClique (proj c) (A.erase col) Y → Y.card ≤ m) :
    (X.filter fun y => y ≠ x ∧ proj c (y - x) = col).card ≤ 0 + m := by
  simpa using sig905_cov_le S (anc := []) (cov := []) (by decide)
    (fun h => (hA h).elim) (fun h => (hB h).elim) (fun h => (hC h).elim)
    (fun h => (hE h).elim) (fun h _ _ => (hA h).elim) hX hbound

/-- Main 12-partition contradiction from `Sig905Data c`. -/
private theorem sig905_data_contradiction {c : Nat → Fin 6} (S : Sig905Data c) : False := by
  have hsym : ∀ x ≠ 0, proj c (-x) = proj c x := fun x hx => proj_neg c hx
  have havoidL : ∀ x ≠ 0, proj c x ≠ c 546 := fun x hx => proj_ne_L S.hc hx
  -- Reusable `HS6` helpers
  have hB_e_cl : ∀ {cl : Fin 6}, cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      c 182 ≠ c 481 → c 182 ≠ c 312 → c 182 ≠ c 299 →
      ∀ X, IsClique (proj c) {c 182, cl} X → X.card ≤ 6 := by
    intro cl hA hB hC hE heA heB heC X hX
    have Se : ColSpec (proj c) (c 182) [triE] ancE [] :=
      mkColSpec_of_S S (fun h => (heA h).elim) (fun h => (heB h).elim) (fun h => (heC h).elim)
        (fun _ => ⟨by simp, fun r hr => hr⟩) (fun h _ _ => (heA h).elim)
        (anc_lt_check _ (by decide)) (by intro d hd; simp at hd) (sig905_max_cl3 S _)
    exact two_col_le_6_of_hs6 hE.symm hsym Se (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rw [hd] at hrx; rw [sig905_proj_182 S x hrx]; exact hE.symm)
      cert_hs6_e_cl hX
  have hB_A_cl_260 : ∀ {cl : Fin 6}, cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      c 481 ≠ c 312 → c 481 ≠ c 299 → c 481 ≠ c 182 →
      proj c 260 ≠ cl → ∀ X, IsClique (proj c) {c 481, cl} X → X.card ≤ 6 := by
    intro cl hA hB hC hE hAB hAC hAE h260 X hX
    have SA : ColSpec (proj c) (c 481) [triA] ancA [260] :=
      mkColSpec_of_S S (fun _ => ⟨by simp, fun r hr => hr⟩) (fun h => (hAB h).elim)
        (fun h => (hAC h).elim) (fun h => (hAE h).elim) (fun _ h _ => (hAE h).elim)
        (anc_lt_check _ (by decide))
        (fun d hd x hrx => by simp at hd; rw [hd] at hrx; exact sig905_ban_260_A S x hrx)
        (sig905_max_cl3 S _)
    exact two_col_le_6_of_hs6 hA.symm hsym SA (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [sig905_proj_65 S x hrx]; exact hA.symm
        · rw [sig905_proj_130 S x hrx]; exact hA.symm
        · rw [proj_eq_of_rep546_eq c (y := 260) (by rw [hrx]; decide)]; exact h260)
      cert_hs6_A_cl_260 hX
  have hB_B_cl_156 : ∀ {cl : Fin 6}, cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      c 312 ≠ c 481 → c 312 ≠ c 299 → c 312 ≠ c 182 →
      proj c 156 ≠ cl → ∀ X, IsClique (proj c) {c 312, cl} X → X.card ≤ 6 := by
    intro cl hA hB hC hE hBA hBC hBE h156 X hX
    have SB : ColSpec (proj c) (c 312) [triB] ancB [156] :=
      mkColSpec_of_S S (fun h => (hBA h).elim) (fun _ => ⟨by simp, fun r hr => hr⟩)
        (fun h => (hBC h).elim) (fun h => (hBE h).elim) (fun h _ _ => (hBA h).elim)
        (anc_lt_check _ (by decide))
        (fun d hd x hrx => by simp at hd; rw [hd] at hrx; exact sig905_ban_156_B S x hrx)
        (sig905_max_cl3 S _)
    exact two_col_le_6_of_hs6 hB.symm hsym SB (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [sig905_proj_78 S x hrx]; exact hB.symm
        · rw [proj_eq_of_rep546_eq c (y := 156) (by rw [hrx]; decide)]; exact h156
        · rw [sig905_proj_234 S x hrx]; exact hB.symm)
      cert_hs6_B_cl_156 hX
  have hB_C_cl_104 : ∀ {cl : Fin 6}, cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      c 299 ≠ c 481 → c 299 ≠ c 312 → c 299 ≠ c 182 →
      proj c 104 ≠ cl → ∀ X, IsClique (proj c) {c 299, cl} X → X.card ≤ 6 := by
    intro cl hA hB hC hE hCA hCB hCE h104 X hX
    have SC : ColSpec (proj c) (c 299) [triC] ancC [104] :=
      mkColSpec_of_S S (fun h => (hCA h).elim) (fun h => (hCB h).elim)
        (fun _ => ⟨by simp, fun r hr => hr⟩) (fun h => (hCE h).elim) (fun h _ _ => (hCA h).elim)
        (anc_lt_check _ (by decide))
        (fun d hd x hrx => by simp at hd; rw [hd] at hrx; exact sig905_ban_104_C S x hrx)
        (sig905_max_cl3 S _)
    exact two_col_le_6_of_hs6 hC.symm hsym SC (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [sig905_proj_52 S x hrx]; exact hC.symm
        · rw [proj_eq_of_rep546_eq c (y := 104) (by rw [hrx]; decide)]; exact h104
        · rw [sig905_proj_247 S x hrx]; exact hC.symm)
      cert_hs6_C_cl_104 hX
  have hB_C_cl_195 : ∀ {cl : Fin 6}, cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      c 299 ≠ c 481 → c 299 ≠ c 312 → c 299 ≠ c 182 →
      proj c 195 ≠ cl → ∀ X, IsClique (proj c) {c 299, cl} X → X.card ≤ 6 := by
    intro cl hA hB hC hE hCA hCB hCE h195 X hX
    have SC : ColSpec (proj c) (c 299) [triC] ancC [195] :=
      mkColSpec_of_S S (fun h => (hCA h).elim) (fun h => (hCB h).elim)
        (fun _ => ⟨by simp, fun r hr => hr⟩) (fun h => (hCE h).elim) (fun h _ _ => (hCA h).elim)
        (anc_lt_check _ (by decide))
        (fun d hd x hrx => by simp at hd; rw [hd] at hrx; exact sig905_ban_195_C S x hrx)
        (sig905_max_cl3 S _)
    exact two_col_le_6_of_hs6 hC.symm hsym SC (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl
        · rw [sig905_proj_52 S x hrx]; exact hC.symm
        · rw [proj_eq_of_rep546_eq c (y := 195) (by rw [hrx]; decide)]; exact h195
        · rw [sig905_proj_247 S x hrx]; exact hC.symm)
      cert_hs6_C_cl_195 hX
  -- Helper for `AeAe` colour specs (used in `1b` and `2b`)
  have mkAeAeSpec : ∀ (hAe : c 481 = c 182) (h117 : c 117 = c 182)
      (hAB : c 481 ≠ c 312) (hAC : c 481 ≠ c 299),
      ColSpec (proj c) (c 481) [triA, triE, triAe] ancAeAeS [52, 78, 234, 247, 13, 195, 260] := by
    intro hAe h117 hAB hAC
    exact mkColSpec_of_S S
      (fun _ => ⟨by simp, list_sub_check ancA ancAeAeS (by decide)⟩)
      (fun h => (hAB h).elim) (fun h => (hAC h).elim)
      (fun _ => ⟨by simp, list_sub_check ancE ancAeAeS (by decide)⟩)
      (fun _ _ _ => ⟨by simp, list_sub_check ancAe ancAeAeS (by decide)⟩)
      (anc_lt_check ancAeAeS (by decide))
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [sig905_proj_52 S x hrx]; exact hAC.symm
        · rw [sig905_proj_78 S x hrx]; exact hAB.symm
        · rw [sig905_proj_234 S x hrx]; exact hAB.symm
        · rw [sig905_proj_247 S x hrx]; exact hAC.symm
        · exact sig905_ban_13_AeAe S hAe h117 x hrx
        · exact sig905_ban_195_A S x hrx
        · exact sig905_ban_260_A S x hrx)
      (sig905_max_cl3 S _)
  have hB_AeAe_cl_195 : ∀ (hAe : c 481 = c 182) (h117 : c 117 = c 182)
      (hAB : c 481 ≠ c 312) (hAC : c 481 ≠ c 299) {cl : Fin 6},
      cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      proj c 195 ≠ cl → ∀ X, IsClique (proj c) {c 481, cl} X → X.card ≤ 6 := by
    intro hAe h117 hAB hAC cl hA hB hC hE h195 X hX
    have S0 : ColSpec (proj c) (c 481) [triA, triE, triAe] ancAeAeS [52, 78, 195, 234, 247] :=
      mkColSpec_of_S S (fun _ => ⟨by simp, list_sub_check ancA ancAeAeS (by decide)⟩)
        (fun h => (hAB h).elim) (fun h => (hAC h).elim)
        (fun _ => ⟨by simp, list_sub_check ancE ancAeAeS (by decide)⟩)
        (fun _ _ _ => ⟨by simp, list_sub_check ancAe ancAeAeS (by decide)⟩)
        (anc_lt_check ancAeAeS (by decide))
        (fun d hd x hrx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl
          · rw [sig905_proj_52 S x hrx]; exact hAC.symm
          · rw [sig905_proj_78 S x hrx]; exact hAB.symm
          · exact sig905_ban_195_A S x hrx
          · rw [sig905_proj_234 S x hrx]; exact hAB.symm
          · rw [sig905_proj_247 S x hrx]; exact hAC.symm)
        (sig905_max_cl3 S _)
    exact two_col_le_6_of_hs6 hA.symm hsym S0 (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [sig905_proj_52 S x hrx]; exact hC.symm
        · rw [sig905_proj_65 S x hrx]; exact hA.symm
        · rw [sig905_proj_78 S x hrx]; exact hB.symm
        · rw [proj_of_matched S.hD (r := 117) (by decide) (by decide) x hrx, h117]; exact hE.symm
        · rw [sig905_proj_130 S x hrx]; exact hA.symm
        · rw [sig905_proj_182 S x hrx]; exact hE.symm
        · rw [proj_eq_of_rep546_eq c (y := 195) (by rw [hrx]; decide)]; exact h195
        · rw [sig905_proj_234 S x hrx]; exact hB.symm
        · rw [sig905_proj_247 S x hrx]; exact hC.symm)
      cert_hs6_AeAe_cl_195 hX
  have hB_AeAe_cl : ∀ (hAe : c 481 = c 182) (h117 : c 117 = c 182)
      (hAB : c 481 ≠ c 312) (hAC : c 481 ≠ c 299) {cl : Fin 6},
      cl ≠ c 481 → cl ≠ c 312 → cl ≠ c 299 → cl ≠ c 182 →
      ∀ X, IsClique (proj c) {c 481, cl} X → X.card ≤ 7 := by
    intro hAe h117 hAB hAC cl hA hB hC hE X hX
    exact two_col_le_7_clean_j hA.symm hsym (mkAeAeSpec hAe h117 hAB hAC)
      (sig905_clean_no_tri S hA hB hC hE)
      (fun d hd x hrx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [sig905_proj_52 S x hrx]; exact hC.symm
        · rw [sig905_proj_65 S x hrx]; exact hA.symm
        · rw [sig905_proj_78 S x hrx]; exact hB.symm
        · rw [proj_of_matched S.hD (r := 117) (by decide) (by decide) x hrx, h117]; exact hE.symm
        · rw [sig905_proj_130 S x hrx]; exact hA.symm
        · rw [sig905_proj_182 S x hrx]; exact hE.symm
        · rw [sig905_proj_234 S x hrx]; exact hB.symm
        · rw [sig905_proj_247 S x hrx]; exact hC.symm)
      (bigU_pw_check bigU_AeAe_cl_i (by decide)) cert_b7_AeAe_cl hX
  -- Now dispatch the 12 exhaustive equality partitions!
  by_cases hAe : c 481 = c 182
  · have hAB : c 481 ≠ c 312 := fun h => S.hnotABe ⟨hAe, h.symm.trans hAe⟩
    have hAC : c 481 ≠ c 299 := fun h => S.hnotACe ⟨hAe, h.symm.trans hAe⟩
    have hBE : c 312 ≠ c 182 := fun h => hAB (hAe.trans h.symm)
    have hCE : c 299 ≠ c 182 := fun h => hAC (hAe.trans h.symm)
    by_cases hBC : c 312 = c 299
    · -- Partitions `2a` & `2b`: `A = e, B = C`, 3 clean colours `a, b, d`
      obtain ⟨a, b, d, hab, had, hbd, hcl⟩ := fin6_rem3 S.hAL.symm S.hBL.symm hAB
      have ha := hcl a (by simp); have hb := hcl b (by simp); have hd := hcl d (by simp)
      by_cases h117 : c 117 = c 182
      · -- Partition `2b`: WLOG order `(a, b, d)` so `proj c 195 ≠ b` and `proj c 195 ≠ d`!
        have hex_ord : ∃ p q r : Fin 6, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
            (p ≠ c 546 ∧ p ≠ c 481 ∧ p ≠ c 312) ∧
            (q ≠ c 546 ∧ q ≠ c 481 ∧ q ≠ c 312) ∧
            (r ≠ c 546 ∧ r ≠ c 481 ∧ r ≠ c 312) ∧
            proj c 195 ≠ q ∧ proj c 195 ≠ r := by
          by_cases h195a : proj c 195 = a
          · exact ⟨a, b, d, hab, had, hbd, ha, hb, hd, fun h => hab (h195a.symm.trans h), fun h => had (h195a.symm.trans h)⟩
          · by_cases h195b : proj c 195 = b
            · exact ⟨b, a, d, hab.symm, hbd, had, hb, ha, hd, fun h => hab (h.symm.trans h195b), fun h => hbd (h195b.symm.trans h)⟩
            · exact ⟨d, a, b, had.symm, hbd.symm, hab, hd, ha, hb, h195a, h195b⟩
        obtain ⟨p, q, r, hpq, hpr, hqr, hp, hq, hr, h195q, h195r⟩ := hex_ord
        let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 312) p q r
        let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 4 | 1 => 4 | 2 => 0 | 3 => 0 | _ => 0
        let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
          match i.val, j.val with
          | 0, 1 | 1, 0 => 10
          | 0, 3 | 3, 0 | 0, 4 | 4, 0 => 6
          | 2, 3 | 3, 2 | 2, 4 | 4, 2 | 3, 4 | 4, 3 => 5
          | _, _ => 7
        have hinj : Function.Injective cols :=
          fin5_inj hAB hp.2.1.symm hq.2.1.symm hr.2.1.symm hp.2.2.symm hq.2.2.symm hr.2.2.symm hpq hpr hqr
        have hS1 : ColSpec (proj c) (c 312) [triB, triC] ancBCS [65, 117, 130, 182, 104, 156, 195, 260] :=
          mkColSpec_of_S S (fun h => (hAB h.symm).elim)
            (fun _ => ⟨by simp, list_sub_check ancB ancBCS (by decide)⟩)
            (fun _ => ⟨by simp, list_sub_check ancC ancBCS (by decide)⟩)
            (fun h => (hBE h).elim) (fun h _ _ => (hAB h.symm).elim)
            (anc_lt_check ancBCS (by decide))
            (fun d' hd' x hrx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
              rcases hd' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [sig905_proj_65 S x hrx]; exact hAB
              · rw [proj_of_matched S.hD (r := 117) (by decide) (by decide) x hrx, h117]; exact hBE.symm
              · rw [sig905_proj_130 S x hrx]; exact hAB
              · rw [sig905_proj_182 S x hrx]; exact hBE.symm
              · rw [hBC]; exact sig905_ban_104_C S x hrx
              · exact sig905_ban_156_B S x hrx
              · rw [hBC]; exact sig905_ban_195_C S x hrx
              · exact sig905_ban_260_BC S hBC x hrx)
            (sig905_max_cl3 S _)
        have hB01 : ∀ X, IsClique (proj c) {c 481, c 312} X → X.card ≤ 10 := fun X hX =>
          two_col_le_10_AeAe_BC hAB hsym (sig905_proj_130 S 130 (by decide))
            (mkAeAeSpec hAe h117 hAB hAC) hS1 cert_b10_AeAe_BC hX
        refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
          (vec5_ne S.hAL S.hBL hp.1 hq.1 hr.1)
          (fun i A X x m hX hbd' => by
            fin_cases i <;> dsimp only [cols, vec5, clen]
            · exact sig905_cov_le S cert_cov_AeAe (fun _ r hr => by simp [hr]) (fun h => (hAB h).elim)
                (fun h => (hAC h).elim) (fun _ r hr => by simp [hr]) (fun _ _ _ r hr => by simp [hr]) hX hbd'
            · exact sig905_cov_le S cert_cov_BC (fun h => (hAB h.symm).elim) (fun _ r hr => by simp [hr])
                (fun _ r hr => by simp [hr]) (fun h => (hBE h).elim) (fun h _ _ => (hAB h.symm).elim) hX hbd'
            · exact sig905_cov_clean S hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1) hX hbd'
            · exact sig905_cov_clean S hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1) hX hbd'
            · exact sig905_cov_clean S hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1) hX hbd')
          (fun i j hij X hX => by
            have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
            fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
              first
              | exact (hij rfl).elim
              | exact hB01 X hX
              | exact hB01 X hXsw
              | exact hB_AeAe_cl hAe h117 hAB hAC hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1) X hX
              | exact hB_AeAe_cl hAe h117 hAB hAC hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1) X hXsw
              | exact hB_AeAe_cl_195 hAe h117 hAB hAC hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1) h195q X hX
              | exact hB_AeAe_cl_195 hAe h117 hAB hAC hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1) h195q X hXsw
              | exact hB_AeAe_cl_195 hAe h117 hAB hAC hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1) h195r X hX
              | exact hB_AeAe_cl_195 hAe h117 hAB hAC hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1) h195r X hXsw
              | exact B_clean2 hpq (sig905_clean_no_tri S hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1)) (sig905_clean_no_tri S hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1)) hX
              | exact B_clean2 hpq.symm (sig905_clean_no_tri S hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1)) (sig905_clean_no_tri S hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1)) hX
              | exact B_clean2 hpr (sig905_clean_no_tri S hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1)) (sig905_clean_no_tri S hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1)) hX
              | exact B_clean2 hpr.symm (sig905_clean_no_tri S hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1)) (sig905_clean_no_tri S hp.2.1 hp.2.2 (hBC ▸ hp.2.2) (hAe ▸ hp.2.1)) hX
              | exact B_clean2 hqr (sig905_clean_no_tri S hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1)) (sig905_clean_no_tri S hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1)) hX
              | exact B_clean2 hqr.symm (sig905_clean_no_tri S hr.2.1 hr.2.2 (hBC ▸ hr.2.2) (hAe ▸ hr.2.1)) (sig905_clean_no_tri S hq.2.1 hq.2.2 (hBC ▸ hq.2.2) (hAe ▸ hq.2.1)) hX
              | exact master_le_7 S (by intro h; exact hij (hinj h)) (by rintro ⟨h, _, _⟩; exact hAB h.symm) (by rintro ⟨h, _, _⟩; first | exact hp.2.1 h | exact hq.2.1 h | exact hr.2.1 h) hX
              | exact master_le_7 S (by intro h; exact hij (hinj h)) (by rintro ⟨h, _, _⟩; first | exact hp.2.1 h | exact hq.2.1 h | exact hr.2.1 h) (by rintro ⟨h, _, _⟩; exact hAB h.symm) hX)
          (by decide)
      · -- Partition `2a`: `A = e, B = C, c 117 ≠ e`, `clen = [3, 4, 0, 0, 0]`, `negCap5 = 516 < 546`!
        let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 312) a b d
        let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 0 | _ => 0
        let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
          if 2 ≤ i.val && 2 ≤ j.val then 5 else 7
        have hinj : Function.Injective cols :=
          fin5_inj hAB ha.2.1.symm hb.2.1.symm hd.2.1.symm ha.2.2.symm hb.2.2.symm hd.2.2.symm hab had hbd
        refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
          (vec5_ne S.hAL S.hBL ha.1 hb.1 hd.1)
          (fun i A X x m hX hbd' => by
            fin_cases i <;> dsimp only [cols, vec5, clen]
            · exact sig905_cov_le S cert_cov_Ae (fun _ r hr => by simp [hr]) (fun h => (hAB h).elim)
                (fun h => (hAC h).elim) (fun _ r hr => by simp [hr]) (fun _ _ h => (h117 h).elim) hX hbd'
            · exact sig905_cov_le S cert_cov_BC (fun h => (hAB h.symm).elim) (fun _ r hr => by simp [hr])
                (fun _ r hr => by simp [hr]) (fun h => (hBE h).elim) (fun _ _ h => (h117 h).elim) hX hbd'
            · exact sig905_cov_clean S ha.2.1 ha.2.2 (hBC ▸ ha.2.2) (hAe ▸ ha.2.1) hX hbd'
            · exact sig905_cov_clean S hb.2.1 hb.2.2 (hBC ▸ hb.2.2) (hAe ▸ hb.2.1) hX hbd'
            · exact sig905_cov_clean S hd.2.1 hd.2.2 (hBC ▸ hd.2.2) (hAe ▸ hd.2.1) hX hbd')
          (fun i j hij X hX => by
            have hne' : cols i ≠ cols j := fun h => hij (hinj h)
            by_cases hcl2 : 2 ≤ i.val ∧ 2 ≤ j.val
            · simp only [b2, hcl2.1, hcl2.2, Bool.and_self, decide_true, ↓reduceIte]
              have hclI : cols i ≠ c 481 ∧ cols i ≠ c 312 ∧ cols i ≠ c 299 ∧ cols i ≠ c 182 := by
                have hi2 := hcl2.1
                fin_cases i <;> dsimp only [cols, vec5]
                · exact absurd hi2 (by decide)
                · exact absurd hi2 (by decide)
                · exact ⟨ha.2.1, ha.2.2, hBC ▸ ha.2.2, hAe ▸ ha.2.1⟩
                · exact ⟨hb.2.1, hb.2.2, hBC ▸ hb.2.2, hAe ▸ hb.2.1⟩
                · exact ⟨hd.2.1, hd.2.2, hBC ▸ hd.2.2, hAe ▸ hd.2.1⟩
              have hclJ : cols j ≠ c 481 ∧ cols j ≠ c 312 ∧ cols j ≠ c 299 ∧ cols j ≠ c 182 := by
                have hj2 := hcl2.2
                fin_cases j <;> dsimp only [cols, vec5]
                · exact absurd hj2 (by decide)
                · exact absurd hj2 (by decide)
                · exact ⟨ha.2.1, ha.2.2, hBC ▸ ha.2.2, hAe ▸ ha.2.1⟩
                · exact ⟨hb.2.1, hb.2.2, hBC ▸ hb.2.2, hAe ▸ hb.2.1⟩
                · exact ⟨hd.2.1, hd.2.2, hBC ▸ hd.2.2, hAe ▸ hd.2.1⟩
              exact B_clean2 hne' (sig905_clean_no_tri S hclI.1 hclI.2.1 hclI.2.2.1 hclI.2.2.2)
                (sig905_clean_no_tri S hclJ.1 hclJ.2.1 hclJ.2.2.1 hclJ.2.2.2) hX
            · have hf : (2 ≤ i.val && 2 ≤ j.val) = false := by
                rw [Bool.and_eq_false_iff]; by_cases h1 : 2 ≤ i.val
                · right; exact decide_eq_false (fun h2 => hcl2 ⟨h1, h2⟩)
                · left; exact decide_eq_false h1
              simp only [b2, hf, Bool.false_eq_true, ↓reduceIte]
              exact master_le_7 S hne' (fun ⟨_, _, h⟩ => h117 h) (fun ⟨_, _, h⟩ => h117 h) hX)
          (by decide)
    · -- Partitions `1a` & `1b`: `A = e, B, C` distinct, 2 clean colours `a, b`
      change c 312 ≠ c 299 at hBC
      obtain ⟨a, b, hab, hcl⟩ := fin6_rem2 S.hAL.symm S.hBL.symm S.hCL.symm hAB hAC hBC
      have ha := hcl a (by simp); have hb := hcl b (by simp)
      by_cases h117 : c 117 = c 182
      · -- Partition `1b`: WLOG order `(p, q)` of `{a, b}` so `proj c 195 ≠ q`!
        have hex_pq : ∃ p q : Fin 6, p ≠ q ∧
            (p ≠ c 546 ∧ p ≠ c 481 ∧ p ≠ c 312 ∧ p ≠ c 299) ∧
            (q ≠ c 546 ∧ q ≠ c 481 ∧ q ≠ c 312 ∧ q ≠ c 299) ∧
            proj c 195 ≠ q := by
          by_cases h195b : proj c 195 = b
          · exact ⟨b, a, hab.symm, hb, ha, fun h => hab (h.symm.trans h195b)⟩
          · exact ⟨a, b, hab, ha, hb, h195b⟩
        obtain ⟨p, q, hpq, hp, hq, h195q⟩ := hex_pq
        let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 312) (c 299) p q
        let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 2 | 3 => 0 | _ => 0
        have hinj : Function.Injective cols :=
          fin5_inj hAB hAC hp.2.1.symm hq.2.1.symm hBC hp.2.2.1.symm hq.2.2.1.symm hp.2.2.2.symm hq.2.2.2.symm hpq
        have hS1B : ColSpec (proj c) (c 312) [triB] ancB [52, 65, 117, 130, 182, 247, 156] :=
          mkColSpec_of_S S (fun h => (hAB h.symm).elim) (fun _ => ⟨by simp, fun r hr => hr⟩)
            (fun h => (hBC h).elim) (fun h => (hBE h).elim) (fun h _ _ => (hAB h.symm).elim)
            (anc_lt_check _ (by decide))
            (fun d hd x hrx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [sig905_proj_52 S x hrx]; exact hBC.symm
              · rw [sig905_proj_65 S x hrx]; exact hAB
              · rw [proj_of_matched S.hD (r := 117) (by decide) (by decide) x hrx, h117]; exact hBE.symm
              · rw [sig905_proj_130 S x hrx]; exact hAB
              · rw [sig905_proj_182 S x hrx]; exact hBE.symm
              · rw [sig905_proj_247 S x hrx]; exact hBC.symm
              · exact sig905_ban_156_B S x hrx)
            (sig905_max_cl3 S _)
        have hS2C : ColSpec (proj c) (c 299) [triC] ancC [65, 78, 117, 130, 182, 234, 104, 195] :=
          mkColSpec_of_S S (fun h => (hAC h.symm).elim) (fun h => (hBC h.symm).elim)
            (fun _ => ⟨by simp, fun r hr => hr⟩) (fun h => (hCE h).elim) (fun h _ _ => (hAC h.symm).elim)
            (anc_lt_check _ (by decide))
            (fun d hd x hrx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
              rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [sig905_proj_65 S x hrx]; exact hAC
              · rw [sig905_proj_78 S x hrx]; exact hBC
              · rw [proj_of_matched S.hD (r := 117) (by decide) (by decide) x hrx, h117]; exact hCE.symm
              · rw [sig905_proj_130 S x hrx]; exact hAC
              · rw [sig905_proj_182 S x hrx]; exact hCE.symm
              · rw [sig905_proj_234 S x hrx]; exact hBC
              · exact sig905_ban_104_C S x hrx
              · exact sig905_ban_195_C S x hrx)
            (sig905_max_cl3 S _)
        have hB01 : ∀ X, IsClique (proj c) {c 481, c 312} X → X.card ≤ 7 := fun X hX =>
          two_col_le_7_both hAB hsym (mkAeAeSpec hAe h117 hAB hAC) hS1B
            (bigU_pw_check bigU_AeAe_B_i (by decide)) (bigU_pw_check bigU_AeAe_B_j (by decide)) cert_b7_AeAe_B hX
        have hB02 : ∀ X, IsClique (proj c) {c 481, c 299} X → X.card ≤ 7 := fun X hX =>
          two_col_le_7_AeAe_C hAC hsym (mkAeAeSpec hAe h117 hAB hAC) hS2C
            (bigU_pw_check bigU_AeAe_C_i (by decide)) cert_b7_AeAe_C hX
        have hcov1b : ∀ (i : Fin 5) (A : Finset (Fin 6)) (X : Finset (ZMod 546)) (x : ZMod 546) (m : Nat),
            IsClique (proj c) A X → (∀ Y, IsClique (proj c) (A.erase (cols i)) Y → Y.card ≤ m) →
            (X.filter fun y => y ≠ x ∧ proj c (y - x) = cols i).card ≤ clen i + m := by
          intro i A X x m hX hbd'
          fin_cases i <;> dsimp only [cols, vec5, clen]
          · exact sig905_cov_le S cert_cov_AeAe (fun _ r hr => by simp [hr]) (fun h => (hAB h).elim)
              (fun h => (hAC h).elim) (fun _ r hr => by simp [hr]) (fun _ _ _ r hr => by simp [hr]) hX hbd'
          · exact sig905_cov_le S cert_cov_B (fun h => (hAB h.symm).elim) (fun _ r hr => hr)
              (fun h => (hBC h).elim) (fun h => (hBE h).elim) (fun h _ _ => (hAB h.symm).elim) hX hbd'
          · exact sig905_cov_le S cert_cov_C (fun h => (hAC h.symm).elim) (fun h => (hBC h.symm).elim)
              (fun _ r hr => hr) (fun h => (hCE h).elim) (fun h _ _ => (hAC h.symm).elim) hX hbd'
          · exact sig905_cov_clean S hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) hX hbd'
          · exact sig905_cov_clean S hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hX hbd'
        by_cases h156q : proj c 156 = q
        · -- Subcase `diff`: `proj c 156 ≠ p` (`b2(0,4)=6, b2(2,4)=6, b2(1,3)=6` -> `534 < 546`)!
          have h156p : proj c 156 ≠ p := fun h => hpq (h.symm.trans h156q)
          let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
            match i.val, j.val with
            | 0, 4 | 4, 0 | 2, 4 | 4, 2 | 1, 3 | 3, 1 => 6
            | 3, 4 | 4, 3 => 5
            | _, _ => 7
          refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
            (vec5_ne S.hAL S.hBL S.hCL hp.1 hq.1) hcov1b
            (fun i j hij X hX => by
              have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
              fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                first
                | exact (hij rfl).elim
                | exact hB01 X hX
                | exact hB01 X hXsw
                | exact hB02 X hX
                | exact hB02 X hXsw
                | exact hB_AeAe_cl hAe h117 hAB hAC hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) X hX
                | exact hB_AeAe_cl hAe h117 hAB hAC hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) X hXsw
                | exact hB_AeAe_cl_195 hAe h117 hAB hAC hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) h195q X hX
                | exact hB_AeAe_cl_195 hAe h117 hAB hAC hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) h195q X hXsw
                | exact hB_B_cl_156 hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) hAB.symm hBC hBE h156p X hX
                | exact hB_B_cl_156 hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) hAB.symm hBC hBE h156p X hXsw
                | exact hB_C_cl_195 hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hAC.symm hBC.symm hCE h195q X hX
                | exact hB_C_cl_195 hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hAC.symm hBC.symm hCE h195q X hXsw
                | exact B_clean2 hpq (sig905_clean_no_tri S hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1)) (sig905_clean_no_tri S hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1)) hX
                | exact B_clean2 hpq.symm (sig905_clean_no_tri S hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1)) (sig905_clean_no_tri S hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1)) hX
                | exact master_le_7 S (by intro h; exact hij (hinj h))
                    (by rintro ⟨h, _, _⟩; first | exact hAB h.symm | exact hAC h.symm | exact hp.2.1 h | exact hq.2.1 h)
                    (by rintro ⟨h, _, _⟩; first | exact hAB h.symm | exact hAC h.symm | exact hp.2.1 h | exact hq.2.1 h) hX)
            (by decide)
        · -- Subcase `same`: `proj c 156 ≠ q` (`b2(0,4)=6, b2(1,4)=6, b2(2,4)=6` -> `542 < 546`)!
          let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
            match i.val, j.val with
            | 0, 4 | 4, 0 | 1, 4 | 4, 1 | 2, 4 | 4, 2 => 6
            | 3, 4 | 4, 3 => 5
            | _, _ => 7
          refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
            (vec5_ne S.hAL S.hBL S.hCL hp.1 hq.1) hcov1b
            (fun i j hij X hX => by
              have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
              fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                first
                | exact (hij rfl).elim
                | exact hB01 X hX
                | exact hB01 X hXsw
                | exact hB02 X hX
                | exact hB02 X hXsw
                | exact hB_AeAe_cl hAe h117 hAB hAC hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) X hX
                | exact hB_AeAe_cl hAe h117 hAB hAC hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1) X hXsw
                | exact hB_AeAe_cl_195 hAe h117 hAB hAC hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) h195q X hX
                | exact hB_AeAe_cl_195 hAe h117 hAB hAC hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) h195q X hXsw
                | exact hB_B_cl_156 hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hAB.symm hBC hBE h156q X hX
                | exact hB_B_cl_156 hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hAB.symm hBC hBE h156q X hXsw
                | exact hB_C_cl_195 hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hAC.symm hBC.symm hCE h195q X hX
                | exact hB_C_cl_195 hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1) hAC.symm hBC.symm hCE h195q X hXsw
                | exact B_clean2 hpq (sig905_clean_no_tri S hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1)) (sig905_clean_no_tri S hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1)) hX
                | exact B_clean2 hpq.symm (sig905_clean_no_tri S hq.2.1 hq.2.2.1 hq.2.2.2 (hAe ▸ hq.2.1)) (sig905_clean_no_tri S hp.2.1 hp.2.2.1 hp.2.2.2 (hAe ▸ hp.2.1)) hX
                | exact master_le_7 S (by intro h; exact hij (hinj h))
                    (by rintro ⟨h, _, _⟩; first | exact hAB h.symm | exact hAC h.symm | exact hp.2.1 h)
                    (by rintro ⟨h, _, _⟩; first | exact hAB h.symm | exact hAC h.symm | exact hp.2.1 h) hX)
            (by decide)
      · -- Partition `1a`: `A = e, B, C, c 117 ≠ e`, `clen = [3, 2, 2, 0, 0]`, `negCap5 = 540 < 546`!
        let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 312) (c 299) a b
        let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 0 | _ => 0
        let b2 : Fin 5 → Fin 5 → Nat := fun i j => if 3 ≤ i.val && 3 ≤ j.val then 5 else 7
        have hinj : Function.Injective cols :=
          fin5_inj hAB hAC ha.2.1.symm hb.2.1.symm hBC ha.2.2.1.symm hb.2.2.1.symm ha.2.2.2.symm hb.2.2.2.symm hab
        refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
          (vec5_ne S.hAL S.hBL S.hCL ha.1 hb.1)
          (fun i A X x m hX hbd' => by
            fin_cases i <;> dsimp only [cols, vec5, clen]
            · exact sig905_cov_le S cert_cov_Ae (fun _ r hr => by simp [hr]) (fun h => (hAB h).elim)
                (fun h => (hAC h).elim) (fun _ r hr => by simp [hr]) (fun _ _ h => (h117 h).elim) hX hbd'
            · exact sig905_cov_le S cert_cov_B (fun h => (hAB h.symm).elim) (fun _ r hr => hr)
                (fun h => (hBC h).elim) (fun h => (hBE h).elim) (fun _ _ h => (h117 h).elim) hX hbd'
            · exact sig905_cov_le S cert_cov_C (fun h => (hAC h.symm).elim) (fun h => (hBC h.symm).elim)
                (fun _ r hr => hr) (fun h => (hCE h).elim) (fun _ _ h => (h117 h).elim) hX hbd'
            · exact sig905_cov_clean S ha.2.1 ha.2.2.1 ha.2.2.2 (hAe ▸ ha.2.1) hX hbd'
            · exact sig905_cov_clean S hb.2.1 hb.2.2.1 hb.2.2.2 (hAe ▸ hb.2.1) hX hbd')
          (fun i j hij X hX => by
            have hne' : cols i ≠ cols j := fun h => hij (hinj h)
            by_cases hcl2 : 3 ≤ i.val ∧ 3 ≤ j.val
            · simp only [b2, hcl2.1, hcl2.2, Bool.and_self, decide_true, ↓reduceIte]
              have hclI : cols i ≠ c 481 ∧ cols i ≠ c 312 ∧ cols i ≠ c 299 ∧ cols i ≠ c 182 := by
                have hi3 := hcl2.1
                fin_cases i <;> dsimp only [cols, vec5]
                · exact absurd hi3 (by decide)
                · exact absurd hi3 (by decide)
                · exact absurd hi3 (by decide)
                · exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hAe ▸ ha.2.1⟩
                · exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2, hAe ▸ hb.2.1⟩
              have hclJ : cols j ≠ c 481 ∧ cols j ≠ c 312 ∧ cols j ≠ c 299 ∧ cols j ≠ c 182 := by
                have hj3 := hcl2.2
                fin_cases j <;> dsimp only [cols, vec5]
                · exact absurd hj3 (by decide)
                · exact absurd hj3 (by decide)
                · exact absurd hj3 (by decide)
                · exact ⟨ha.2.1, ha.2.2.1, ha.2.2.2, hAe ▸ ha.2.1⟩
                · exact ⟨hb.2.1, hb.2.2.1, hb.2.2.2, hAe ▸ hb.2.1⟩
              exact B_clean2 hne' (sig905_clean_no_tri S hclI.1 hclI.2.1 hclI.2.2.1 hclI.2.2.2)
                (sig905_clean_no_tri S hclJ.1 hclJ.2.1 hclJ.2.2.1 hclJ.2.2.2) hX
            · have hf : (3 ≤ i.val && 3 ≤ j.val) = false := by
                rw [Bool.and_eq_false_iff]; by_cases h1 : 3 ≤ i.val
                · right; exact decide_eq_false (fun h2 => hcl2 ⟨h1, h2⟩)
                · left; exact decide_eq_false h1
              simp only [b2, hf, Bool.false_eq_true, ↓reduceIte]
              exact master_le_7 S hne' (fun ⟨_, _, h⟩ => h117 h) (fun ⟨_, _, h⟩ => h117 h) hX)
          (by decide)
  · -- `c 481 ≠ c 182`: `triAe` NEVER occurs anywhere in partitions `3..10`!
    change c 481 ≠ c 182 at hAe
    have hnoAe_any : ∀ u : Fin 6, ¬ (u = c 481 ∧ u = c 182 ∧ c 117 = c 182) :=
      fun _ ⟨h1, h2, _⟩ => hAe (h1.symm.trans h2)
    by_cases hBe : c 312 = c 182
    · have hBA : c 312 ≠ c 481 := fun h => hAe (h.symm.trans hBe)
      have hBC : c 312 ≠ c 299 := fun h => S.hnotBCe ⟨hBe, h.symm.trans hBe⟩
      have hCE : c 299 ≠ c 182 := fun h => hBC (hBe.trans h.symm)
      by_cases hAC : c 481 = c 299
      · -- Partition `4`: `B = e, A = C`, `clen = [3, 4, 0, 0, 0]`, `negCap5 = 516 < 546`!
        obtain ⟨a, b, d, hab, had, hbd, hcl⟩ := fin6_rem3 S.hBL.symm S.hAL.symm hBA
        have ha := hcl a (by simp); have hb := hcl b (by simp); have hd := hcl d (by simp)
        let cols : Fin 5 → Fin 6 := vec5 (c 312) (c 481) a b d
        let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 0 | _ => 0
        let b2 : Fin 5 → Fin 5 → Nat := fun i j => if 2 ≤ i.val && 2 ≤ j.val then 5 else 7
        have hinj : Function.Injective cols :=
          fin5_inj hBA ha.2.1.symm hb.2.1.symm hd.2.1.symm ha.2.2.symm hb.2.2.symm hd.2.2.symm hab had hbd
        refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
          (vec5_ne S.hBL S.hAL ha.1 hb.1 hd.1)
          (fun i A X x m hX hbd' => by
            fin_cases i <;> dsimp only [cols, vec5, clen]
            · exact sig905_cov_le S cert_cov_Be (fun h => (hBA h).elim) (fun _ r hr => by simp [hr])
                (fun h => (hBC h).elim) (fun _ r hr => by simp [hr]) (fun h _ _ => (hBA h).elim) hX hbd'
            · exact sig905_cov_le S cert_cov_AC (fun _ r hr => by simp [hr]) (fun h => (hBA h.symm).elim)
                (fun _ r hr => by simp [hr]) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
            · exact sig905_cov_clean S ha.2.2 ha.2.1 (hAC ▸ ha.2.2) (hBe ▸ ha.2.1) hX hbd'
            · exact sig905_cov_clean S hb.2.2 hb.2.1 (hAC ▸ hb.2.2) (hBe ▸ hb.2.1) hX hbd'
            · exact sig905_cov_clean S hd.2.2 hd.2.1 (hAC ▸ hd.2.2) (hBe ▸ hd.2.1) hX hbd')
          (fun i j hij X hX => by
            have hne' : cols i ≠ cols j := fun h => hij (hinj h)
            by_cases hcl2 : 2 ≤ i.val ∧ 2 ≤ j.val
            · simp only [b2, hcl2.1, hcl2.2, Bool.and_self, decide_true, ↓reduceIte]
              have hclI : cols i ≠ c 481 ∧ cols i ≠ c 312 ∧ cols i ≠ c 299 ∧ cols i ≠ c 182 := by
                have hi2 := hcl2.1
                fin_cases i <;> dsimp only [cols, vec5]
                · exact absurd hi2 (by decide)
                · exact absurd hi2 (by decide)
                · exact ⟨ha.2.2, ha.2.1, hAC ▸ ha.2.2, hBe ▸ ha.2.1⟩
                · exact ⟨hb.2.2, hb.2.1, hAC ▸ hb.2.2, hBe ▸ hb.2.1⟩
                · exact ⟨hd.2.2, hd.2.1, hAC ▸ hd.2.2, hBe ▸ hd.2.1⟩
              have hclJ : cols j ≠ c 481 ∧ cols j ≠ c 312 ∧ cols j ≠ c 299 ∧ cols j ≠ c 182 := by
                have hj2 := hcl2.2
                fin_cases j <;> dsimp only [cols, vec5]
                · exact absurd hj2 (by decide)
                · exact absurd hj2 (by decide)
                · exact ⟨ha.2.2, ha.2.1, hAC ▸ ha.2.2, hBe ▸ ha.2.1⟩
                · exact ⟨hb.2.2, hb.2.1, hAC ▸ hb.2.2, hBe ▸ hb.2.1⟩
                · exact ⟨hd.2.2, hd.2.1, hAC ▸ hd.2.2, hBe ▸ hd.2.1⟩
              exact B_clean2 hne' (sig905_clean_no_tri S hclI.1 hclI.2.1 hclI.2.2.1 hclI.2.2.2)
                (sig905_clean_no_tri S hclJ.1 hclJ.2.1 hclJ.2.2.1 hclJ.2.2.2) hX
            · have hf : (2 ≤ i.val && 2 ≤ j.val) = false := by
                rw [Bool.and_eq_false_iff]; by_cases h1 : 2 ≤ i.val
                · right; exact decide_eq_false (fun h2 => hcl2 ⟨h1, h2⟩)
                · left; exact decide_eq_false h1
              simp only [b2, hf, Bool.false_eq_true, ↓reduceIte]
              exact master_le_7 S hne' (hnoAe_any _) (hnoAe_any _) hX)
          (by decide)
      · -- Partition `3`: `B = e, A, C`, `clen = [3, 2, 2, 0, 0]`, `negCap5 = 540 < 546`!
        change c 481 ≠ c 299 at hAC
        obtain ⟨a, b, hab, hcl⟩ := fin6_rem2 S.hBL.symm S.hAL.symm S.hCL.symm hBA hBC hAC
        have ha := hcl a (by simp); have hb := hcl b (by simp)
        let cols : Fin 5 → Fin 6 := vec5 (c 312) (c 481) (c 299) a b
        let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 0 | _ => 0
        let b2 : Fin 5 → Fin 5 → Nat := fun i j => if 3 ≤ i.val && 3 ≤ j.val then 5 else 7
        have hinj : Function.Injective cols :=
          fin5_inj hBA hBC ha.2.1.symm hb.2.1.symm hAC ha.2.2.1.symm hb.2.2.1.symm ha.2.2.2.symm hb.2.2.2.symm hab
        refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
          (vec5_ne S.hBL S.hAL S.hCL ha.1 hb.1)
          (fun i A X x m hX hbd' => by
            fin_cases i <;> dsimp only [cols, vec5, clen]
            · exact sig905_cov_le S cert_cov_Be (fun h => (hBA h).elim) (fun _ r hr => by simp [hr])
                (fun h => (hBC h).elim) (fun _ r hr => by simp [hr]) (fun h _ _ => (hBA h).elim) hX hbd'
            · exact sig905_cov_le S cert_cov_A (fun _ r hr => hr) (fun h => (hBA h.symm).elim)
                (fun h => (hAC h).elim) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
            · exact sig905_cov_le S cert_cov_C (fun h => (hAC h.symm).elim) (fun h => (hBC h.symm).elim)
                (fun _ r hr => hr) (fun h => (hCE h).elim) (fun h _ _ => (hAC h.symm).elim) hX hbd'
            · exact sig905_cov_clean S ha.2.2.1 ha.2.1 ha.2.2.2 (hBe ▸ ha.2.1) hX hbd'
            · exact sig905_cov_clean S hb.2.2.1 hb.2.1 hb.2.2.2 (hBe ▸ hb.2.1) hX hbd')
          (fun i j hij X hX => by
            have hne' : cols i ≠ cols j := fun h => hij (hinj h)
            by_cases hcl2 : 3 ≤ i.val ∧ 3 ≤ j.val
            · simp only [b2, hcl2.1, hcl2.2, Bool.and_self, decide_true, ↓reduceIte]
              have hclI : cols i ≠ c 481 ∧ cols i ≠ c 312 ∧ cols i ≠ c 299 ∧ cols i ≠ c 182 := by
                have hi3 := hcl2.1
                fin_cases i <;> dsimp only [cols, vec5]
                · exact absurd hi3 (by decide)
                · exact absurd hi3 (by decide)
                · exact absurd hi3 (by decide)
                · exact ⟨ha.2.2.1, ha.2.1, ha.2.2.2, hBe ▸ ha.2.1⟩
                · exact ⟨hb.2.2.1, hb.2.1, hb.2.2.2, hBe ▸ hb.2.1⟩
              have hclJ : cols j ≠ c 481 ∧ cols j ≠ c 312 ∧ cols j ≠ c 299 ∧ cols j ≠ c 182 := by
                have hj3 := hcl2.2
                fin_cases j <;> dsimp only [cols, vec5]
                · exact absurd hj3 (by decide)
                · exact absurd hj3 (by decide)
                · exact absurd hj3 (by decide)
                · exact ⟨ha.2.2.1, ha.2.1, ha.2.2.2, hBe ▸ ha.2.1⟩
                · exact ⟨hb.2.2.1, hb.2.1, hb.2.2.2, hBe ▸ hb.2.1⟩
              exact B_clean2 hne' (sig905_clean_no_tri S hclI.1 hclI.2.1 hclI.2.2.1 hclI.2.2.2)
                (sig905_clean_no_tri S hclJ.1 hclJ.2.1 hclJ.2.2.1 hclJ.2.2.2) hX
            · have hf : (3 ≤ i.val && 3 ≤ j.val) = false := by
                rw [Bool.and_eq_false_iff]; by_cases h1 : 3 ≤ i.val
                · right; exact decide_eq_false (fun h2 => hcl2 ⟨h1, h2⟩)
                · left; exact decide_eq_false h1
              simp only [b2, hf, Bool.false_eq_true, ↓reduceIte]
              exact master_le_7 S hne' (hnoAe_any _) (hnoAe_any _) hX)
          (by decide)
    · change c 312 ≠ c 182 at hBe
      by_cases hCe : c 299 = c 182
      · have hCA : c 299 ≠ c 481 := fun h => hAe (h.symm.trans hCe)
        have hCB : c 299 ≠ c 312 := fun h => hBe (h.symm.trans hCe)
        by_cases hAB : c 481 = c 312
        · -- Partition `6`: `C = e, A = B`, `clen = [3, 4, 0, 0, 0]`, `negCap5 = 516 < 546`!
          obtain ⟨a, b, d, hab, had, hbd, hcl⟩ := fin6_rem3 S.hCL.symm S.hAL.symm hCA
          have ha := hcl a (by simp); have hb := hcl b (by simp); have hd := hcl d (by simp)
          let cols : Fin 5 → Fin 6 := vec5 (c 299) (c 481) a b d
          let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 3 | 1 => 4 | 2 => 0 | 3 => 0 | _ => 0
          let b2 : Fin 5 → Fin 5 → Nat := fun i j => if 2 ≤ i.val && 2 ≤ j.val then 5 else 7
          have hinj : Function.Injective cols :=
            fin5_inj hCA ha.2.1.symm hb.2.1.symm hd.2.1.symm ha.2.2.symm hb.2.2.symm hd.2.2.symm hab had hbd
          refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
            (vec5_ne S.hCL S.hAL ha.1 hb.1 hd.1)
            (fun i A X x m hX hbd' => by
              fin_cases i <;> dsimp only [cols, vec5, clen]
              · exact sig905_cov_le S cert_cov_Ce (fun h => (hCA h).elim) (fun h => (hCB h).elim)
                  (fun _ r hr => by simp [hr]) (fun _ r hr => by simp [hr]) (fun h _ _ => (hCA h).elim) hX hbd'
              · exact sig905_cov_le S cert_cov_AB (fun _ r hr => by simp [hr]) (fun _ r hr => by simp [hr])
                  (fun h => (hCA h.symm).elim) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
              · exact sig905_cov_clean S ha.2.2 (hAB ▸ ha.2.2) ha.2.1 (hCe ▸ ha.2.1) hX hbd'
              · exact sig905_cov_clean S hb.2.2 (hAB ▸ hb.2.2) hb.2.1 (hCe ▸ hb.2.1) hX hbd'
              · exact sig905_cov_clean S hd.2.2 (hAB ▸ hd.2.2) hd.2.1 (hCe ▸ hd.2.1) hX hbd')
            (fun i j hij X hX => by
              have hne' : cols i ≠ cols j := fun h => hij (hinj h)
              by_cases hcl2 : 2 ≤ i.val ∧ 2 ≤ j.val
              · simp only [b2, hcl2.1, hcl2.2, Bool.and_self, decide_true, ↓reduceIte]
                have hclI : cols i ≠ c 481 ∧ cols i ≠ c 312 ∧ cols i ≠ c 299 ∧ cols i ≠ c 182 := by
                  have hi2 := hcl2.1
                  fin_cases i <;> dsimp only [cols, vec5]
                  · exact absurd hi2 (by decide)
                  · exact absurd hi2 (by decide)
                  · exact ⟨ha.2.2, hAB ▸ ha.2.2, ha.2.1, hCe ▸ ha.2.1⟩
                  · exact ⟨hb.2.2, hAB ▸ hb.2.2, hb.2.1, hCe ▸ hb.2.1⟩
                  · exact ⟨hd.2.2, hAB ▸ hd.2.2, hd.2.1, hCe ▸ hd.2.1⟩
                have hclJ : cols j ≠ c 481 ∧ cols j ≠ c 312 ∧ cols j ≠ c 299 ∧ cols j ≠ c 182 := by
                  have hj2 := hcl2.2
                  fin_cases j <;> dsimp only [cols, vec5]
                  · exact absurd hj2 (by decide)
                  · exact absurd hj2 (by decide)
                  · exact ⟨ha.2.2, hAB ▸ ha.2.2, ha.2.1, hCe ▸ ha.2.1⟩
                  · exact ⟨hb.2.2, hAB ▸ hb.2.2, hb.2.1, hCe ▸ hb.2.1⟩
                  · exact ⟨hd.2.2, hAB ▸ hd.2.2, hd.2.1, hCe ▸ hd.2.1⟩
                exact B_clean2 hne' (sig905_clean_no_tri S hclI.1 hclI.2.1 hclI.2.2.1 hclI.2.2.2)
                  (sig905_clean_no_tri S hclJ.1 hclJ.2.1 hclJ.2.2.1 hclJ.2.2.2) hX
              · have hf : (2 ≤ i.val && 2 ≤ j.val) = false := by
                  rw [Bool.and_eq_false_iff]; by_cases h1 : 2 ≤ i.val
                  · right; exact decide_eq_false (fun h2 => hcl2 ⟨h1, h2⟩)
                  · left; exact decide_eq_false h1
                simp only [b2, hf, Bool.false_eq_true, ↓reduceIte]
                exact master_le_7 S hne' (hnoAe_any _) (hnoAe_any _) hX)
            (by decide)
        · -- Partition `5`: `C = e, A, B`, `clen = [3, 2, 2, 0, 0]`, `negCap5 = 540 < 546`!
          change c 481 ≠ c 312 at hAB
          obtain ⟨a, b, hab, hcl⟩ := fin6_rem2 S.hCL.symm S.hAL.symm S.hBL.symm hCA hCB hAB
          have ha := hcl a (by simp); have hb := hcl b (by simp)
          let cols : Fin 5 → Fin 6 := vec5 (c 299) (c 481) (c 312) a b
          let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 3 | 1 => 2 | 2 => 2 | 3 => 0 | _ => 0
          let b2 : Fin 5 → Fin 5 → Nat := fun i j => if 3 ≤ i.val && 3 ≤ j.val then 5 else 7
          have hinj : Function.Injective cols :=
            fin5_inj hCA hCB ha.2.1.symm hb.2.1.symm hAB ha.2.2.1.symm hb.2.2.1.symm ha.2.2.2.symm hb.2.2.2.symm hab
          refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
            (vec5_ne S.hCL S.hAL S.hBL ha.1 hb.1)
            (fun i A X x m hX hbd' => by
              fin_cases i <;> dsimp only [cols, vec5, clen]
              · exact sig905_cov_le S cert_cov_Ce (fun h => (hCA h).elim) (fun h => (hCB h).elim)
                  (fun _ r hr => by simp [hr]) (fun _ r hr => by simp [hr]) (fun h _ _ => (hCA h).elim) hX hbd'
              · exact sig905_cov_le S cert_cov_A (fun _ r hr => hr) (fun h => (hAB h).elim)
                  (fun h => (hCA h.symm).elim) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
              · exact sig905_cov_le S cert_cov_B (fun h => (hAB h.symm).elim) (fun _ r hr => hr)
                  (fun h => (hCB h.symm).elim) (fun h => (hBe h).elim) (fun h _ _ => (hAB h.symm).elim) hX hbd'
              · exact sig905_cov_clean S ha.2.2.1 ha.2.2.2 ha.2.1 (hCe ▸ ha.2.1) hX hbd'
              · exact sig905_cov_clean S hb.2.2.1 hb.2.2.2 hb.2.1 (hCe ▸ hb.2.1) hX hbd')
            (fun i j hij X hX => by
              have hne' : cols i ≠ cols j := fun h => hij (hinj h)
              by_cases hcl2 : 3 ≤ i.val ∧ 3 ≤ j.val
              · simp only [b2, hcl2.1, hcl2.2, Bool.and_self, decide_true, ↓reduceIte]
                have hclI : cols i ≠ c 481 ∧ cols i ≠ c 312 ∧ cols i ≠ c 299 ∧ cols i ≠ c 182 := by
                  have hi3 := hcl2.1
                  fin_cases i <;> dsimp only [cols, vec5]
                  · exact absurd hi3 (by decide)
                  · exact absurd hi3 (by decide)
                  · exact absurd hi3 (by decide)
                  · exact ⟨ha.2.2.1, ha.2.2.2, ha.2.1, hCe ▸ ha.2.1⟩
                  · exact ⟨hb.2.2.1, hb.2.2.2, hb.2.1, hCe ▸ hb.2.1⟩
                have hclJ : cols j ≠ c 481 ∧ cols j ≠ c 312 ∧ cols j ≠ c 299 ∧ cols j ≠ c 182 := by
                  have hj3 := hcl2.2
                  fin_cases j <;> dsimp only [cols, vec5]
                  · exact absurd hj3 (by decide)
                  · exact absurd hj3 (by decide)
                  · exact absurd hj3 (by decide)
                  · exact ⟨ha.2.2.1, ha.2.2.2, ha.2.1, hCe ▸ ha.2.1⟩
                  · exact ⟨hb.2.2.1, hb.2.2.2, hb.2.1, hCe ▸ hb.2.1⟩
                exact B_clean2 hne' (sig905_clean_no_tri S hclI.1 hclI.2.1 hclI.2.2.1 hclI.2.2.2)
                  (sig905_clean_no_tri S hclJ.1 hclJ.2.1 hclJ.2.2.1 hclJ.2.2.2) hX
              · have hf : (3 ≤ i.val && 3 ≤ j.val) = false := by
                  rw [Bool.and_eq_false_iff]; by_cases h1 : 3 ≤ i.val
                  · right; exact decide_eq_false (fun h2 => hcl2 ⟨h1, h2⟩)
                  · left; exact decide_eq_false h1
                simp only [b2, hf, Bool.false_eq_true, ↓reduceIte]
                exact master_le_7 S hne' (hnoAe_any _) (hnoAe_any _) hX)
            (by decide)
      · -- `c 481, c 312, c 299` are ALL distinct from `c 182`! Partitions `7, 8, 9, 10`:
        change c 299 ≠ c 182 at hCe
        by_cases hAB : c 481 = c 312
        · -- Partition `7`: `A = B, C, e`, `clen = [4, 2, 1, 0, 0]`, `negCap5 = 536 < 546`!
          have hAC : c 481 ≠ c 299 := fun h => S.hnotABC ⟨hAB, hAB.symm.trans h⟩
          obtain ⟨a, b, hab, hcl⟩ := fin6_rem2 S.hAL.symm S.hCL.symm S.h182L.symm hAC hAe hCe
          have ha := hcl a (by simp); have hb := hcl b (by simp)
          let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 299) (c 182) a b
          let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 0
          let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
            match i.val, j.val with
            | 2, 3 | 3, 2 | 2, 4 | 4, 2 => 6
            | 3, 4 | 4, 3 => 5
            | _, _ => 7
          have hinj : Function.Injective cols :=
            fin5_inj hAC hAe ha.2.1.symm hb.2.1.symm hCe ha.2.2.1.symm hb.2.2.1.symm ha.2.2.2.symm hb.2.2.2.symm hab
          refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
            (vec5_ne S.hAL S.hCL S.h182L ha.1 hb.1)
            (fun i A X x m hX hbd' => by
              fin_cases i <;> dsimp only [cols, vec5, clen]
              · exact sig905_cov_le S cert_cov_AB (fun _ r hr => by simp [hr]) (fun _ r hr => by simp [hr])
                  (fun h => (hAC h).elim) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
              · exact sig905_cov_le S cert_cov_C (fun h => (hAC h.symm).elim) (fun h => (hAC (hAB.trans h.symm)).elim)
                  (fun _ r hr => hr) (fun h => (hCe h).elim) (fun h _ _ => (hAC h.symm).elim) hX hbd'
              · exact sig905_cov_le S cert_cov_E (fun h => (hAe h.symm).elim) (fun h => (hBe h.symm).elim)
                  (fun h => (hCe h.symm).elim) (fun _ r hr => hr) (fun h _ _ => (hAe h.symm).elim) hX hbd'
              · exact sig905_cov_clean S ha.2.1 (hAB ▸ ha.2.1) ha.2.2.1 ha.2.2.2 hX hbd'
              · exact sig905_cov_clean S hb.2.1 (hAB ▸ hb.2.1) hb.2.2.1 hb.2.2.2 hX hbd')
            (fun i j hij X hX => by
              have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
              fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                first
                | exact (hij rfl).elim
                | exact hB_e_cl ha.2.1 (hAB ▸ ha.2.1) ha.2.2.1 ha.2.2.2 hAe.symm hBe.symm hCe.symm X hX
                | exact hB_e_cl ha.2.1 (hAB ▸ ha.2.1) ha.2.2.1 ha.2.2.2 hAe.symm hBe.symm hCe.symm X hXsw
                | exact hB_e_cl hb.2.1 (hAB ▸ hb.2.1) hb.2.2.1 hb.2.2.2 hAe.symm hBe.symm hCe.symm X hX
                | exact hB_e_cl hb.2.1 (hAB ▸ hb.2.1) hb.2.2.1 hb.2.2.2 hAe.symm hBe.symm hCe.symm X hXsw
                | exact B_clean2 hab (sig905_clean_no_tri S ha.2.1 (hAB ▸ ha.2.1) ha.2.2.1 ha.2.2.2) (sig905_clean_no_tri S hb.2.1 (hAB ▸ hb.2.1) hb.2.2.1 hb.2.2.2) hX
                | exact B_clean2 hab.symm (sig905_clean_no_tri S hb.2.1 (hAB ▸ hb.2.1) hb.2.2.1 hb.2.2.2) (sig905_clean_no_tri S ha.2.1 (hAB ▸ ha.2.1) ha.2.2.1 ha.2.2.2) hX
                | exact master_le_7 S (fun h => hij (hinj h)) (hnoAe_any _) (hnoAe_any _) hX)
            (by decide)
        · change c 481 ≠ c 312 at hAB
          by_cases hAC : c 481 = c 299
          · -- Partition `8`: `A = C, B, e`, `clen = [4, 2, 1, 0, 0]`, `negCap5 = 536 < 546`!
            obtain ⟨a, b, hab, hcl⟩ := fin6_rem2 S.hAL.symm S.hBL.symm S.h182L.symm hAB hAe hBe
            have ha := hcl a (by simp); have hb := hcl b (by simp)
            let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 312) (c 182) a b
            let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 0
            let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
              match i.val, j.val with
              | 2, 3 | 3, 2 | 2, 4 | 4, 2 => 6
              | 3, 4 | 4, 3 => 5
              | _, _ => 7
            have hinj : Function.Injective cols :=
              fin5_inj hAB hAe ha.2.1.symm hb.2.1.symm hBe ha.2.2.1.symm hb.2.2.1.symm ha.2.2.2.symm hb.2.2.2.symm hab
            refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
              (vec5_ne S.hAL S.hBL S.h182L ha.1 hb.1)
              (fun i A X x m hX hbd' => by
                fin_cases i <;> dsimp only [cols, vec5, clen]
                · exact sig905_cov_le S cert_cov_AC (fun _ r hr => by simp [hr]) (fun h => (hAB h).elim)
                    (fun _ r hr => by simp [hr]) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
                · exact sig905_cov_le S cert_cov_B (fun h => (hAB h.symm).elim) (fun _ r hr => hr)
                    (fun h => (hAB (hAC.trans h.symm)).elim) (fun h => (hBe h).elim) (fun h _ _ => (hAB h.symm).elim) hX hbd'
                · exact sig905_cov_le S cert_cov_E (fun h => (hAe h.symm).elim) (fun h => (hBe h.symm).elim)
                    (fun h => (hCe h.symm).elim) (fun _ r hr => hr) (fun h _ _ => (hAe h.symm).elim) hX hbd'
                · exact sig905_cov_clean S ha.2.1 ha.2.2.1 (hAC ▸ ha.2.1) ha.2.2.2 hX hbd'
                · exact sig905_cov_clean S hb.2.1 hb.2.2.1 (hAC ▸ hb.2.1) hb.2.2.2 hX hbd')
              (fun i j hij X hX => by
                have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
                fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                  first
                  | exact (hij rfl).elim
                  | exact hB_e_cl ha.2.1 ha.2.2.1 (hAC ▸ ha.2.1) ha.2.2.2 hAe.symm hBe.symm hCe.symm X hX
                  | exact hB_e_cl ha.2.1 ha.2.2.1 (hAC ▸ ha.2.1) ha.2.2.2 hAe.symm hBe.symm hCe.symm X hXsw
                  | exact hB_e_cl hb.2.1 hb.2.2.1 (hAC ▸ hb.2.1) hb.2.2.2 hAe.symm hBe.symm hCe.symm X hX
                  | exact hB_e_cl hb.2.1 hb.2.2.1 (hAC ▸ hb.2.1) hb.2.2.2 hAe.symm hBe.symm hCe.symm X hXsw
                  | exact B_clean2 hab (sig905_clean_no_tri S ha.2.1 ha.2.2.1 (hAC ▸ ha.2.1) ha.2.2.2) (sig905_clean_no_tri S hb.2.1 hb.2.2.1 (hAC ▸ hb.2.1) hb.2.2.2) hX
                  | exact B_clean2 hab.symm (sig905_clean_no_tri S hb.2.1 hb.2.2.1 (hAC ▸ hb.2.1) hb.2.2.2) (sig905_clean_no_tri S ha.2.1 ha.2.2.1 (hAC ▸ ha.2.1) ha.2.2.2) hX
                  | exact master_le_7 S (fun h => hij (hinj h)) (hnoAe_any _) (hnoAe_any _) hX)
              (by decide)
          · change c 481 ≠ c 299 at hAC
            by_cases hBC : c 312 = c 299
            · -- Partition `9`: `B = C, A, e`, `clen = [4, 2, 1, 0, 0]`, `negCap5 = 536 < 546`!
              obtain ⟨a, b, hab, hcl⟩ := fin6_rem2 S.hBL.symm S.hAL.symm S.h182L.symm hAB.symm hBe hAe
              have ha := hcl a (by simp); have hb := hcl b (by simp)
              let cols : Fin 5 → Fin 6 := vec5 (c 312) (c 481) (c 182) a b
              let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 4 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 0
              let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
                match i.val, j.val with
                | 2, 3 | 3, 2 | 2, 4 | 4, 2 => 6
                | 3, 4 | 4, 3 => 5
                | _, _ => 7
              have hinj : Function.Injective cols :=
                fin5_inj hAB.symm hBe ha.2.1.symm hb.2.1.symm hAe ha.2.2.1.symm hb.2.2.1.symm ha.2.2.2.symm hb.2.2.2.symm hab
              refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
                (vec5_ne S.hBL S.hAL S.h182L ha.1 hb.1)
                (fun i A X x m hX hbd' => by
                  fin_cases i <;> dsimp only [cols, vec5, clen]
                  · exact sig905_cov_le S cert_cov_BC (fun h => (hAB h.symm).elim) (fun _ r hr => by simp [hr])
                      (fun _ r hr => by simp [hr]) (fun h => (hBe h).elim) (fun h _ _ => (hAB h.symm).elim) hX hbd'
                  · exact sig905_cov_le S cert_cov_A (fun _ r hr => hr) (fun h => (hAB h).elim)
                      (fun h => (hAC h).elim) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
                  · exact sig905_cov_le S cert_cov_E (fun h => (hAe h.symm).elim) (fun h => (hBe h.symm).elim)
                      (fun h => (hCe h.symm).elim) (fun _ r hr => hr) (fun h _ _ => (hAe h.symm).elim) hX hbd'
                  · exact sig905_cov_clean S ha.2.2.1 ha.2.1 (hBC ▸ ha.2.1) ha.2.2.2 hX hbd'
                  · exact sig905_cov_clean S hb.2.2.1 hb.2.1 (hBC ▸ hb.2.1) hb.2.2.2 hX hbd')
                (fun i j hij X hX => by
                  have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
                  fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                    first
                    | exact (hij rfl).elim
                    | exact hB_e_cl ha.2.2.1 ha.2.1 (hBC ▸ ha.2.1) ha.2.2.2 hAe.symm hBe.symm hCe.symm X hX
                    | exact hB_e_cl ha.2.2.1 ha.2.1 (hBC ▸ ha.2.1) ha.2.2.2 hAe.symm hBe.symm hCe.symm X hXsw
                    | exact hB_e_cl hb.2.2.1 hb.2.1 (hBC ▸ hb.2.1) hb.2.2.2 hAe.symm hBe.symm hCe.symm X hX
                    | exact hB_e_cl hb.2.2.1 hb.2.1 (hBC ▸ hb.2.1) hb.2.2.2 hAe.symm hBe.symm hCe.symm X hXsw
                    | exact B_clean2 hab (sig905_clean_no_tri S ha.2.2.1 ha.2.1 (hBC ▸ ha.2.1) ha.2.2.2) (sig905_clean_no_tri S hb.2.2.1 hb.2.1 (hBC ▸ hb.2.1) hb.2.2.2) hX
                    | exact B_clean2 hab.symm (sig905_clean_no_tri S hb.2.2.1 hb.2.1 (hBC ▸ hb.2.1) hb.2.2.2) (sig905_clean_no_tri S ha.2.2.1 ha.2.1 (hBC ▸ ha.2.1) ha.2.2.2) hX
                    | exact master_le_7 S (fun h => hij (hinj h)) (hnoAe_any _) (hnoAe_any _) hX)
                (by decide)
            · -- Partition `10`: `A, B, C, e` ALL DISTINCT, 1 clean colour `a`!
              -- Use `104 + 156 = 260` -> at least one of `proj c 260, proj c 156, proj c 104` ≠ `a`!
              change c 312 ≠ c 299 at hBC
              obtain ⟨a, haL, haA, haB, haC, haE⟩ :=
                fin6_rem1 S.hAL.symm S.hBL.symm S.hCL.symm S.h182L.symm hAB hAC hAe hBC hBe hCe
              let cols : Fin 5 → Fin 6 := vec5 (c 481) (c 312) (c 299) (c 182) a
              let clen : Fin 5 → Nat := fun i => match i.val with | 0 => 2 | 1 => 2 | 2 => 2 | 3 => 1 | _ => 0
              have hinj : Function.Injective cols :=
                fin5_inj hAB hAC hAe haA.symm hBC hBe haB.symm hCe haC.symm haE.symm
              have hcov10 : ∀ (i : Fin 5) (A : Finset (Fin 6)) (X : Finset (ZMod 546)) (x : ZMod 546) (m : Nat),
                  IsClique (proj c) A X → (∀ Y, IsClique (proj c) (A.erase (cols i)) Y → Y.card ≤ m) →
                  (X.filter fun y => y ≠ x ∧ proj c (y - x) = cols i).card ≤ clen i + m := by
                intro i A X x m hX hbd'
                fin_cases i <;> dsimp only [cols, vec5, clen]
                · exact sig905_cov_le S cert_cov_A (fun _ r hr => hr) (fun h => (hAB h).elim)
                    (fun h => (hAC h).elim) (fun h => (hAe h).elim) (fun _ h _ => (hAe h).elim) hX hbd'
                · exact sig905_cov_le S cert_cov_B (fun h => (hAB h.symm).elim) (fun _ r hr => hr)
                    (fun h => (hBC h).elim) (fun h => (hBe h).elim) (fun h _ _ => (hAB h.symm).elim) hX hbd'
                · exact sig905_cov_le S cert_cov_C (fun h => (hAC h.symm).elim) (fun h => (hBC h.symm).elim)
                    (fun _ r hr => hr) (fun h => (hCe h).elim) (fun h _ _ => (hAC h.symm).elim) hX hbd'
                · exact sig905_cov_le S cert_cov_E (fun h => (hAe h.symm).elim) (fun h => (hBe h.symm).elim)
                    (fun h => (hCe h.symm).elim) (fun _ r hr => hr) (fun h _ _ => (hAe h.symm).elim) hX hbd'
                · exact sig905_cov_clean S haA haB haC haE hX hbd'
              have hnot_all : proj c 260 ≠ a ∨ proj c 156 ≠ a ∨ proj c 104 ≠ a := by
                by_contra hall
                push Not at hall
                obtain ⟨h260, h156, h104⟩ := hall
                exact sig905_clean_no_tri S haA haB haC haE 0 104 260 (by decide) (by decide) (by decide)
                  ⟨by simpa using h104, by simpa [show (260 : ZMod 546) - 104 = 156 by decide] using h156, by simpa using h260⟩
              rcases hnot_all with h260 | h156 | h104
              · let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
                  match i.val, j.val with | 0, 4 | 4, 0 | 3, 4 | 4, 3 => 6 | _, _ => 7
                refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
                  (vec5_ne S.hAL S.hBL S.hCL S.h182L haL) hcov10
                  (fun i j hij X hX => by
                    have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
                    fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                      first
                      | exact (hij rfl).elim
                      | exact hB_A_cl_260 haA haB haC haE hAB hAC hAe h260 X hX
                      | exact hB_A_cl_260 haA haB haC haE hAB hAC hAe h260 X hXsw
                      | exact hB_e_cl haA haB haC haE hAe.symm hBe.symm hCe.symm X hX
                      | exact hB_e_cl haA haB haC haE hAe.symm hBe.symm hCe.symm X hXsw
                      | exact master_le_7 S (fun h => hij (hinj h)) (hnoAe_any _) (hnoAe_any _) hX)
                  (by decide)
              · let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
                  match i.val, j.val with | 1, 4 | 4, 1 | 3, 4 | 4, 3 => 6 | _, _ => 7
                refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
                  (vec5_ne S.hAL S.hBL S.hCL S.h182L haL) hcov10
                  (fun i j hij X hX => by
                    have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
                    fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                      first
                      | exact (hij rfl).elim
                      | exact hB_B_cl_156 haA haB haC haE hAB.symm hBC hBe h156 X hX
                      | exact hB_B_cl_156 haA haB haC haE hAB.symm hBC hBe h156 X hXsw
                      | exact hB_e_cl haA haB haC haE hAe.symm hBe.symm hCe.symm X hX
                      | exact hB_e_cl haA haB haC haE hAe.symm hBe.symm hCe.symm X hXsw
                      | exact master_le_7 S (fun h => hij (hinj h)) (hnoAe_any _) (hnoAe_any _) hX)
                  (by decide)
              · let b2 : Fin 5 → Fin 5 → Nat := fun i j =>
                  match i.val, j.val with | 2, 4 | 4, 2 | 3, 4 | 4, 3 => 6 | _, _ => 7
                refine five_col_contradiction (clen := clen) (b2 := b2) hsym havoidL hinj
                  (vec5_ne S.hAL S.hBL S.hCL S.h182L haL) hcov10
                  (fun i j hij X hX => by
                    have hXsw : IsClique (proj c) {cols j, cols i} X := fun u hu v hv huv => by simpa [pair_comm] using hX u hu v hv huv
                    fin_cases i <;> fin_cases j <;> dsimp only [cols, vec5, b2] at hX hXsw ⊢ <;>
                      first
                      | exact (hij rfl).elim
                      | exact hB_C_cl_104 haA haB haC haE hAC.symm hBC.symm hCe h104 X hX
                      | exact hB_C_cl_104 haA haB haC haE hAC.symm hBC.symm hCe h104 X hXsw
                      | exact hB_e_cl haA haB haC haE hAe.symm hBe.symm hCe.symm X hX
                      | exact hB_e_cl haA haB haC haE hAe.symm hBe.symm hCe.symm X hXsw
                      | exact master_le_7 S (fun h => hij (hinj h)) (hnoAe_any _) (hnoAe_any _) hX)
                  (by decide)

/-- Ramsey-free exclusion of the `signature905` support `[65, 182, 234, 247]`,
depending **only** on `MixedPairCore.NoFive` (`S(5) ≤ 160`). -/
theorem signature905_excluded {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hform : ObstructionClosure546.mixedLabels c ⊆ [65, 182, 234, 247])
    (h65 : c 65 = c 546) (h234 : c 234 = c 546) (h247 : c 247 = c 546) : False := by
  have hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ sig905Support := by
    intro a ha hm
    have ha' := mem_labels.mp ha
    have hn : a ≠ 273 := fun he => hm (by rw [he])
    have hlist : a ∈ ObstructionClosure546.mixedLabels c :=
      ObstructionClosure546.mem_mixedLabels.mpr ⟨ha'.1, by omega, hm⟩
    exact hform hlist
  obtain ⟨h130, h416, h78, h468, h52, h494, h182L, hAL, hBL, hCL, hnotABC, hnotABe, hnotACe, hnotBCe⟩ :=
    signature905_forced hc hfive hD h65 h234 h247
  exact sig905_data_contradiction
    ⟨hc, hD, h65, h234, h247, h130, h416, h78, h468, h52, h494, h182L, hAL, hBL, hCL,
     hnotABC, hnotABe, hnotACe, hnotBCe⟩

/-- Ramsey-free row exclusion matching `ObstructionClosure546.InRow c (.listed .signature905)`. -/
theorem no_signature905_of_noFive (hfive : MixedPairCore.NoFive) {c : ℕ → Fin 6}
    (hc : ObstructionClosure546.Proper c)
    (hlow : ∀ x ∈ ObstructionClosure546.mixedLabels c, x ≠ 182 → c x = c 546) :
    ¬ ObstructionClosure546.InRow c (.listed .signature905) := by
  intro hrow
  have hlist : ObstructionClosure546.mixedLabels c = [65, 182, 234, 247] := by
    simpa [ObstructionClosure546.InRow, ObstructionClosure546.Matches,
      ObstructionClosure546.supports, ObstructionClosure546.extras,
      ObstructionClosure546.support] using hrow.2
  have h65 : c 65 = c 546 := hlow 65 (by rw [hlist]; decide) (by decide)
  have h234 : c 234 = c 546 := hlow 234 (by rw [hlist]; decide) (by decide)
  have h247 : c 247 = c 546 := hlow 247 (by rw [hlist]; decide) (by decide)
  apply signature905_excluded (show Proper 546 c from hc) hfive _ h65 h234 h247
  intro x hx
  rw [hlist] at hx
  exact hx

/-- Drop-in replacement for `ClassicalSchur.BlueprintS6.no_signature905`. -/
theorem no_signature905 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 60 → ∀ {c : ℕ → Fin 6}, ObstructionClosure546.Proper c →
    (∀ x ∈ ObstructionClosure546.mixedLabels c, x ≠ 182 → c x = c 546) →
    ¬ ObstructionClosure546.InRow c (.listed .signature905) :=
  fun hfive _ _ _ hc hlow => no_signature905_of_noFive hfive hc hlow

end ClassicalSchur.Signature905Exclusion


