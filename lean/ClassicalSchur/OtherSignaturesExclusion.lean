/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.OtherSignaturesExclusionCert
import ClassicalSchur.Reflection546Core
import ClassicalSchur.ObstructionClosure546
import ClassicalSchur.IntervalExtension
import ClassicalSchur.Ramsey

/-!
# Ramsey-Free Exclusion of `BlueprintS6.no_otherSignatures`

Proves that no proper 6-colouring `c : ℕ → Fin 6` of `[1, 546]` can have split
support `[26, 182, 195, 208]` (the `.listed .otherSignatures` row of
`ObstructionClosure546` / `BlueprintS6.lean`), using **only** `MixedPairCore.NoFive`
(`S(5) ≤ 160`) and `LowEndpoints c` — without `RamseyFour60` or `RamseyFive307`,
without `native_decide`, and without external search trees.
-/

namespace ClassicalSchur.OtherSignaturesExclusion

open Finset MixedPairCore Reflection546 OtherSignaturesExclusionCert
open scoped BigOperators

/-! ## Section 1: Multiplier-forced colour equations for `[26, 182, 195, 208]` -/

private theorem pull546_eq_p (u i : Nat) : pull546 u i = p u i := rfl

private theorem mono_two_other {c : Nat → Fin 6} (hc : Proper 546 c)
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

private theorem forced_selected_other {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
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
  obtain ⟨x, y, hx, hy, hxy, he₁, he₂, hm⟩ := mono_two_other hc hfive hD hpos hd
  obtain ⟨hr, hs⟩ := hshape x y hx hy hxy hm
  have all (t : Nat) (ht : p u x = t ∨ p u y = t ∨ p u (x + y) = t) :
      c (selected (n := 546) c t) = d x := by
    rcases ht with ht | ht | ht
    · simp [d, ht]
    · simpa [d, ht] using he₁.symm
    · simpa [d, ht] using he₂.symm.trans he₁.symm
  exact (all r hr).trans (all s hs).symm

private theorem small_indices_other (u : Nat) (I : List Nat)
    (h : (List.range' 1 161).all (fun i => !(decide (pull546 u i ∈ otherSupport)) || decide (i ∈ I)) = true) :
    ∀ i, 0 < i → i ≤ 161 → p u i ∈ otherSupport → i ∈ I := by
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

private theorem shape_single (u k r s : Nat)
    (hidx : (List.range' 1 161).all (fun i => !(decide (pull546 u i ∈ otherSupport)) || decide (i ∈ [k])) = true)
    (hkr : p u k = r) (h2ks : p u (k + k) = s) :
    ∀ x y, 0 < x → 0 < y → x + y ≤ 161 →
      ((p u x ∈ otherSupport ∧ p u y ∈ otherSupport) ∨
       (p u x ∈ otherSupport ∧ p u (x + y) ∈ otherSupport) ∨
       (p u y ∈ otherSupport ∧ p u (x + y) ∈ otherSupport)) →
      (p u x = r ∨ p u y = r ∨ p u (x + y) = r) ∧
      (p u x = s ∨ p u y = s ∨ p u (x + y) = s) := by
  have idx := small_indices_other u [k] hidx
  intro x y hx hy hz hm
  have hc : x = k ∧ y = k := by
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
  exact ⟨Or.inl hkr, Or.inr (Or.inr h2ks)⟩

private theorem matched_outside {c : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ otherSupport)
    {r : Nat} (hr : r ∈ labels) (hrD : r ∉ otherSupport) : c r = c (546 - r) := by
  by_contra h
  exact hrD (hD r hr h)

private theorem selected_of_matched {c : Nat → Fin 6} {r : Nat} (h : c r = c (546 - r)) :
    c (selected (n := 546) c r) = c r := by
  unfold selected
  split <;> simp_all

/-- Pullback-forced colour equations and forbidden merges for `otherSignatures = [26, 182, 195, 208]`. -/
theorem otherSignatures_forced {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ otherSupport)
    (h26 : c 26 = c 546) (h195 : c 195 = c 546) (h208 : c 208 = c 546) :
    c 52 = c 520 ∧ c 494 = c 520 ∧
    c 156 = c 351 ∧ c 390 = c 351 ∧
    c 130 = c 338 ∧ c 416 = c 338 ∧
    c 182 ≠ c 546 ∧
    ¬ (c 520 = c 351 ∧ c 520 = c 338) ∧
    ¬ (c 520 = c 338 ∧ c 520 = c 182) ∧
    ¬ (c 351 = c 338 ∧ c 351 = c 182) := by
  have hp1 := u_pos_checked 1 cert_pos_1
  have hp15 := u_pos_checked 15 cert_pos_15
  have hp29 := u_pos_checked 29 cert_pos_29
  have h52m : c 52 = c 494 := matched_outside hD (by decide) (by decide)
  have h52 : c 52 = c 520 := by
    have h := forced_selected_other hc hfive hD hp1 (shape_single 1 26 26 52 cert_idx_1 (by decide) (by decide))
    rw [selected_of_matched h52m] at h
    simpa [selected, h26] using h.symm
  have h494 : c 494 = c 520 := h52m.symm.trans h52
  have h156m : c 156 = c 390 := matched_outside hD (by decide) (by decide)
  have h156 : c 156 = c 351 := by
    have h := forced_selected_other hc hfive hD hp15 (shape_single 15 13 195 156 cert_idx_15 (by decide) (by decide))
    rw [selected_of_matched h156m] at h
    simpa [selected, h195] using h.symm
  have h390 : c 390 = c 351 := h156m.symm.trans h156
  have h130m : c 130 = c 416 := matched_outside hD (by decide) (by decide)
  have h130 : c 130 = c 338 := by
    have h := forced_selected_other hc hfive hD hp29 (shape_single 29 26 208 130 cert_idx_29 (by decide) (by decide))
    rw [selected_of_matched h130m] at h
    simpa [selected, h208] using h.symm
  have h416 : c 416 = c 338 := h130m.symm.trans h130
  refine ⟨h52, h494, h156, h390, h130, h416, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hc 26 182 (by decide) (by decide) (by decide) ⟨h26.trans h.symm, h.trans h208.symm⟩
  · rintro ⟨h12, h13⟩
    exact hc 52 338 (by decide) (by decide) (by decide)
      ⟨h52.trans h13, h13.symm.trans (h12.trans h390.symm)⟩
  · rintro ⟨h13, h1e⟩
    exact hc 52 130 (by decide) (by decide) (by decide)
      ⟨h52.trans (h13.trans h130.symm), h130.trans (h13.symm.trans h1e)⟩
  · rintro ⟨h23, h2e⟩
    exact hc 156 182 (by decide) (by decide) (by decide)
      ⟨h156.trans h2e, h2e.symm.trans h23⟩

/-! ## Section 2: `ZMod 546` ↔ `Fin 42` arithmetic bridges and `GraphHyp5` -/

private def z13 (a : Fin 42) : ZMod 546 := ((13 * a.val : Nat) : ZMod 546)
private def z13Nat (a : Nat) : ZMod 546 := ((13 * (a % 42) : Nat) : ZMod 546)

private theorem z13_eq_z13Nat (a : Fin 42) : z13 a = z13Nat a.val := by
  unfold z13 z13Nat; rw [Nat.mod_eq_of_lt a.isLt]

private theorem z13_val (a : Fin 42) : (z13 a).val = 13 * a.val := by
  unfold z13
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := a.isLt; omega)]

private theorem z13Nat_val {a : Nat} (ha : a < 42) : (z13Nat a).val = 13 * a := by
  unfold z13Nat
  rw [Nat.mod_eq_of_lt ha, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem z13_inj : Function.Injective z13 := by
  intro a b h
  have hv := congrArg ZMod.val h
  rw [z13_val, z13_val] at hv
  exact Fin.ext (by omega)

private theorem z13Nat_inj {a b : Nat} (ha : a < 42) (hb : b < 42) (h : z13Nat a = z13Nat b) :
    a = b := by
  have hv := congrArg ZMod.val h
  rw [z13Nat_val ha, z13Nat_val hb] at hv
  omega

private theorem z13_zero : z13 ⟨0, by decide⟩ = 0 := by decide

private theorem z13_eq_zero_iff (a : Fin 42) : z13 a = 0 ↔ a.val = 0 := by
  constructor
  · intro h; have hv := congrArg ZMod.val h; rw [z13_val] at hv; simp at hv; omega
  · intro h; exact (congrArg z13 (Fin.ext h)).trans z13_zero

private theorem z13_add (a b : Fin 42) :
    z13 a + z13 b = z13 ⟨(a.val + b.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
  apply ZMod.val_injective
  rw [ZMod.val_add, z13_val, z13_val, z13_val]
  dsimp only
  have ha := a.isLt; have hb := b.isLt
  omega

private theorem z13_sub (a b : Fin 42) : z13 b - z13 a = z13 (diff42 a b) := by
  apply Eq.symm
  apply eq_sub_of_add_eq
  rw [z13_add]
  apply congrArg z13
  ext
  simp only [diff42]
  have ha := a.isLt; have hb := b.isLt
  omega

private theorem z13_neg (a : Fin 42) :
    -z13 a = z13 ⟨(42 - a.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
  apply neg_eq_of_add_eq_zero_right
  rw [z13_add]
  have ha := a.isLt
  have h0 : (a.val + (42 - a.val) % 42) % 42 = 0 := by omega
  exact (congrArg z13 (Fin.ext h0)).trans z13_zero

private theorem z13Nat_sub {a b : Nat} (ha : a < 42) (hb : b < 42) :
    z13Nat b - z13Nat a = z13 ⟨(b + 42 - a) % 42, Nat.mod_lt _ (by decide)⟩ := by
  simpa [z13_eq_z13Nat, diff42] using z13_sub ⟨a, ha⟩ ⟨b, hb⟩

private theorem z13Nat_add (a b : Nat) : z13Nat a + z13Nat b = z13Nat ((a + b) % 42) := by
  have h := z13_add ⟨a % 42, Nat.mod_lt _ (by decide)⟩ ⟨b % 42, Nat.mod_lt _ (by decide)⟩
  simpa [z13_eq_z13Nat, z13Nat, Nat.add_mod] using h

private theorem z13Nat_neg (a : Nat) : -z13Nat a = z13Nat ((42 - a % 42) % 42) := by
  have h := z13_neg ⟨a % 42, Nat.mod_lt _ (by decide)⟩
  simpa [z13_eq_z13Nat, z13Nat] using h

private theorem zmod_sub_val (a b : ZMod 546) :
    (b - a).val = (b.val + 546 - a.val) % 546 := by
  have ha := a.val_lt; have hb := b.val_lt
  have h1 : b - a = ((b.val + 546 - a.val : Nat) : ZMod 546) := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    have hba : (b - a + a).val = b.val := by rw [sub_add_cancel]
    rw [ZMod.val_add] at hba
    have hlt := (b - a).val_lt
    omega
  rw [h1, ZMod.val_natCast]

private theorem z13Nat_rep42_eq_or_neg (d : Nat) :
    z13Nat (rep42 d) = z13Nat d ∨ z13Nat (rep42 d) = -z13Nat d := by
  unfold rep42
  by_cases h : d % 42 ≤ 42 - d % 42
  · left; rw [Nat.min_eq_left h]; simp [z13Nat]
  · right; rw [Nat.min_eq_right (by omega), z13Nat_neg]; simp [z13Nat]

private theorem z13_forced_rep42 (pid : Fin 8) (d : Nat) :
    forcedNat pid (rep42 d) = forcedNat pid d := by
  unfold forcedNat rep42
  by_cases h : d % 42 ≤ 42 - d % 42
  · rw [Nat.min_eq_left h]; simp
  · rw [Nat.min_eq_right (by omega)]
    have := cert_forced_neg pid ⟨d % 42, Nat.mod_lt _ (by decide)⟩
    simpa using this

private theorem tri_props_unpack (pid : Fin 8) (i : Fin 5) :
    (specVerts42 pid i).Nodup ∧
    (⟨0, by decide⟩ : Fin 42) ∉ specVerts42 pid i ∧
    (∀ u v : Fin 42, specTri42 pid i u v = true →
      u ≠ v ∧ u ∈ specVerts42 pid i ∧ v ∈ specVerts42 pid i ∧
      specTri42 pid i v u = true ∧ (u ∈ specVC42 pid i ∨ v ∈ specVC42 pid i) ∧
      specTri42 pid i ⟨(42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩
                      ⟨(42 - v.val) % 42, Nat.mod_lt _ (by decide)⟩ = true ∧
      specTri42 pid i ⟨(42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩
                      ⟨(v.val + 42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩ = true) ∧
    (∀ u ∈ specVerts42 pid i, ∀ v ∈ specVerts42 pid i, ∀ w ∈ specVerts42 pid i,
      ¬ (specTri42 pid i u v = true ∧ specTri42 pid i u w = true ∧ specTri42 pid i v w = true)) := by
  have hall := List.all_eq_true.mp (cert_tri_props_all pid) i (by simp [all5])
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨hnd, h0⟩, hpair⟩, hno3⟩
  refine ⟨hnd, ?_, ?_, ?_⟩
  · intro hm
    rw [decide_eq_false_iff_not] at h0
    exact h0 hm
  · intro u v huv
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hpair u (by simp [all42])) v (by simp [all42])
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp
    rcases hp with hfls | ⟨⟨⟨⟨⟨⟨hne, hu⟩, hv⟩, hsym⟩, hvc⟩, hneg⟩, hsh⟩
    · rw [huv] at hfls; exact Bool.noConfusion hfls
    · exact ⟨hne, hu, hv, hsym, hvc, hneg, hsh⟩
  · intro u hu v hv w hw ⟨h1, h2, h3⟩
    have h3' := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hno3 u hu) v hv) w hw
    simp [h1, h2, h3] at h3'

private theorem isTri42_perm (pid : Fin 8) (i : Fin 5) {u v w : Fin 42}
    (h : isTri42 pid i u v w = true) :
    isTri42 pid i u w v = true ∧ isTri42 pid i v u w = true := by
  unfold isTri42 at h ⊢
  have hp := (tri_props_unpack pid i).2.2.1 _ _ h
  constructor
  · exact hp.2.2.2.1
  · have hsh := hp.2.2.2.2.2.2
    have h1 : (⟨(42 - (v.val + 42 - u.val) % 42) % 42, Nat.mod_lt _ (by decide)⟩ : Fin 42) =
              ⟨(u.val + 42 - v.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp only; have := u.isLt; have := v.isLt; omega
    have h2 : (⟨((w.val + 42 - u.val) % 42 + 42 - (v.val + 42 - u.val) % 42) % 42, Nat.mod_lt _ (by decide)⟩ : Fin 42) =
              ⟨(w.val + 42 - v.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
      ext; dsimp only; have := u.isLt; have := v.isLt; have := w.isLt; omega
    rwa [h1, h2] at hsh

/-- Unified 5-colour symmetric difference-graph hypothesis for partition `pid : Fin 8`. -/
private structure GraphHyp5 (pid : Fin 8) (f : ZMod 546 → Fin 6) (col : Fin 5 → Fin 6) : Prop where
  symm : ∀ x ≠ 0, f (-x) = f x
  col_inj : Function.Injective col
  cover5 : ∀ x ≠ 0, ∃ i : Fin 5, f x = col i
  forced_ok : ∀ d : Fin 42, ∀ i : Fin 5, specForced pid d = some i → f (z13 d) = col i
  tri_ok : ∀ (i : Fin 5) (u v : ZMod 546), u ≠ 0 → v ≠ 0 → u ≠ v →
    f u = col i → f v = col i → f (v - u) = col i →
    ∃ a b : Fin 42, u = z13 a ∧ v = z13 b ∧ specTri42 pid i a b = true

private def IsClique5 (f : ZMod 546 → Fin 6) (col : Fin 5 → Fin 6)
    (A : Finset (Fin 5)) (X : Finset (ZMod 546)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ i ∈ A, f (y - x) = col i

private theorem isClique5_subset {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    {A : Finset (Fin 5)} {X Y : Finset (ZMod 546)} (hYX : Y ⊆ X) (hX : IsClique5 f col A X) :
    IsClique5 f col A Y := fun x hx y hy hxy => hX x (hYX hx) y (hYX hy) hxy

private theorem isClique5_translate {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    {A : Finset (Fin 5)} {X : Finset (ZMod 546)} (hX : IsClique5 f col A X) (t : ZMod 546) :
    IsClique5 f col A (X.image (· - t)) := by
  intro a ha b hb hab
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  have hxy : x ≠ y := fun h => hab (by rw [h])
  simpa [sub_sub_sub_cancel_right] using hX x hx y hy hxy

private theorem card_translate (X : Finset (ZMod 546)) (t : ZMod 546) :
    (X.image (· - t)).card = X.card :=
  card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)

private theorem clique5_cover_step {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {A : Finset (Fin 5)} {X : Finset (ZMod 546)}
    (hX : IsClique5 f col A X) (b : Fin 5 → Nat)
    (hdeg : ∀ x ∈ X, ∀ i ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ b i) :
    X.card ≤ 1 + ∑ i ∈ A, b i := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · let Y := X.erase x
    have hYcard : Y.card + 1 = X.card := by
      rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x, hx⟩; omega
    have hpart : Y.card = ∑ i ∈ A, (Y.filter fun y => f (y - x) = col i).card := by
      rw [← card_biUnion]
      · congr 1; ext y
        simp only [mem_biUnion, mem_filter, Y, mem_erase]
        constructor
        · intro hy; obtain ⟨i, hi, hf⟩ := hX x hx y hy.2 hy.1.symm; exact ⟨i, hi, hy, hf⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun y h1 h2 =>
          hne (H.col_inj ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    have hsum : ∑ i ∈ A, (Y.filter fun y => f (y - x) = col i).card ≤ ∑ i ∈ A, b i := by
      apply sum_le_sum; intro i hi
      have heq : Y.filter (fun y => f (y - x) = col i) = X.filter (fun y => y ≠ x ∧ f (y - x) = col i) := by
        ext y; simp [Y, and_assoc, and_left_comm]
      rw [heq]; exact hdeg x hx i hi
    omega

private theorem clique5_handshaking {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {A : Finset (Fin 5)} {X : Finset (ZMod 546)}
    (hX : IsClique5 f col A X) (b : Fin 5 → Nat)
    (hdeg : ∀ x ∈ X, ∀ i ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ b i)
    {i₀ : Fin 5} (hi₀ : i₀ ∈ A) (hodd_s : (1 + ∑ i ∈ A, b i) % 2 = 1) (hodd_b : b i₀ % 2 = 1) :
    X.card ≤ (1 + ∑ i ∈ A, b i) - 1 := by
  classical
  have hle := clique5_cover_step H hX b hdeg
  by_contra hgt
  have hcard : X.card = 1 + ∑ i ∈ A, b i := by omega
  have hreg : ∀ x ∈ X, (X.filter fun y => y ≠ x ∧ f (y - x) = col i₀).card = b i₀ := by
    intro x hx
    let Y := X.erase x
    have hpart : Y.card = ∑ i ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card := by
      rw [← card_biUnion]
      · congr 1; ext y
        simp only [mem_biUnion, mem_filter, Y, mem_erase]
        constructor
        · intro hy; obtain ⟨i, hi, hf⟩ := hX x hx y hy.2 hy.1.symm; exact ⟨i, hi, hy.2, hy.1, hf⟩
        · rintro ⟨_, _, hy, hne, _⟩; exact ⟨hne, hy⟩
      · intro c₁ _ c₂ _ hne
        exact Finset.disjoint_left.mpr fun y h1 h2 =>
          hne (H.col_inj ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))
    have hYcard : Y.card = ∑ i ∈ A, b i := by rw [card_erase_of_mem hx, hcard]; omega
    have hsum_eq : ∑ i ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card = ∑ i ∈ A, b i :=
      hpart.symm.trans hYcard
    have hrest : ∑ i ∈ A.erase i₀, (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ ∑ i ∈ A.erase i₀, b i :=
      sum_le_sum fun i hi => hdeg x hx i (mem_of_mem_erase hi)
    have h1 := add_sum_erase A (fun i => (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card) hi₀
    have h2 := add_sum_erase A b hi₀
    have hbi := hdeg x hx i₀ hi₀
    omega
  let E := (X ×ˢ X).filter fun p => p.1 ≠ p.2 ∧ f (p.2 - p.1) = col i₀
  have hEodd : E.card % 2 = 1 := by
    have h1 : E.card = ∑ x ∈ X, (X.filter fun y => y ≠ x ∧ f (y - x) = col i₀).card := by
      simp only [E, Finset.card_filter, Finset.sum_product]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      by_cases h : x ≠ y ∧ f (y - x) = col i₀
      · have h' : y ≠ x ∧ f (y - x) = col i₀ := ⟨h.1.symm, h.2⟩; simp [h, h']
      · have h' : ¬ (y ≠ x ∧ f (y - x) = col i₀) := fun h' => h ⟨h'.1.symm, h'.2⟩; simp [h, h']
    rw [h1, sum_congr rfl (fun x hx => hreg x hx), sum_const, smul_eq_mul, hcard]
    rw [Nat.mul_mod, hodd_s, hodd_b]
  let Elo := E.filter fun p => p.1.val < p.2.val
  let Ehi := E.filter fun p => p.2.val < p.1.val
  have hEsym : ∀ p ∈ E, (p.2, p.1) ∈ E := by
    intro p hp; have hp' := mem_filter.mp hp; have hm := mem_product.mp hp'.1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hm.2, hm.1⟩, hp'.2.1.symm, ?_⟩
    rw [show p.1 - p.2 = -(p.2 - p.1) by abel, H.symm _ (sub_ne_zero.mpr hp'.2.1.symm)]
    exact hp'.2.2
  have hEcard : E.card = Elo.card + Ehi.card := by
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
    rw [← card_union_of_disjoint hdisj, hun]
  have hEeq : Ehi.card = Elo.card := by
    have himg : Elo.image (fun p => (p.2, p.1)) = Ehi := by
      ext p; simp only [mem_image, mem_filter, Elo, Ehi]
      constructor
      · rintro ⟨q, ⟨hq, hlt⟩, rfl⟩; exact ⟨hEsym q hq, hlt⟩
      · rintro ⟨hp, hlt⟩; exact ⟨(p.2, p.1), ⟨hEsym p hp, hlt⟩, rfl⟩
    rw [← himg, card_image_of_injective _ (fun p q h => by cases p; cases q; simp_all)]
  omega

private theorem nbr_cover_card_le {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {A : Finset (Fin 5)} {X : Finset (ZMod 546)}
    (hX : IsClique5 f col A X) {x : ZMod 546} {i : Fin 5} {m : Nat}
    (hbound : ∀ Y : Finset (ZMod 546), IsClique5 f col (A.erase i) Y → Y.card ≤ m) :
    (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ m + (specVC42 pid i).length := by
  classical
  let N := X.filter fun y => y ≠ x ∧ f (y - x) = col i
  let K : Finset (ZMod 546) := ((specVC42 pid i).map fun u => z13 u + x).toFinset
  have hK : K.card ≤ (specVC42 pid i).length := (List.toFinset_card_le _).trans (by simp)
  have hcl : IsClique5 f col (A.erase i) (N \ K) := by
    intro u hu v hv huv
    have huF := mem_filter.mp (mem_sdiff.mp hu).1
    have hvF := mem_filter.mp (mem_sdiff.mp hv).1
    obtain ⟨j, hjA, hfj⟩ := hX u huF.1 v hvF.1 huv
    refine ⟨j, mem_erase.mpr ⟨?_, hjA⟩, hfj⟩
    intro hji; subst hji
    have hu0 : u - x ≠ 0 := sub_ne_zero.mpr huF.2.1
    have hv0 : v - x ≠ 0 := sub_ne_zero.mpr hvF.2.1
    have huv0 : u - x ≠ v - x := fun h => huv (sub_left_inj.mp h)
    have hdif : (v - x) - (u - x) = v - u := by abel
    obtain ⟨a, b, ha, hb, hab⟩ := H.tri_ok j _ _ hu0 hv0 huv0 huF.2.2 hvF.2.2 (by rw [hdif]; exact hfj)
    rcases (tri_props_unpack pid j).2.2.1 a b hab |>.2.2.2.2.1 with haVC | hbVC
    · exact (mem_sdiff.mp hu).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, haVC, by rw [← ha]; abel⟩))
    · exact (mem_sdiff.mp hv).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b, hbVC, by rw [← hb]; abel⟩))
  have hle : (N \ K).card ≤ m := hbound (N \ K) hcl
  have hsplit : N.card ≤ (N \ K).card + K.card := by
    have := card_le_card (show N ⊆ (N \ K) ∪ K by intro y hy; by_cases h : y ∈ K <;> simp [hy, h])
    exact this.trans (card_union_le _ _)
  change N.card ≤ m + (specVC42 pid i).length
  omega

private theorem B_empty5 {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    {X : Finset (ZMod 546)} (hX : IsClique5 f col ∅ X) : X.card ≤ 1 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hsub : X ⊆ {x} := by
      intro y hy; by_contra hne
      obtain ⟨_, hi, _⟩ := hX x hx y hy (by simpa [eq_comm] using hne)
      simp at hi
    exact (card_le_card hsub).trans (by simp)

private theorem B_mono5 {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) (i : Fin 5) {X : Finset (ZMod 546)} (hX : IsClique5 f col {i} X) :
    X.card ≤ specMono pid i := by
  classical
  unfold specMono
  by_cases hemp : (specVerts42 pid i).isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hno : ∀ x y z : ZMod 546, x ≠ y → y ≠ z → x ≠ z →
        ¬ (f (y - x) = col i ∧ f (z - y) = col i ∧ f (z - x) = col i) := by
      intro x y z hxy hyz hxz ⟨h1, h2, h3⟩
      obtain ⟨a, _, _, _, hab⟩ := H.tri_ok i (y - x) (z - x) (sub_ne_zero.mpr hxy.symm)
        (sub_ne_zero.mpr hxz.symm) (fun h => hyz (sub_left_inj.mp h)) h1 h3
        (by rw [show (z - x) - (y - x) = z - y by abel]; exact h2)
      have ha := ((tri_props_unpack pid i).2.2.1 _ _ hab).2.1
      cases hnil : specVerts42 pid i with
      | nil => simp [hnil] at ha
      | cons _ _ => simp [hnil] at hemp
    have h := clique5_cover_step H hX (fun _ => 1) fun x _ j hj => by
      rw [mem_singleton.mp hj]
      have hcl : IsClique5 f col ∅ (X.filter fun y => y ≠ x ∧ f (y - x) = col i) := by
        intro u hu v hv huv
        have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
        obtain ⟨k, hk, hfk⟩ := hX u hu'.1 v hv'.1 huv
        rw [mem_singleton.mp hk] at hfk
        exact (hno x u v hu'.2.1.symm huv hv'.2.1.symm ⟨hu'.2.2, hfk, hv'.2.2⟩).elim
      exact B_empty5 hcl
    simpa using h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · by_contra hgt
      let Y := (X.image (· - x)).erase 0
      have h0mem : (0 : ZMod 546) ∈ X.image (· - x) := mem_image.mpr ⟨x, hx, sub_self x⟩
      have hYcard : Y.card ≥ 3 := by
        have : Y.card + 1 = X.card := by
          rw [card_erase_of_mem h0mem, card_translate]; have := card_pos.mpr ⟨x, hx⟩; omega
        omega
      have hYcl : IsClique5 f col {i} (X.image (· - x)) := isClique5_translate hX x
      obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :
          ∃ u₁ ∈ Y, ∃ u₂ ∈ Y, ∃ u₃ ∈ Y, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
        obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < Y.card)
        obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁]; omega : 0 < (Y.erase u₁).card)
        obtain ⟨u₃, hu₃⟩ := card_pos.mp (by
          rw [card_erase_of_mem hu₂, card_erase_of_mem hu₁]; omega : 0 < ((Y.erase u₁).erase u₂).card)
        have hu2' := mem_erase.mp hu₂
        have hu3' := mem_erase.mp hu₃
        have hu3'' := mem_erase.mp hu3'.2
        exact ⟨u₁, hu₁, u₂, hu2'.2, u₃, hu3''.2, hu2'.1.symm, hu3''.1.symm, hu3'.1.symm⟩
      have edgeTri : ∀ p q : ZMod 546, p ∈ Y → q ∈ Y → p ≠ q →
          ∃ a b : Fin 42, p = z13 a ∧ q = z13 b ∧ specTri42 pid i a b = true := by
        intro p q hp hq hpq
        have hp' := mem_erase.mp hp; have hq' := mem_erase.mp hq
        obtain ⟨j1, hj1, hf1⟩ := hYcl 0 h0mem p hp'.2 hp'.1.symm
        obtain ⟨j2, hj2, hf2⟩ := hYcl 0 h0mem q hq'.2 hq'.1.symm
        obtain ⟨j3, hj3, hf3⟩ := hYcl p hp'.2 q hq'.2 hpq
        rw [mem_singleton.mp hj1, sub_zero] at hf1
        rw [mem_singleton.mp hj2, sub_zero] at hf2
        rw [mem_singleton.mp hj3] at hf3
        exact H.tri_ok i p q hp'.1 hq'.1 hpq hf1 hf2 hf3
      obtain ⟨a₁, a₂, h_u1, h_u2, hab12⟩ := edgeTri u₁ u₂ hu₁ hu₂ h12
      obtain ⟨a₁', a₃, h_u1', h_u3, hab13⟩ := edgeTri u₁ u₃ hu₁ hu₃ h13
      obtain ⟨a₂', a₃', h_u2', h_u3', hab23⟩ := edgeTri u₂ u₃ hu₂ hu₃ h23
      have ea1 : a₁' = a₁ := z13_inj (h_u1'.symm.trans h_u1)
      have ea2 : a₂' = a₂ := z13_inj (h_u2'.symm.trans h_u2)
      have ea3 : a₃' = a₃ := z13_inj (h_u3'.symm.trans h_u3)
      rw [ea1] at hab13; rw [ea2] at hab23; rw [ea3] at hab23
      have hp := tri_props_unpack pid i
      exact hp.2.2.2 a₁ (hp.2.2.1 _ _ hab12).2.1 a₂ (hp.2.2.1 _ _ hab12).2.2.1
        a₃ (hp.2.2.1 _ _ hab13).2.2.1 ⟨hab12, hab13, hab23⟩

/-! ## Section 3: Pair-problem abstraction, Stage-1 `checkDegBasic`, and Stage-2 `checkLocalTau` -/

private structure PairHyp (pid : Fin 8) (a b : Fin 5) (f : ZMod 546 → Fin 6) (colA colB : Fin 6) : Prop where
  symm : ∀ x ≠ 0, f (-x) = f x
  col_ne : colA ≠ colB
  a_ne_b : a ≠ b
  triA : ∀ u v : ZMod 546, u ≠ 0 → v ≠ 0 → u ≠ v →
    f u = colA → f v = colA → f (v - u) = colA →
    ∃ x y : Fin 42, u = z13 x ∧ v = z13 y ∧ specTri42 pid a x y = true
  triB : ∀ u v : ZMod 546, u ≠ 0 → v ≠ 0 → u ≠ v →
    f u = colB → f v = colB → f (v - u) = colB →
    ∃ x y : Fin 42, u = z13 x ∧ v = z13 y ∧ specTri42 pid b x y = true
  forced_ab : ∀ d : Fin 42, ∀ c : Fin 5, specForced pid d = some c →
    (c = a → f (z13 d) = colA) ∧
    (c = b → f (z13 d) = colB) ∧
    (c ≠ a → c ≠ b → f (z13 d) ≠ colA ∧ f (z13 d) ≠ colB)

private theorem pairHyp_of_graphHyp5 {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {a b : Fin 5} (hab : a ≠ b) :
    PairHyp pid a b f (col a) (col b) := by
  refine ⟨H.symm, fun h => hab (H.col_inj h), hab, H.tri_ok a, H.tri_ok b, ?_⟩
  intro d c hc
  have hf := H.forced_ok d c hc
  exact ⟨fun h => h ▸ hf, fun h => h ▸ hf,
    fun hca hcb => ⟨fun h => hca (H.col_inj (hf.symm.trans h)), fun h => hcb (H.col_inj (hf.symm.trans h))⟩⟩

private theorem pairHyp_transfer {p1 p2 : Fin 8} {a1 b1 a2 b2 : Fin 5}
    {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp p1 a1 b1 f colA colB) (hab2 : a2 ≠ b2)
    (hsame : samePairProblem p1 a1 b1 p2 a2 b2 = true) :
    PairHyp p2 a2 b2 f colA colB := by
  simp only [samePairProblem, Bool.and_eq_true] at hsame
  rcases hsame with ⟨htri, hfc⟩
  have htri_eq : ∀ u v : Fin 42, specTri42 p1 a1 u v = specTri42 p2 a2 u v ∧
      specTri42 p1 b1 u v = specTri42 p2 b2 u v := by
    intro u v
    have h := List.all_eq_true.mp (List.all_eq_true.mp htri u (by simp [all42])) v (by simp [all42])
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
  refine ⟨P.symm, P.col_ne, hab2, ?_, ?_, ?_⟩
  · intro u v hu hv huv h1 h2 h3
    obtain ⟨x, y, hx, hy, hxy⟩ := P.triA u v hu hv huv h1 h2 h3
    exact ⟨x, y, hx, hy, (htri_eq x y).1 ▸ hxy⟩
  · intro u v hu hv huv h1 h2 h3
    obtain ⟨x, y, hx, hy, hxy⟩ := P.triB u v hu hv huv h1 h2 h3
    exact ⟨x, y, hx, hy, (htri_eq x y).2 ▸ hxy⟩
  · intro d c2 hc2
    have hfd := List.all_eq_true.mp hfc d (by simp [all42])
    simp only [beq_iff_eq] at hfd
    rw [hc2] at hfd
    cases h1 : specForced p1 d with
    | none =>
      rw [h1] at hfd
      dsimp only at hfd
      split_ifs at hfd
    | some c1 =>
      rw [h1] at hfd
      dsimp only at hfd
      have hp := P.forced_ab d c1 h1
      refine ⟨?_, ?_, ?_⟩
      · intro heq; rw [heq] at hfd
        split_ifs at hfd <;> simp_all [P.a_ne_b, P.a_ne_b.symm]
      · intro heq; rw [heq] at hfd
        split_ifs at hfd <;> simp_all [P.a_ne_b, P.a_ne_b.symm, hab2.symm]
      · intro hca2 hcb2
        split_ifs at hfd <;> simp_all [P.a_ne_b, P.a_ne_b.symm]

private theorem pairHyp_triB_fin42 {pid : Fin 8} {a b : Fin 5} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp pid a b f colA colB) {u v w : Fin 42}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : f (z13 v - z13 u) = colB) (h2 : f (z13 w - z13 u) = colB) (h3 : f (z13 w - z13 v) = colB) :
    isTri42 pid b u v w = true := by
  have hd1 : z13 v - z13 u ≠ 0 := sub_ne_zero.mpr (fun h => huv (z13_inj h).symm)
  have hd2 : z13 w - z13 u ≠ 0 := sub_ne_zero.mpr (fun h => huw (z13_inj h).symm)
  have hd12 : z13 v - z13 u ≠ z13 w - z13 u := fun h => hvw (z13_inj (sub_left_inj.mp h))
  have hsub : (z13 w - z13 u) - (z13 v - z13 u) = z13 w - z13 v := by abel
  obtain ⟨x, y, hx, hy, hxy⟩ := P.triB _ _ hd1 hd2 hd12 h1 h2 (by rw [hsub]; exact h3)
  rw [z13_sub] at hx hy
  have hx' : x = diff42 u v := z13_inj hx.symm
  have hy' : y = diff42 u w := z13_inj hy.symm
  subst hx'; subst hy'
  exact hxy

private theorem pairHyp_triA_fin42 {pid : Fin 8} {a b : Fin 5} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp pid a b f colA colB) {u v w : Fin 42}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : f (z13 v - z13 u) = colA) (h2 : f (z13 w - z13 u) = colA) (h3 : f (z13 w - z13 v) = colA) :
    isTri42 pid a u v w = true := by
  have hd1 : z13 v - z13 u ≠ 0 := sub_ne_zero.mpr (fun h => huv (z13_inj h).symm)
  have hd2 : z13 w - z13 u ≠ 0 := sub_ne_zero.mpr (fun h => huw (z13_inj h).symm)
  have hd12 : z13 v - z13 u ≠ z13 w - z13 u := fun h => hvw (z13_inj (sub_left_inj.mp h))
  have hsub : (z13 w - z13 u) - (z13 v - z13 u) = z13 w - z13 v := by abel
  obtain ⟨x, y, hx, hy, hxy⟩ := P.triA _ _ hd1 hd2 hd12 h1 h2 (by rw [hsub]; exact h3)
  rw [z13_sub] at hx hy
  have hx' : x = diff42 u v := z13_inj hx.symm
  have hy' : y = diff42 u w := z13_inj hy.symm
  subst hx'; subst hy'
  exact hxy

private theorem pairHyp_mono_bound {pid : Fin 8} {a b : Fin 5} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp pid a b f colA colB) :
    (∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = colA) → Y.card ≤ specMono pid a) ∧
    (∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = colB) → Y.card ≤ specMono pid b) := by
  have mk : ∀ (i : Fin 5) (c : Fin 6),
      (∀ u v : ZMod 546, u ≠ 0 → v ≠ 0 → u ≠ v → f u = c → f v = c → f (v - u) = c →
        ∃ x y : Fin 42, u = z13 x ∧ v = z13 y ∧ specTri42 pid i x y = true) →
      ∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = c) → Y.card ≤ specMono pid i := by
    intro i c htri Y hY
    classical
    unfold specMono
    by_cases hemp : (specVerts42 pid i).isEmpty = true
    · simp only [hemp, ↓reduceIte]
      by_contra hgt
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :
          ∃ x ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < Y.card)
        obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < (Y.erase x).card)
        obtain ⟨z, hz⟩ := card_pos.mp (by
          rw [card_erase_of_mem hy, card_erase_of_mem hx]; omega : 0 < ((Y.erase x).erase y).card)
        exact ⟨x, hx, y, (mem_erase.mp hy).2, z, (mem_erase.mp (mem_erase.mp hz).2).2,
          (mem_erase.mp hy).1.symm, (mem_erase.mp (mem_erase.mp hz).2).1.symm, (mem_erase.mp hz).1.symm⟩
      obtain ⟨u, _, _, _, huv⟩ := htri (y - x) (z - x) (sub_ne_zero.mpr hxy.symm)
        (sub_ne_zero.mpr hxz.symm) (fun h => hyz (sub_left_inj.mp h))
        (hY x hx y hy hxy) (hY x hx z hz hxz) (by rw [show (z - x) - (y - x) = z - y by abel]; exact hY y hy z hz hyz)
      have hu := ((tri_props_unpack pid i).2.2.1 _ _ huv).2.1
      cases hnil : specVerts42 pid i with
      | nil => simp [hnil] at hu
      | cons _ _ => simp [hnil] at hemp
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rcases Y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · by_contra hgt
        let W := (Y.image (· - x)).erase 0
        have h0 : (0 : ZMod 546) ∈ Y.image (· - x) := mem_image.mpr ⟨x, hx, sub_self x⟩
        have hWcard : W.card ≥ 3 := by
          have : W.card + 1 = Y.card := by rw [card_erase_of_mem h0, card_translate]; have := card_pos.mpr ⟨x, hx⟩; omega
          omega
        have hWedge : ∀ u ∈ Y.image (· - x), ∀ v ∈ Y.image (· - x), u ≠ v → f (v - u) = c := by
          intro u hu v hv huv
          obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
          obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
          simpa [sub_sub_sub_cancel_right] using hY u' hu' v' hv' (fun h => huv (by rw [h]))
        obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :
            ∃ u₁ ∈ W, ∃ u₂ ∈ W, ∃ u₃ ∈ W, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
          obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < W.card)
          obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁]; omega : 0 < (W.erase u₁).card)
          obtain ⟨u₃, hu₃⟩ := card_pos.mp (by
            rw [card_erase_of_mem hu₂, card_erase_of_mem hu₁]; omega : 0 < ((W.erase u₁).erase u₂).card)
          exact ⟨u₁, hu₁, u₂, (mem_erase.mp hu₂).2, u₃, (mem_erase.mp (mem_erase.mp hu₃).2).2,
            (mem_erase.mp hu₂).1.symm, (mem_erase.mp (mem_erase.mp hu₃).2).1.symm, (mem_erase.mp hu₃).1.symm⟩
        have eT : ∀ p ∈ W, ∀ q ∈ W, p ≠ q → ∃ x₁ x₂ : Fin 42, p = z13 x₁ ∧ q = z13 x₂ ∧ specTri42 pid i x₁ x₂ = true := by
          intro p hp q hq hpq
          have hp' := mem_erase.mp hp; have hq' := mem_erase.mp hq
          exact htri p q hp'.1 hq'.1 hpq
            (by simpa using hWedge 0 h0 p hp'.2 hp'.1.symm)
            (by simpa using hWedge 0 h0 q hq'.2 hq'.1.symm)
            (hWedge p hp'.2 q hq'.2 hpq)
        obtain ⟨a₁, a₂, hu1, hu2, h12'⟩ := eT u₁ hu₁ u₂ hu₂ h12
        obtain ⟨a₁', a₃, hu1', hu3, h13'⟩ := eT u₁ hu₁ u₃ hu₃ h13
        obtain ⟨a₂', a₃', hu2', hu3', h23'⟩ := eT u₂ hu₂ u₃ hu₃ h23
        have e1 : a₁' = a₁ := z13_inj (hu1'.symm.trans hu1)
        have e2 : a₂' = a₂ := z13_inj (hu2'.symm.trans hu2)
        have e3 : a₃' = a₃ := z13_inj (hu3'.symm.trans hu3)
        rw [e1] at h13'; rw [e2] at h23'; rw [e3] at h23'
        have hp := tri_props_unpack pid i
        exact hp.2.2.2 a₁ (hp.2.2.1 _ _ h12').2.1 a₂ (hp.2.2.1 _ _ h12').2.2.1
          a₃ (hp.2.2.1 _ _ h13').2.2.1 ⟨h12', h13', h23'⟩
  exact ⟨mk a colA P.triA, mk b colB P.triB⟩

private theorem hasGoodQ_of_sublist (pid : Fin 8) (a b : Fin 5)
    (extraOk : List (Fin 42) → Fin 42 → Bool)
    (extraMono : ∀ c₁ c₂ x, (∀ u ∈ c₁, u ∈ c₂) → extraOk c₂ x = true → extraOk c₁ x = true)
    (rest : List (Fin 42)) :
    ∀ (k : Nat) (chosen sub : List (Fin 42)),
      sub.Sublist rest → sub.Nodup → sub.length = k →
      (∀ u ∈ sub ++ chosen, ∀ v ∈ sub ++ chosen, u ≠ v → pairOkQ pid a b u v = true) →
      (∀ u ∈ sub ++ chosen, ∀ v ∈ sub ++ chosen, ∀ w ∈ sub ++ chosen,
        u ≠ v → v ≠ w → u ≠ w → triOkQ pid a b u v w = true) →
      (∀ x ∈ sub, extraOk (sub.filter (· ≠ x) ++ chosen) x = true) →
      (∀ u ∈ sub, u ∉ chosen) →
      hasGoodQ pid a b extraOk k chosen rest = true := by
  induction rest with
  | nil =>
    intro k chosen sub hsub _ hlen _ _ _ _
    cases List.sublist_nil.mp hsub; cases hlen; rfl
  | cons x rest ih =>
    intro k chosen sub hsub hnd hlen hpair htri hext hdisj
    cases k with
    | zero => rfl
    | succ k =>
      simp only [hasGoodQ, Bool.or_eq_true, Bool.and_eq_true]
      cases hsub with
      | cons _ hsub' =>
        exact Or.inr (ih (k + 1) chosen sub hsub' hnd hlen hpair htri hext hdisj)
      | cons_cons _ hsub' =>
        rename_i sub'
        have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
        left
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · simp only [List.all_eq_true]
          intro u hu
          have hux : u ≠ x := fun h => hdisj x (by simp) (h ▸ hu)
          exact hpair u (by simp [hu]) x (by simp) hux
        · simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
          intro u hu v hv
          by_cases huv : u = v
          · exact Or.inl huv
          · right
            have hux : u ≠ x := fun h => hdisj x (by simp) (h ▸ hu)
            have hvx : v ≠ x := fun h => hdisj x (by simp) (h ▸ hv)
            exact htri u (by simp [hu]) v (by simp [hv]) x (by simp) huv hvx hux
        · apply extraMono chosen ((x :: sub').filter (· ≠ x) ++ chosen) x
          · intro u hu; simp [hu]
          · exact hext x (by simp)
        · apply ih k (x :: chosen) sub' hsub' hnd' (by simpa using hlen)
          · intro u hu v hv huv
            have lift : ∀ z, z ∈ sub' ++ x :: chosen → z ∈ x :: sub' ++ chosen := by
              intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
            exact hpair u (lift u hu) v (lift v hv) huv
          · intro u hu v hv w hw huv hvw huw
            have lift : ∀ z, z ∈ sub' ++ x :: chosen → z ∈ x :: sub' ++ chosen := by
              intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
            exact htri u (lift u hu) v (lift v hv) w (lift w hw) huv hvw huw
          · intro y hy
            apply extraMono (sub'.filter (· ≠ y) ++ x :: chosen) ((x :: sub').filter (· ≠ y) ++ chosen) y
            · intro z hz
              simp only [List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq] at hz ⊢
              rcases hz with ⟨hz1, hz2⟩ | rfl | hz
              · exact Or.inl ⟨Or.inr hz1, hz2⟩
              · have hzy : z ≠ y := fun h => hxnot (h ▸ hy)
                exact Or.inl ⟨Or.inl rfl, hzy⟩
              · exact Or.inr hz
            · exact hext y (by simp [hy])
          · intro u hu hm
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact hxnot hu
            · exact hdisj u (by simp [hu]) hm

private theorem finset_card_lt_of_noGoodQ {pid : Fin 8} {a b : Fin 5}
    {extraOk : List (Fin 42) → Fin 42 → Bool}
    (extraMono : ∀ c₁ c₂ x, (∀ u ∈ c₁, u ∈ c₂) → extraOk c₂ x = true → extraOk c₁ x = true)
    {k : Nat} (hcert : hasGoodQ pid a b extraOk k [] (specVerts42 pid a) = false)
    {S : Finset (Fin 42)} (hSsub : ∀ u ∈ S, u ∈ specVerts42 pid a)
    (hpair : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → pairOkQ pid a b u v = true)
    (htri : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → triOkQ pid a b u v w = true)
    (hext : ∀ x ∈ S, extraOk ((specVerts42 pid a).filter (fun u => decide (u ∈ S) && decide (u ≠ x))) x = true) :
    S.card < k := by
  classical
  by_contra hle; push Not at hle
  let flt := (specVerts42 pid a).filter fun u => decide (u ∈ S)
  have hnd : flt.Nodup := (tri_props_unpack pid a).1.filter _
  have hmem : ∀ u, u ∈ flt ↔ u ∈ S := by
    intro u; simp only [flt, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSsub u h, h⟩⟩
  have hlen : flt.length = S.card := by
    have heq : flt.toFinset = S := by ext u; simp [hmem]
    rw [← heq, List.toFinset_card_of_nodup hnd]
  let sub := flt.take k
  have hsub_all : sub.Sublist (specVerts42 pid a) := (List.take_sublist k flt).trans List.filter_sublist
  have hsub_nd : sub.Nodup := hnd.sublist (List.take_sublist k flt)
  have hsub_len : sub.length = k := by simp [sub, hlen, hle]
  have hsub_mem : ∀ u ∈ sub, u ∈ S := fun u hu => (hmem u).mp ((List.take_sublist k flt).subset hu)
  have htrue : hasGoodQ pid a b extraOk k [] (specVerts42 pid a) = true := by
    refine hasGoodQ_of_sublist pid a b extraOk extraMono (specVerts42 pid a) k [] sub
      hsub_all hsub_nd hsub_len ?_ ?_ ?_ (by simp)
    · intro u hu v hv huv; simp only [List.append_nil] at hu hv
      exact hpair u (hsub_mem u hu) v (hsub_mem v hv) huv
    · intro u hu v hv w hw huv hvw huw; simp only [List.append_nil] at hu hv hw
      exact htri u (hsub_mem u hu) v (hsub_mem v hv) w (hsub_mem w hw) huv hvw huw
    · intro x hx
      apply extraMono (sub.filter (· ≠ x) ++ []) ((specVerts42 pid a).filter (fun u => decide (u ∈ S) && decide (u ≠ x))) x
      · intro u hu
        simp only [List.append_nil, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
        exact ⟨hSsub u (hsub_mem u hu.1), hsub_mem u hu.1, hu.2⟩
      · exact hext x (hsub_mem x hx)
  rw [hcert] at htrue; exact Bool.noConfusion htrue

/-- Soundness of Stage-1 `checkDegBasic`: bounds the `colA`-degree of every vertex in a `{colA, colB}`-clique. -/
private theorem deg_basic_bound {pid : Fin 8} {a b : Fin 5} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp pid a b f colA colB) {d : Nat} (hd : 0 < d) (hchk : checkDegBasic pid a b d = true)
    {X : Finset (ZMod 546)} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) = colA ∨ f (y - x) = colB)
    {x : ZMod 546} :
    (X.filter fun y => y ≠ x ∧ f (y - x) = colA).card ≤ d := by
  classical
  have hmono := pairHyp_mono_bound P
  let Xt := X.image (· - x)
  have hXt : ∀ u ∈ Xt, ∀ v ∈ Xt, u ≠ v → f (v - u) = colA ∨ f (v - u) = colB := by
    intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := mem_image.mp hv
    simpa [sub_sub_sub_cancel_right] using hX u' hu' v' hv' (fun h => huv (by rw [h]))
  let W := Xt.filter fun u => u ≠ 0 ∧ f u = colA
  have hWcard : W.card = (X.filter fun y => y ≠ x ∧ f (y - x) = colA).card := by
    have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = colA).image (· - x) = W := by
      ext u; simp only [mem_image, mem_filter, W, Xt]
      constructor
      · rintro ⟨y, ⟨hy, hne, hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne, hf⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne, hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne, hf⟩, rfl⟩
    rw [← himg, card_translate]
  rw [← hWcard]
  have hd0 : (d == 0) = false := beq_false_of_ne (by omega)
  unfold checkDegBasic at hchk
  rw [hd0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  let setFa : Finset (ZMod 546) := ((specVerts42 pid a).map z13).toFinset
  have hR_edge : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∉ setFa ∨ v ∉ setFa) → f (v - u) = colB := by
    intro u hu v hv huv hor
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    rcases hXt u hu'.1 v hv'.1 huv with hA | hB
    · exfalso
      obtain ⟨p, q, hp, hq, hpq⟩ := P.triA u v hu'.2.1 hv'.2.1 huv hu'.2.2 hv'.2.2 hA
      have hpr := (tri_props_unpack pid a).2.2.1 p q hpq
      rcases hor with huN | hvN
      · exact huN (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hpr.2.1, hp.symm⟩))
      · exact hvN (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hpr.2.2.1, hq.symm⟩))
    · exact hB
  by_cases hFaE : (specVerts42 pid a).isEmpty = true
  · simp only [hFaE, ↓reduceIte, decide_eq_true_eq] at hchk
    have hsetE : setFa = ∅ := by
      cases hnil : specVerts42 pid a with
      | nil => simp [setFa, hnil]
      | cons _ _ => simp [hnil] at hFaE
    have hWb : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → f (v - u) = colB := fun u hu v hv huv =>
      hR_edge u hu v hv huv (Or.inl (by simp [hsetE]))
    exact (hmono.2 W hWb).trans hchk
  · simp only [hFaE, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hR0, ⟨h3d, hR1⟩⟩, ⟨_, hR2⟩⟩
    let Q := W ∩ setFa
    let R := W \ setFa
    have hQR : W.card = Q.card + R.card := by
      simpa [Q, R, inter_comm] using (card_inter_add_card_sdiff W setFa).symm
    let S : Finset (Fin 42) := univ.filter fun u => u ∈ specVerts42 pid a ∧ z13 u ∈ Q
    have hSsub : ∀ u ∈ S, u ∈ specVerts42 pid a := fun u hu => (mem_filter.mp hu).2.1
    have hScard : S.card = Q.card := by
      have himg : S.image z13 = Q := by
        ext z; simp only [mem_image, mem_filter, mem_univ, true_and, S]
        constructor
        · rintro ⟨u, ⟨_, hQ⟩, rfl⟩; exact hQ
        · intro hz
          have hzF := (mem_inter.mp hz).2
          obtain ⟨u, huV, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzF)
          exact ⟨u, ⟨huV, hz⟩, rfl⟩
      rw [← himg, card_image_of_injective _ z13_inj]
    have hS_W : ∀ u ∈ S, z13 u ∈ W := fun u hu => (mem_inter.mp (mem_filter.mp hu).2.2).1
    have hmustB : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → mustBeB pid a b u v = true → f (z13 v - z13 u) = colB := by
      intro u hu v hv huv hmb
      have huW := mem_filter.mp (hS_W u hu); have hvW := mem_filter.mp (hS_W v hv)
      simp only [mustBeB, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hmb
      rcases hmb with hntri | hfb
      · rcases hXt _ huW.1 _ hvW.1 (fun h => huv (z13_inj h)) with hA | hB
        · exfalso
          obtain ⟨p, q, hp, hq, hpq⟩ := P.triA _ _ huW.2.1 hvW.2.1 (fun h => huv (z13_inj h)) huW.2.2 hvW.2.2 hA
          rw [← z13_inj hp, ← z13_inj hq] at hpq
          rw [hpq] at hntri; exact Bool.noConfusion hntri
        · exact hB
      · rw [z13_sub]; exact (P.forced_ab _ b hfb).2.1 rfl
    have hpairS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → pairOkQ pid a b u v = true := by
      intro u hu v hv huv
      have huW := mem_filter.mp (hS_W u hu); have hvW := mem_filter.mp (hS_W v hv)
      have hedge := hXt _ huW.1 _ hvW.1 (fun h => huv (z13_inj h))
      rw [z13_sub] at hedge
      unfold pairOkQ
      by_cases hta : specTri42 pid a u v = true
      · simp only [hta, ↓reduceIte, forcedIsOther, Bool.not_eq_true']
        cases hfc : specForced pid (diff42 u v) with
        | none => rfl
        | some c =>
          by_cases hca : c = a
          · simp [hca]
          · by_cases hcb : c = b
            · simp [hcb]
            · exfalso
              have hne := (P.forced_ab _ c hfc).2.2 hca hcb
              rcases hedge with h1 | h2
              · exact hne.1 h1
              · exact hne.2 h2
      · simp only [hta, Bool.false_eq_true, ↓reduceIte]
        have hB : f (z13 (diff42 u v)) = colB := by
          rw [← z13_sub]; exact hmustB u hu v hv huv (by simp [mustBeB, hta])
        cases hfc : specForced pid (diff42 u v) with
        | none => rfl
        | some c =>
          simp only [beq_iff_eq]
          by_contra hcb
          by_cases hca : c = a
          · exact P.col_ne ((P.forced_ab _ c hfc).1 hca |>.symm.trans hB)
          · exact (P.forced_ab _ c hfc).2.2 hca hcb |>.2 hB
    have htriS : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → v ≠ w → u ≠ w → triOkQ pid a b u v w = true := by
      intro u hu v hv w hw huv hvw huw
      unfold triOkQ
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hall : mustBeB pid a b u v = true ∧ mustBeB pid a b u w = true ∧ mustBeB pid a b v w = true
      · right
        exact pairHyp_triB_fin42 P huv huw hvw (hmustB u hu v hv huv hall.1)
          (hmustB u hu w hw huw hall.2.1) (hmustB v hv w hw hvw hall.2.2)
      · left
        cases h1 : mustBeB pid a b u v <;> cases h2 : mustBeB pid a b u w <;> cases h3 : mustBeB pid a b v w <;> simp_all
    by_cases hR_eq0 : R.card = 0
    · have hlt : S.card < d + 1 :=
        finset_card_lt_of_noGoodQ (extraOk := fun _ _ => true) (fun _ _ _ _ h => h) hR0 hSsub hpairS htriS (fun _ _ => rfl)
      omega
    · by_cases hR_eq1 : R.card = 1
      · obtain ⟨r, hrR⟩ := card_eq_one.mp hR_eq1
        have hr_in : r ∈ R := hrR ▸ mem_singleton_self r
        have hrW := mem_filter.mp (mem_sdiff.mp hr_in).1
        have hrNF : r ∉ setFa := (mem_sdiff.mp hr_in).2
        by_cases hhasB : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ mustBeB pid a b u v = true
        · obtain ⟨u₀, hu₀, v₀, hv₀, huv₀, hmb₀⟩ := hhasB
          have hBuv : f (z13 v₀ - z13 u₀) = colB := hmustB u₀ hu₀ v₀ hv₀ huv₀ hmb₀
          have hur : r ≠ z13 u₀ := fun h => hrNF (h ▸ (mem_inter.mp (mem_filter.mp hu₀).2.2).2)
          have hvr : r ≠ z13 v₀ := fun h => hrNF (h ▸ (mem_inter.mp (mem_filter.mp hv₀).2.2).2)
          have hBru : f (z13 u₀ - r) = colB := hR_edge r (mem_sdiff.mp hr_in).1 (z13 u₀) (hS_W u₀ hu₀) hur (Or.inl hrNF)
          have hBrv : f (z13 v₀ - r) = colB := hR_edge r (mem_sdiff.mp hr_in).1 (z13 v₀) (hS_W v₀ hv₀) hvr (Or.inl hrNF)
          obtain ⟨d₁, d₂, hd1, hd2, hd12⟩ := P.triB (z13 u₀ - r) (z13 v₀ - r)
            (sub_ne_zero.mpr hur.symm) (sub_ne_zero.mpr hvr.symm)
            (fun h => huv₀ (z13_inj (sub_left_inj.mp h))) hBru hBrv
            (by rw [show (z13 v₀ - r) - (z13 u₀ - r) = z13 v₀ - z13 u₀ by abel]; exact hBuv)
          by_cases hFbE : (specVerts42 pid b).isEmpty = true
          · exfalso
            have := ((tri_props_unpack pid b).2.2.1 _ _ hd12).2.1
            cases hnil : specVerts42 pid b with
            | nil => simp [hnil] at this
            | cons _ _ => simp [hnil] at hFbE
          · simp only [hFbE, Bool.false_eq_true, ↓reduceIte] at hR1
            let r' : Fin 42 := diff42 d₁ u₀
            have hr_eq : r = z13 r' := by
              show r = z13 (diff42 d₁ u₀)
              rw [← z13_sub d₁ u₀, ← hd1]; abel
            have hr'0 : r'.val ≠ 0 := fun h => hrW.2.1 (hr_eq.trans ((z13_eq_zero_iff r').mpr h))
            have hr'NF : r' ∉ specVerts42 pid a := fun h => hrNF (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r', h, hr_eq.symm⟩))
            have hr'fc : (match specForced pid r' with | some c => c != a | none => false) = false := by
              cases hfc : specForced pid r' with
              | none => rfl
              | some c =>
                simp only [bne_eq_false_iff_eq]
                by_contra hca
                by_cases hcb : c = b
                · exact P.col_ne (hrW.2.2.symm.trans (hr_eq ▸ (P.forced_ab r' c hfc).2.1 hcb))
                · exact (P.forced_ab r' c hfc).2.2 hca hcb |>.1 (hr_eq ▸ hrW.2.2)
            have hR1r := List.all_eq_true.mp hR1 r' (by simp [all42])
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
              hr'0, hr'NF, false_or] at hR1r
            have hR1r' : hasGoodQ pid a b (fun chosen x => chosen.all (fun u => !(mustBeB pid a b u x) || isTri42 pid b r' u x)) d [] (specVerts42 pid a) = false := by
              rcases hR1r with hfc | hok
              · exfalso
                cases hfc0 : specForced pid r' with
                | none => rw [hfc0] at hfc; exact Bool.noConfusion hfc
                | some c =>
                  rw [hfc0] at hfc hr'fc
                  exact Bool.noConfusion (hr'fc.symm.trans hfc)
              · exact hok
            have hlt : S.card < d := by
              refine finset_card_lt_of_noGoodQ ?_ hR1r' hSsub hpairS htriS ?_
              · intro c₁ c₂ y hsub h2
                simp only [List.all_eq_true] at h2 ⊢
                exact fun u hu => h2 u (hsub u hu)
              · intro y hy
                simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                intro u hu
                have hu' := List.mem_filter.mp hu
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
                by_cases hmb : mustBeB pid a b u y = true
                · right
                  have hur' : r' ≠ u := fun h => hr'NF (h ▸ hSsub u hu'.2.1)
                  have hyr' : r' ≠ y := fun h => hr'NF (h ▸ hSsub y hy)
                  have h1 : f (z13 u - z13 r') = colB := hr_eq ▸ hR_edge r (mem_sdiff.mp hr_in).1 (z13 u) (hS_W u hu'.2.1) (fun h => hur' (z13_inj (hr_eq.symm.trans h))) (Or.inl hrNF)
                  have h2 : f (z13 y - z13 r') = colB := hr_eq ▸ hR_edge r (mem_sdiff.mp hr_in).1 (z13 y) (hS_W y hy) (fun h => hyr' (z13_inj (hr_eq.symm.trans h))) (Or.inl hrNF)
                  have h3 : f (z13 y - z13 u) = colB := hmustB u hu'.2.1 y hy hu'.2.2 hmb
                  exact pairHyp_triB_fin42 P hur' hyr' hu'.2.2 h1 h2 h3
                · left; cases h : mustBeB pid a b u y <;> simp_all
            omega
        · -- No mustBeB pair in S -> S is a specTri42 a clique -> |S| <= 2 by cert_no_tri_k3!
          have hSle2 : S.card ≤ 2 := by
            by_contra hgt
            obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h12, h13, h23⟩ :
                ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∃ u₃ ∈ S, u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
              obtain ⟨u₁, hu₁⟩ := card_pos.mp (by omega : 0 < S.card)
              obtain ⟨u₂, hu₂⟩ := card_pos.mp (by rw [card_erase_of_mem hu₁]; omega : 0 < (S.erase u₁).card)
              obtain ⟨u₃, hu₃⟩ := card_pos.mp (by
                rw [card_erase_of_mem hu₂, card_erase_of_mem hu₁]; omega : 0 < ((S.erase u₁).erase u₂).card)
              exact ⟨u₁, hu₁, u₂, (mem_erase.mp hu₂).2, u₃, (mem_erase.mp (mem_erase.mp hu₃).2).2,
                (mem_erase.mp hu₂).1.symm, (mem_erase.mp (mem_erase.mp hu₃).2).1.symm, (mem_erase.mp hu₃).1.symm⟩
            have htriE : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → specTri42 pid a p q = true := by
              intro p hp q hq hpq
              by_contra hfls
              exact hhasB ⟨p, hp, q, hq, hpq, by simp [mustBeB, hfls]⟩
            exact (tri_props_unpack pid a).2.2.2 u₁ (hSsub u₁ hu₁) u₂ (hSsub u₂ hu₂) u₃ (hSsub u₃ hu₃)
              ⟨htriE u₁ hu₁ u₂ hu₂ h12, htriE u₁ hu₁ u₃ hu₃ h13, htriE u₂ hu₂ u₃ hu₃ h23⟩
          omega
      · -- R.card >= 2
        have hRge2 : R.card ≥ 2 := by omega
        by_cases hQ0 : Q.card = 0
        · have hRb : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → f (v - u) = colB := fun u hu v hv huv =>
            hR_edge u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv (Or.inl (mem_sdiff.mp hu).2)
          have hRle3 : R.card ≤ 3 := (hmono.2 R hRb).trans (by unfold specMono; split_ifs <;> omega)
          omega
        · obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < S.card)
          have hx₀notR : z13 x₀ ∉ R := fun h => (mem_sdiff.mp h).2 (mem_inter.mp (mem_filter.mp hx₀).2.2).2
          have hInsB : ∀ u ∈ insert (z13 x₀) R, ∀ v ∈ insert (z13 x₀) R, u ≠ v → f (v - u) = colB := by
            intro u hu v hv huv
            simp only [mem_insert] at hu hv
            rcases hu with rfl | hu <;> rcases hv with rfl | hv
            · exact (huv rfl).elim
            · exact hR_edge (z13 x₀) (hS_W x₀ hx₀) v (mem_sdiff.mp hv).1 huv (Or.inr (mem_sdiff.mp hv).2)
            · exact hR_edge u (mem_sdiff.mp hu).1 (z13 x₀) (hS_W x₀ hx₀) huv (Or.inl (mem_sdiff.mp hu).2)
            · exact hR_edge u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv (Or.inl (mem_sdiff.mp hu).2)
          have hInsCard := hmono.2 (insert (z13 x₀) R) hInsB
          rw [card_insert_of_notMem hx₀notR] at hInsCard
          by_cases hFbE : (specVerts42 pid b).isEmpty = true
          · exfalso; unfold specMono at hInsCard; simp [hFbE] at hInsCard; omega
          · have hR_eq2 : R.card = 2 := by unfold specMono at hInsCard; simp [hFbE] at hInsCard; omega
            obtain ⟨r₁, r₂, hrne, hReq⟩ := card_eq_two.mp hR_eq2
            have hr1 : r₁ ∈ R := hReq ▸ by simp
            have hr2 : r₂ ∈ R := hReq ▸ by simp
            have hr1x : r₁ ≠ z13 x₀ := fun h => hx₀notR (h ▸ hr1)
            have hr2x : r₂ ≠ z13 x₀ := fun h => hx₀notR (h ▸ hr2)
            have h1x : f (r₁ - z13 x₀) = colB := hR_edge (z13 x₀) (hS_W x₀ hx₀) r₁ (mem_sdiff.mp hr1).1 hr1x.symm (Or.inr (mem_sdiff.mp hr1).2)
            have h2x : f (r₂ - z13 x₀) = colB := hR_edge (z13 x₀) (hS_W x₀ hx₀) r₂ (mem_sdiff.mp hr2).1 hr2x.symm (Or.inr (mem_sdiff.mp hr2).2)
            have h12 : f (r₂ - r₁) = colB := hR_edge r₁ (mem_sdiff.mp hr1).1 r₂ (mem_sdiff.mp hr2).1 hrne (Or.inl (mem_sdiff.mp hr1).2)
            obtain ⟨d₁, d₂, hd1, hd2, hd12⟩ := P.triB (r₁ - z13 x₀) (r₂ - z13 x₀)
              (sub_ne_zero.mpr hr1x) (sub_ne_zero.mpr hr2x) (fun h => hrne (sub_left_inj.mp h))
              h1x h2x (by rw [show (r₂ - z13 x₀) - (r₁ - z13 x₀) = r₂ - r₁ by abel]; exact h12)
            -- Order (d₁, d₂) so d₁ < d₂ (swapping r₁, r₂ if needed)
            have hord : ∃ s₁ s₂ : ZMod 546, ∃ e₁ e₂ : Fin 42,
                s₁ ∈ R ∧ s₂ ∈ R ∧ s₁ ≠ s₂ ∧ e₁ ∈ specVerts42 pid b ∧ e₂ ∈ specVerts42 pid b ∧
                e₁.val < e₂.val ∧ specTri42 pid b e₁ e₂ = true ∧
                s₁ = z13 ⟨(x₀.val + e₁.val) % 42, Nat.mod_lt _ (by decide)⟩ ∧
                s₂ = z13 ⟨(x₀.val + e₂.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
              have hp := (tri_props_unpack pid b).2.2.1 d₁ d₂ hd12
              have hne_val : d₁.val ≠ d₂.val := fun h => hp.1 (Fin.ext h)
              have hs1 : r₁ = z13 ⟨(x₀.val + d₁.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
                rw [← z13_add]; exact eq_add_of_sub_eq' hd1
              have hs2 : r₂ = z13 ⟨(x₀.val + d₂.val) % 42, Nat.mod_lt _ (by decide)⟩ := by
                rw [← z13_add]; exact eq_add_of_sub_eq' hd2
              rcases lt_or_gt_of_ne hne_val with hlt | hgt
              · exact ⟨r₁, r₂, d₁, d₂, hr1, hr2, hrne, hp.2.1, hp.2.2.1, hlt, hd12, hs1, hs2⟩
              · exact ⟨r₂, r₁, d₂, d₁, hr2, hr1, hrne.symm, hp.2.2.1, hp.2.1, hgt, hp.2.2.2.1, hs2, hs1⟩
            obtain ⟨s₁, s₂, e₁, e₂, hs1R, hs2R, hsne, he1, he2, helt, hetri, hs1eq, hs2eq⟩ := hord
            have hFbF : (specVerts42 pid b).isEmpty = false := Bool.eq_false_iff.mpr hFbE
            have hdl2 : decide (d < 2) = false := decide_eq_false (by omega)
            rw [hFbF, hdl2] at hR2
            simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hR2
            have hR2e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hR2 x₀ (hSsub x₀ hx₀)) e₁ he1) e₂ he2
            let q₁ : Fin 42 := ⟨(x₀.val + e₁.val) % 42, Nat.mod_lt _ (by decide)⟩
            let q₂ : Fin 42 := ⟨(x₀.val + e₂.val) % 42, Nat.mod_lt _ (by decide)⟩
            have hs1W := mem_filter.mp (mem_sdiff.mp hs1R).1
            have hs2W := mem_filter.mp (mem_sdiff.mp hs2R).1
            have hq1_0 : q₁.val ≠ 0 := fun h => hs1W.2.1 (hs1eq.trans ((z13_eq_zero_iff q₁).mpr h))
            have hq2_0 : q₂.val ≠ 0 := fun h => hs2W.2.1 (hs2eq.trans ((z13_eq_zero_iff q₂).mpr h))
            have hqne : q₁ ≠ q₂ := fun h => hsne (hs1eq.trans ((congrArg z13 h).trans hs2eq.symm))
            have hq1NF : q₁ ∉ specVerts42 pid a := fun h => (mem_sdiff.mp hs1R).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q₁, h, hs1eq.symm⟩))
            have hq2NF : q₂ ∉ specVerts42 pid a := fun h => (mem_sdiff.mp hs2R).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q₂, h, hs2eq.symm⟩))
            have hqfc : ∀ (q : Fin 42) (s : ZMod 546), s = z13 q → f s = colA →
                (match specForced pid q with | some c => c != a | none => false) = false := by
              intro q s hseq hfs
              cases hfc : specForced pid q with
              | none => rfl
              | some c =>
                simp only [bne_eq_false_iff_eq]; by_contra hca
                by_cases hcb : c = b
                · exact P.col_ne (hfs.symm.trans (hseq ▸ (P.forced_ab q c hfc).2.1 hcb))
                · exact (P.forced_ab q c hfc).2.2 hca hcb |>.1 (hseq ▸ hfs)
            have hq1fc := hqfc q₁ s₁ hs1eq hs1W.2.2
            have hq2fc := hqfc q₂ s₂ hs2eq hs2W.2.2
            have hcond : (decide (e₁.val < e₂.val) && specTri42 pid b e₁ e₂) = true := by simp [helt, hetri]
            change (!(decide (e₁.val < e₂.val) && specTri42 pid b e₁ e₂) ||
              (q₁.val == 0 || q₂.val == 0 || q₁ == q₂ ||
               decide (q₁ ∈ specVerts42 pid a) || decide (q₂ ∈ specVerts42 pid a) ||
               (match specForced pid q₁ with | some c => c != a | none => false) ||
               (match specForced pid q₂ with | some c => c != a | none => false) ||
               !(hasGoodQ pid a b (fun chosen x =>
                 isTri42 pid b x q₁ q₂ &&
                 chosen.all (fun u => !(mustBeB pid a b u x) || (isTri42 pid b q₁ u x && isTri42 pid b q₂ u x)))
                 (d - 1) [] (specVerts42 pid a)))) = true at hR2e
            simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
              hcond, hq1_0, hq2_0, hqne, hq1NF, hq2NF, false_or] at hR2e
            have hR2e' : hasGoodQ pid a b (fun chosen x =>
                isTri42 pid b x q₁ q₂ &&
                chosen.all (fun u => !(mustBeB pid a b u x) || (isTri42 pid b q₁ u x && isTri42 pid b q₂ u x)))
                (d - 1) [] (specVerts42 pid a) = false := by
              rcases hR2e with hfls | (hfc1 | hfc2) | hok
              · exact Bool.noConfusion hfls
              · exfalso
                cases h1 : specForced pid q₁ with
                | none => rw [h1] at hfc1; exact Bool.noConfusion hfc1
                | some c => rw [h1] at hfc1 hq1fc; exact Bool.noConfusion (hq1fc.symm.trans hfc1)
              · exfalso
                cases h2 : specForced pid q₂ with
                | none => rw [h2] at hfc2; exact Bool.noConfusion hfc2
                | some c => rw [h2] at hfc2 hq2fc; exact Bool.noConfusion (hq2fc.symm.trans hfc2)
              · exact hok
            have hlt : S.card < d - 1 := by
              refine finset_card_lt_of_noGoodQ ?_ hR2e' hSsub hpairS htriS ?_
              · intro c₁ c₂ y hsub h2
                simp only [Bool.and_eq_true, List.all_eq_true] at h2 ⊢
                exact ⟨h2.1, fun u hu => h2.2 u (hsub u hu)⟩
              · intro y hy
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                have hyq1 : y ≠ q₁ := fun h => hq1NF (h ▸ hSsub y hy)
                have hyq2 : y ≠ q₂ := fun h => hq2NF (h ▸ hSsub y hy)
                have hy1 : f (z13 q₁ - z13 y) = colB := hs1eq ▸ hR_edge (z13 y) (hS_W y hy) s₁ (mem_sdiff.mp hs1R).1 (fun h => hyq1 (z13_inj (h.trans hs1eq))) (Or.inr (mem_sdiff.mp hs1R).2)
                have hy2 : f (z13 q₂ - z13 y) = colB := hs2eq ▸ hR_edge (z13 y) (hS_W y hy) s₂ (mem_sdiff.mp hs2R).1 (fun h => hyq2 (z13_inj (h.trans hs2eq))) (Or.inr (mem_sdiff.mp hs2R).2)
                have h12q : f (z13 q₂ - z13 q₁) = colB := hs1eq ▸ hs2eq ▸ hR_edge s₁ (mem_sdiff.mp hs1R).1 s₂ (mem_sdiff.mp hs2R).1 hsne (Or.inl (mem_sdiff.mp hs1R).2)
                refine ⟨pairHyp_triB_fin42 P hyq1 hyq2 hqne hy1 hy2 h12q, ?_⟩
                intro u hu
                have hu' := List.mem_filter.mp hu
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
                by_cases hmb : mustBeB pid a b u y = true
                · right
                  have huq1 : q₁ ≠ u := fun h => hq1NF (h ▸ hSsub u hu'.2.1)
                  have huq2 : q₂ ≠ u := fun h => hq2NF (h ▸ hSsub u hu'.2.1)
                  have h3 : f (z13 y - z13 u) = colB := hmustB u hu'.2.1 y hy hu'.2.2 hmb
                  have h1u : f (z13 u - z13 q₁) = colB := hs1eq ▸ hR_edge s₁ (mem_sdiff.mp hs1R).1 (z13 u) (hS_W u hu'.2.1) (fun h => huq1 (z13_inj (hs1eq.symm.trans h))) (Or.inl (mem_sdiff.mp hs1R).2)
                  have h1y : f (z13 y - z13 q₁) = colB := hs1eq ▸ hR_edge s₁ (mem_sdiff.mp hs1R).1 (z13 y) (hS_W y hy) (fun h => hyq1.symm (z13_inj (hs1eq.symm.trans h))) (Or.inl (mem_sdiff.mp hs1R).2)
                  have h2u : f (z13 u - z13 q₂) = colB := hs2eq ▸ hR_edge s₂ (mem_sdiff.mp hs2R).1 (z13 u) (hS_W u hu'.2.1) (fun h => huq2 (z13_inj (hs2eq.symm.trans h))) (Or.inl (mem_sdiff.mp hs2R).2)
                  have h2y : f (z13 y - z13 q₂) = colB := hs2eq ▸ hR_edge s₂ (mem_sdiff.mp hs2R).1 (z13 y) (hS_W y hy) (fun h => hyq2.symm (z13_inj (hs2eq.symm.trans h))) (Or.inl (mem_sdiff.mp hs2R).2)
                  exact ⟨pairHyp_triB_fin42 P huq1 hyq1.symm hu'.2.2 h1u h1y h3,
                         pairHyp_triB_fin42 P huq2 hyq2.symm hu'.2.2 h2u h2y h3⟩
                · left; exact Bool.eq_false_iff.mpr hmb
            omega

-- Stage-2 LocalTau soundness helpers
private theorem hasIndep_of_sublist (pid : Fin 8) (i : Fin 5) (rest : List (Fin 42)) :
    ∀ (k : Nat) (chosen sub : List (Fin 42)),
      sub.Sublist rest → sub.Nodup → sub.length = k →
      (∀ u ∈ sub ++ chosen, ∀ v ∈ sub ++ chosen, u ≠ v → specTri42 pid i u v = false) →
      (∀ u ∈ sub, u ∉ chosen) →
      hasIndep pid i k chosen rest = true := by
  induction rest with
  | nil => intro k chosen sub hs _ hl _ _; cases List.sublist_nil.mp hs; cases hl; rfl
  | cons x rest ih =>
    intro k chosen sub hsub hnd hlen hind hdisj
    cases k with
    | zero => rfl
    | succ k =>
      simp only [hasIndep, Bool.or_eq_true, Bool.and_eq_true]
      cases hsub with
      | cons _ hsub' => exact Or.inr (ih (k + 1) chosen sub hsub' hnd hlen hind hdisj)
      | cons_cons _ hsub' =>
        rename_i sub'
        have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
        left
        refine ⟨?_, ?_⟩
        · simp only [List.all_eq_true, Bool.not_eq_true']
          intro u hu
          have hux : u ≠ x := fun h => hdisj x (by simp) (h ▸ hu)
          exact hind u (by simp [hu]) x (by simp) hux
        · apply ih k (x :: chosen) sub' hsub' hnd' (by simpa using hlen)
          · intro u hu v hv huv
            have lift : ∀ z, z ∈ sub' ++ x :: chosen → z ∈ x :: sub' ++ chosen := by
              intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
            exact hind u (lift u hu) v (lift v hv) huv
          · intro u hu hm; simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact hxnot hu
            · exact hdisj u (by simp [hu]) hm

private theorem can2ColNTri_of_truth (tris : List NTri) (truth : Nat → Bool)
    (htruth : ∀ t ∈ tris,
      (truth t.d1 = true → truth t.d2 = true → truth t.d3 = true → t.okA = true) ∧
      (truth t.d1 = false → truth t.d2 = false → truth t.d3 = false → t.okB = true)) :
    ∀ (unk : List Nat) (asg : List (Nat × Bool)),
      (∀ p ∈ asg, p.2 = truth p.1) →
      can2ColNTri tris unk asg = true := by
  have hpart : ∀ asg : List (Nat × Bool), (∀ p ∈ asg, p.2 = truth p.1) → trisPartialOk tris asg = true := by
    intro asg hasg
    simp only [trisPartialOk, List.all_eq_true]
    intro t ht
    have hlu : ∀ d v, lookupBool asg d = some v → v = truth d := by
      intro d v h
      unfold lookupBool at h
      cases hf : asg.find? (fun p => p.1 == d) with
      | none => rw [hf] at h; dsimp only at h; cases h
      | some p =>
        rw [hf] at h; dsimp only at h; simp only [Option.some.injEq] at h
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf; simp only [beq_iff_eq] at hpred
        rw [← h, ← hpred]; exact hasg p hmem
    rcases h1 : lookupBool asg t.d1 with _ | (_ | _) <;>
      rcases h2 : lookupBool asg t.d2 with _ | (_ | _) <;>
      rcases h3 : lookupBool asg t.d3 with _ | (_ | _)
    all_goals try rfl
    · exact (htruth t ht).2 (hlu _ _ h1).symm (hlu _ _ h2).symm (hlu _ _ h3).symm
    · exact (htruth t ht).1 (hlu _ _ h1).symm (hlu _ _ h2).symm (hlu _ _ h3).symm
  intro unk
  induction unk with
  | nil => intro asg hasg; exact hpart asg hasg
  | cons d ds ih =>
    intro asg hasg
    simp only [can2ColNTri, Bool.or_eq_true, Bool.and_eq_true]
    cases hd : truth d
    · right
      have hasg' : ∀ p ∈ (d, false) :: asg, p.2 = truth p.1 := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hd.symm
        · exact hasg p hp
      exact ⟨hpart _ hasg', ih _ hasg'⟩
    · left
      have hasg' : ∀ p ∈ (d, true) :: asg, p.2 = truth p.1 := by
        intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hd.symm
        · exact hasg p hp
      exact ⟨hpart _ hasg', ih _ hasg'⟩

private theorem checkLocalTauDFS_mem (pid : Fin 8) (i a b : Fin 5) (k : Nat) (rest : List (Fin 42)) :
    ∀ (chosen sub : List (Fin 42)),
      checkLocalTauDFS pid i a b k chosen rest = true →
      sub.Sublist rest →
      (∀ u ∈ sub ++ chosen, ∀ v ∈ sub ++ chosen, u ≠ v → tauPairOk3 pid i a b u v = true) →
      (∀ u ∈ sub, u ∉ chosen) →
      sub.Nodup →
      ∃ L : List (Fin 42), L.Perm (sub ++ chosen) ∧
        (L.length ≤ k + 1 ∨
         hasIndep pid i (L.length - k) [] L = true ∨
         qRealizable3 pid i a b L = false) := by
  induction rest with
  | nil =>
    intro chosen sub hchk hsub _ _ _
    cases List.sublist_nil.mp hsub
    refine ⟨chosen, by simp, ?_⟩
    unfold checkLocalTauDFS at hchk
    by_cases hle : chosen.length ≤ k + 1
    · exact Or.inl hle
    · simp only [hle, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] at hchk
      exact Or.inr hchk
  | cons x rest ih =>
    intro chosen sub hchk hsub hpair hdisj hnd
    simp only [checkLocalTauDFS, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    cases hsub with
    | cons _ hsub' => exact ih chosen sub hchk.2 hsub' hpair hdisj hnd
    | cons_cons _ hsub' =>
      rename_i sub'
      have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
      have hall_ok : chosen.all (fun u => tauPairOk3 pid i a b u x) = true := by
        simp only [List.all_eq_true]
        intro u hu
        have hux : u ≠ x := fun h => hdisj x (by simp) (h ▸ hu)
        exact hpair u (by simp [hu]) x (by simp) hux
      have htake : checkLocalTauDFS pid i a b k (x :: chosen) rest = true := by
        rcases hchk.1 with hfls | ht
        · rw [hall_ok] at hfls; exact Bool.noConfusion hfls
        · exact ht
      obtain ⟨L, hperm, hres⟩ := ih (x :: chosen) sub' htake hsub'
        (fun u hu v hv huv => by
          have lift : ∀ z, z ∈ sub' ++ x :: chosen → z ∈ x :: sub' ++ chosen := by
            intro z hz; simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
          exact hpair u (lift u hu) v (lift v hv) huv)
        (fun u hu hm => by
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact hxnot hu
          · exact hdisj u (by simp [hu]) hm)
        hnd'
      exact ⟨L, hperm.trans List.perm_middle, hres⟩

private theorem exists_indep_of_hasIndep (pid : Fin 8) (i : Fin 5) (rest : List (Fin 42)) :
    ∀ (k : Nat) (chosen : List (Fin 42)),
      chosen.Nodup → (∀ u ∈ chosen, ∀ v ∈ chosen, u ≠ v → specTri42 pid i u v = false) →
      (∀ u ∈ rest, u ∉ chosen) → rest.Nodup →
      hasIndep pid i k chosen rest = true →
      ∃ I : List (Fin 42), I.Nodup ∧ I.length = k + chosen.length ∧
        (∀ u ∈ I, u ∈ rest ∨ u ∈ chosen) ∧
        (∀ u ∈ I, ∀ v ∈ I, u ≠ v → specTri42 pid i u v = false) := by
  induction rest with
  | nil =>
    intro k chosen hnd hind _ _ h
    cases k with
    | zero => exact ⟨chosen, hnd, by simp, fun u hu => Or.inr hu, hind⟩
    | succ _ => simp [hasIndep] at h
  | cons x rest ih =>
    intro k chosen hnd hind hdisj hndR h
    have ⟨hxR, hndR'⟩ := List.nodup_cons.mp hndR
    cases k with
    | zero => exact ⟨chosen, hnd, by simp, fun u hu => Or.inr hu, hind⟩
    | succ k =>
      simp only [hasIndep, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ⟨hch, hrec⟩ | hskip
      · have hch' : ∀ u ∈ chosen, specTri42 pid i u x = false := by
          intro u hu; have := List.all_eq_true.mp hch u hu; simpa using this
        have hxNotC : x ∉ chosen := hdisj x (by simp)
        have hind' : ∀ u ∈ x :: chosen, ∀ v ∈ x :: chosen, u ≠ v → specTri42 pid i u v = false := by
          intro u hu v hv huv
          simp only [List.mem_cons] at hu hv
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · exact (huv (hu.trans hv.symm)).elim
          · rw [hu]; by_contra hne
            have ht : specTri42 pid i x v = true := by cases h1 : specTri42 pid i x v <;> simp_all
            have hsym := ((tri_props_unpack pid i).2.2.1 x v ht).2.2.2.1
            rw [hch' v hv] at hsym; exact Bool.noConfusion hsym
          · rw [hv]; exact hch' u hu
          · exact hind u hu v hv huv
        obtain ⟨I, hInd, hIlen, hImem, hIind⟩ := ih k (x :: chosen)
          (List.nodup_cons.mpr ⟨hxNotC, hnd⟩) hind'
          (fun u hu hm => by
            simp only [List.mem_cons] at hm
            rcases hm with hm | hm
            · exact hxR (hm ▸ hu)
            · exact hdisj u (by simp [hu]) hm)
          hndR' hrec
        refine ⟨I, hInd, by simp only [List.length_cons] at hIlen; omega, ?_, hIind⟩
        intro u hu
        rcases hImem u hu with huR | huC
        · exact Or.inl (by simp [huR])
        · simp only [List.mem_cons] at huC
          rcases huC with rfl | huC
          · exact Or.inl (by simp)
          · exact Or.inr huC
      · obtain ⟨I, hInd, hIlen, hImem, hIind⟩ := ih (k + 1) chosen hnd hind
          (fun u hu => hdisj u (by simp [hu])) hndR' hskip
        exact ⟨I, hInd, hIlen, fun u hu => (hImem u hu).imp (fun h => by simp [h]) id, hIind⟩

/-- Soundness of Stage-2 `checkLocalTau`: in an `{i, a, b}`-clique, `deg_i(x) ≤ cap_ab + k`. -/
private theorem local_tau_bound {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {i a b a' b' : Fin 5} (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b)
    (hia' : i ≠ a') (hib' : i ≠ b') (hab' : a' ≠ b')
    (hsame : sameTripleProblem pid i a b a' b' = true)
    {k cap_ab : Nat} (hchk : checkLocalTau pid i a' b' k = true)
    (hB2 : ∀ Y : Finset (ZMod 546), IsClique5 f col {a, b} Y → Y.card ≤ cap_ab)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col {i, a, b} X) {x : ZMod 546} :
    (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ cap_ab + k := by
  classical
  simp only [sameTripleProblem, Bool.and_eq_true] at hsame
  rcases hsame with ⟨htri_same, hfc_same⟩
  have htri_eq : ∀ u v : Fin 42, specTri42 pid a u v = specTri42 pid a' u v ∧
      specTri42 pid b u v = specTri42 pid b' u v := by
    intro u v
    have h := List.all_eq_true.mp (List.all_eq_true.mp htri_same u (by simp [all42])) v (by simp [all42])
    simp only [Bool.and_eq_true, beq_iff_eq] at h; exact h
  have hfc_map : ∀ (d : Fin 42) (c' : Fin 5), specForced pid d = some c' →
      (c' = i → f (z13 d) = col i) ∧
      (c' = a' → f (z13 d) = col a) ∧
      (c' = b' → f (z13 d) = col b) ∧
      (c' ≠ i → c' ≠ a' → c' ≠ b' → f (z13 d) ≠ col i ∧ f (z13 d) ≠ col a ∧ f (z13 d) ≠ col b) := by
    intro d c' hc'
    have hfd := List.all_eq_true.mp hfc_same d (by simp [all42])
    simp only [beq_iff_eq] at hfd
    rw [hc'] at hfd
    dsimp only at hfd
    have hf := H.forced_ok d c' hc'
    refine ⟨fun h => h ▸ hf, ?_, ?_, ?_⟩
    · intro h; rw [h] at hfd
      split_ifs at hfd <;> simp_all [hia.symm, hib.symm, hab.symm, hia'.symm]
    · intro h; rw [h] at hfd
      split_ifs at hfd <;> simp_all [hia.symm, hib.symm, hab.symm, hib'.symm, hab'.symm]
    · intro hci' hca' hcb'
      split_ifs at hfd
      all_goals try omega
      exact ⟨fun h => hci' (H.col_inj (hf.symm.trans h)),
             fun h => by rename_i _ hca _; exact hca (H.col_inj (hf.symm.trans h)),
             fun h => by rename_i _ _ hcb; exact hcb (H.col_inj (hf.symm.trans h))⟩
  let Xt := X.image (· - x)
  have hXt : IsClique5 f col {i, a, b} Xt := isClique5_translate hX x
  let W := Xt.filter fun u => u ≠ 0 ∧ f u = col i
  have hWcard : W.card = (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card := by
    have himg : (X.filter fun y => y ≠ x ∧ f (y - x) = col i).image (· - x) = W := by
      ext u; simp only [mem_image, mem_filter, W, Xt]
      constructor
      · rintro ⟨y, ⟨hy, hne, hf⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, sub_ne_zero.mpr hne, hf⟩
      · rintro ⟨⟨y, hy, rfl⟩, hne, hf⟩; exact ⟨y, ⟨hy, sub_ne_zero.mp hne, hf⟩, rfl⟩
    rw [← himg, card_translate]
  rw [← hWcard]
  let setFi : Finset (ZMod 546) := ((specVerts42 pid i).map z13).toFinset
  let Q := W ∩ setFi
  let R := W \ setFi
  have hQR : W.card = Q.card + R.card := by
    simpa [Q, R, inter_comm] using (card_inter_add_card_sdiff W setFi).symm
  let S : Finset (Fin 42) := univ.filter fun u => u ∈ specVerts42 pid i ∧ z13 u ∈ Q
  have hSsub : ∀ u ∈ S, u ∈ specVerts42 pid i := fun u hu => (mem_filter.mp hu).2.1
  have hScard : S.card = Q.card := by
    have himg : S.image z13 = Q := by
      ext z; simp only [mem_image, mem_filter, mem_univ, true_and, S]
      constructor
      · rintro ⟨u, ⟨_, hQ⟩, rfl⟩; exact hQ
      · intro hz
        obtain ⟨u, huV, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_inter.mp hz).2)
        exact ⟨u, ⟨huV, hz⟩, rfl⟩
    rw [← himg, card_image_of_injective _ z13_inj]
  have hS_W : ∀ u ∈ S, z13 u ∈ W := fun u hu => (mem_inter.mp (mem_filter.mp hu).2.2).1
  have hnonTri_ab : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → specTri42 pid i u v = false →
      f (z13 v - z13 u) = col a ∨ f (z13 v - z13 u) = col b := by
    intro u hu v hv huv hnt
    have huW := mem_filter.mp (hS_W u hu); have hvW := mem_filter.mp (hS_W v hv)
    obtain ⟨j, hj, hfj⟩ := hXt _ huW.1 _ hvW.1 (fun h => huv (z13_inj h))
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with hj | hj | hj
    · rw [hj] at hfj; exfalso
      obtain ⟨p, q, hp, hq, hpq⟩ := H.tri_ok i _ _ huW.2.1 hvW.2.1 (fun h => huv (z13_inj h)) huW.2.2 hvW.2.2 hfj
      rw [← z13_inj hp, ← z13_inj hq] at hpq; rw [hpq] at hnt; exact Bool.noConfusion hnt
    · rw [hj] at hfj; exact Or.inl hfj
    · rw [hj] at hfj; exact Or.inr hfj
  have hR_ab : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∈ R ∨ v ∈ R) → f (v - u) = col a ∨ f (v - u) = col b := by
    intro u hu v hv huv hor
    have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
    obtain ⟨j, hj, hfj⟩ := hXt u hu'.1 v hv'.1 huv
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with hj | hj | hj
    · rw [hj] at hfj; exfalso
      obtain ⟨p, q, hp, hq, hpq⟩ := H.tri_ok i u v hu'.2.1 hv'.2.1 huv hu'.2.2 hv'.2.2 hfj
      have hpr := (tri_props_unpack pid i).2.2.1 p q hpq
      rcases hor with huR | hvR
      · exact (mem_sdiff.mp huR).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hpr.2.1, hp.symm⟩))
      · exact (mem_sdiff.mp hvR).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, hpr.2.2.1, hq.symm⟩))
    · rw [hj] at hfj; exact Or.inl hfj
    · rw [hj] at hfj; exact Or.inr hfj
  -- Helper: any specTri42-independent subset I of S satisfies |I| + |R| ≤ cap_ab!
  have hindep_bound : ∀ I : List (Fin 42), I.Nodup → (∀ u ∈ I, u ∈ S) →
      (∀ u ∈ I, ∀ v ∈ I, u ≠ v → specTri42 pid i u v = false) → I.length + R.card ≤ cap_ab := by
    intro I hInd hIsub hIind
    let Iz : Finset (ZMod 546) := (I.map z13).toFinset
    have hIz_card : Iz.card = I.length := by
      rw [List.toFinset_card_of_nodup (hInd.map z13_inj), List.length_map]
    have hdisj : Disjoint Iz R := by
      rw [disjoint_left]; intro z hzIz hzR
      obtain ⟨u, huI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzIz)
      exact (mem_sdiff.mp hzR).2 (mem_inter.mp (mem_filter.mp (hIsub u huI)).2.2).2
    have hcl : IsClique5 f col {a, b} (Iz ∪ R) := by
      intro u hu v hv huv
      simp only [mem_union] at hu hv
      have toAB : f (v - u) = col a ∨ f (v - u) = col b → ∃ j ∈ ({a, b} : Finset (Fin 5)), f (v - u) = col j := by
        rintro (h | h)
        · exact ⟨a, by simp, h⟩
        · exact ⟨b, by simp, h⟩
      rcases hu with huI | huR <;> rcases hv with hvI | hvR
      · obtain ⟨p, hpI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp huI)
        obtain ⟨q, hqI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvI)
        have hpq : p ≠ q := fun h => huv (congrArg z13 h)
        exact toAB (hnonTri_ab p (hIsub p hpI) q (hIsub q hqI) hpq (hIind p hpI q hqI hpq))
      · obtain ⟨p, hpI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp huI)
        exact toAB (hR_ab (z13 p) (hS_W p (hIsub p hpI)) v (mem_sdiff.mp hvR).1 huv (Or.inr hvR))
      · obtain ⟨q, hqI, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hvI)
        exact toAB (hR_ab u (mem_sdiff.mp huR).1 (z13 q) (hS_W q (hIsub q hqI)) huv (Or.inl huR))
      · exact toAB (hR_ab u (mem_sdiff.mp huR).1 v (mem_sdiff.mp hvR).1 huv (Or.inl huR))
    have hb := hB2 (Iz ∪ R) hcl
    rw [card_union_of_disjoint hdisj, hIz_card] at hb
    exact hb
  -- Apply checkLocalTauDFS_mem to the filtered sublist of specVerts42 pid i!
  let sub := (specVerts42 pid i).filter fun u => decide (u ∈ S)
  have hsub_sub : sub.Sublist (specVerts42 pid i) := List.filter_sublist
  have hsub_nd : sub.Nodup := (tri_props_unpack pid i).1.filter _
  have hsub_mem : ∀ u, u ∈ sub ↔ u ∈ S := by
    intro u; simp only [sub, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSsub u h, h⟩⟩
  have hsub_len : sub.length = S.card := by
    have heq : sub.toFinset = S := by ext u; simp [hsub_mem]
    rw [← heq, List.toFinset_card_of_nodup hsub_nd]
  have htauPair : ∀ u ∈ sub ++ [], ∀ v ∈ sub ++ [], u ≠ v → tauPairOk3 pid i a' b' u v = true := by
    intro u hu v hv huv
    simp only [List.append_nil] at hu hv
    have huS := (hsub_mem u).mp hu; have hvS := (hsub_mem v).mp hv
    have huW := mem_filter.mp (hS_W u huS); have hvW := mem_filter.mp (hS_W v hvS)
    unfold tauPairOk3; dsimp only
    cases hfc : specForced pid (diff42 u v) with
    | none => rfl
    | some c' =>
      have hm := hfc_map (diff42 u v) c' hfc
      by_cases hti : specTri42 pid i u v = true
      · simp only [hti, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
        by_contra hnot
        push Not at hnot
        have hne := hm.2.2.2 hnot.1.1 hnot.1.2 hnot.2
        obtain ⟨j, hj, hfj⟩ := hXt _ huW.1 _ hvW.1 (fun h => huv (z13_inj h))
        rw [z13_sub] at hfj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with hj | hj | hj
        · rw [hj] at hfj; exact hne.1 hfj
        · rw [hj] at hfj; exact hne.2.1 hfj
        · rw [hj] at hfj; exact hne.2.2 hfj
      · simp only [hti, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
        have habE := hnonTri_ab u huS v hvS huv (by cases h : specTri42 pid i u v <;> simp_all)
        rw [z13_sub] at habE
        by_contra hnot; push Not at hnot
        by_cases hci' : c' = i
        · have hfi := hm.1 hci'
          rcases habE with h1 | h2
          · exact hia (H.col_inj (hfi.symm.trans h1))
          · exact hib (H.col_inj (hfi.symm.trans h2))
        · have hne := hm.2.2.2 hci' hnot.1 hnot.2
          rcases habE with h1 | h2
          · exact hne.2.1 h1
          · exact hne.2.2 h2
  obtain ⟨L, hperm, hres⟩ := checkLocalTauDFS_mem pid i a' b' k (specVerts42 pid i) [] sub
    hchk hsub_sub htauPair (by simp) hsub_nd
  have hLlen : L.length = S.card := by simpa [hsub_len] using hperm.length_eq
  have hLnd : L.Nodup := (hperm.nodup_iff).mpr (by simpa using hsub_nd)
  have hLmem : ∀ u ∈ L, u ∈ S := fun u hu => (hsub_mem u).mp (by simpa using hperm.subset hu)
  rcases hres with hle | hind | hnotReal
  · -- L.length ≤ k + 1
    by_cases hS0 : S.card = 0
    · have hRle := hindep_bound [] (by simp) (by simp) (by simp)
      simp at hRle; omega
    · obtain ⟨u₀, hu₀⟩ := card_pos.mp (by omega : 0 < S.card)
      have h1 := hindep_bound [u₀] (by simp) (by simpa using hu₀) (by intro u hu v hv huv; simp at hu hv; omega)
      simp at h1; omega
  · obtain ⟨I, hInd, hIlen, hImem, hIind⟩ := exists_indep_of_hasIndep pid i L (L.length - k) []
      (by simp) (by simp) (by simp) hLnd hind
    have hIb := hindep_bound I hInd (fun u hu => hLmem u (by rcases hImem u hu with h | h <;> simp_all)) hIind
    simp at hIlen
    omega
  · -- Contradict qRealizable3 pid i a' b' L = false using the actual colouring f!
    exfalso
    let truth (d : Nat) : Bool := decide (f (z13Nat d) = col a)
    have htruth_eq : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → specTri42 pid i u v = false →
        f (z13 v - z13 u) = if truth (rep42 (v.val + 42 - u.val)) then col a else col b := by
      intro u hu v hv huv hnt
      have h1 := hnonTri_ab u (hLmem u hu) v (hLmem v hv) huv hnt
      have hsub_eq : z13 v - z13 u = z13Nat (v.val + 42 - u.val) := by
        rw [z13_sub]; unfold diff42 z13 z13Nat; rfl
      have hrep : f (z13Nat (rep42 (v.val + 42 - u.val))) = f (z13 v - z13 u) := by
        rw [hsub_eq]
        rcases z13Nat_rep42_eq_or_neg (v.val + 42 - u.val) with he | hn
        · rw [he]
        · rw [hn, H.symm _ (by rw [← hsub_eq]; exact sub_ne_zero.mpr (fun h => huv (z13_inj h).symm))]
      simp only [truth, hrep]
      rcases h1 with hA | hB
      · simp [hA]
      · have hne : f (z13 v - z13 u) ≠ col a := fun h => hab (H.col_inj (h.symm.trans hB))
        simp [hB]
    have hreal : qRealizable3 pid i a' b' L = true := by
      unfold qRealizable3
      set forcedDiffs := L.flatMap fun u => L.filterMap fun v =>
        if u.val < v.val && !(specTri42 pid i u v) then
          let d := diff42 u v
          match specForced pid d with
          | some c => some (rep42 d.val, c == a')
          | none => none
        else none
      set allDiffs := (L.flatMap fun u => L.filterMap fun v =>
        if u.val < v.val && !(specTri42 pid i u v) then some (rep42 (v.val + 42 - u.val)) else none).eraseDups
      set unk := allDiffs.filter fun d => !(forcedDiffs.any (fun p => p.1 == d))
      set tris : List NTri := L.flatMap fun u => L.flatMap fun v =>
        if u.val < v.val && !(specTri42 pid i u v) then
          L.filterMap fun w =>
            if v.val < w.val && !(specTri42 pid i u w) && !(specTri42 pid i v w) then
              let okA := isTri42 pid a' u v w
              let okB := isTri42 pid b' u v w
              if okA && okB then none
              else some ⟨rep42 (v.val + 42 - u.val), rep42 (w.val + 42 - u.val), rep42 (w.val + 42 - v.val), okA, okB⟩
            else none
        else []
      have hfd_ok : ∀ p ∈ forcedDiffs, p.2 = truth p.1 := by
        intro p hp
        simp only [forcedDiffs, List.mem_flatMap, List.mem_filterMap] at hp
        obtain ⟨u, huL, v, hvL, hite⟩ := hp
        split_ifs at hite with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
        cases hfc : specForced pid (diff42 u v) with
        | none => simp [hfc] at hite
        | some c' =>
          simp only [hfc, Option.some.injEq] at hite
          subst hite
          have huv : u ≠ v := fun h => by rw [h] at hcond; omega
          have hm := hfc_map (diff42 u v) c' hfc
          have hpair := htauPair u (hperm.subset huL) v (hperm.subset hvL) huv
          simp only [tauPairOk3, hfc, hcond.2, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hpair
          have hrep : f (z13Nat (rep42 (diff42 u v).val)) = f (z13 (diff42 u v)) := by
            rw [z13_eq_z13Nat]
            rcases z13Nat_rep42_eq_or_neg (diff42 u v).val with he | hn
            · rw [he]
            · rw [hn, H.symm _ (by rw [← z13_eq_z13Nat, ← z13_sub]; exact sub_ne_zero.mpr (fun h => huv (z13_inj h).symm))]
          simp only [truth, hrep]
          rcases hpair with rfl | rfl
          · simp [hm.2.1 rfl]
          · have hfb := hm.2.2.1 rfl
            have hne : f (z13 (diff42 u v)) ≠ col a := fun h => hab (H.col_inj (h.symm.trans hfb))
            simp [hab'.symm, hne]
      have htris_ok : ∀ t ∈ tris,
          (truth t.d1 = true → truth t.d2 = true → truth t.d3 = true → t.okA = true) ∧
          (truth t.d1 = false → truth t.d2 = false → truth t.d3 = false → t.okB = true) := by
        intro t ht
        simp only [tris, List.mem_flatMap] at ht
        obtain ⟨u, huL, v, hvL, h1⟩ := ht
        split_ifs at h1 with hc1
        · simp only [List.mem_filterMap] at h1
          obtain ⟨w, hwL, h2⟩ := h1
          split_ifs at h2 with hc2 hc3
          simp only [Option.some.injEq] at h2
          subst h2
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc1 hc2
          have huv : u ≠ v := fun h => by rw [h] at hc1; omega
          have hvw : v ≠ w := fun h => by rw [h] at hc2; omega
          have huw : u ≠ w := fun h => by rw [h] at hc1 hc2; omega
          have e1 := htruth_eq u huL v hvL huv hc1.2
          have e2 := htruth_eq u huL w hwL huw hc2.1.2
          have e3 := htruth_eq v hvL w hwL hvw hc2.2
          constructor
          · intro t1 t2 t3
            rw [t1] at e1; rw [t2] at e2; rw [t3] at e3; simp at e1 e2 e3
            have htriA := pairHyp_triA_fin42 (pairHyp_of_graphHyp5 H hab) huv huw hvw e1 e2 e3
            unfold isTri42 at htriA ⊢; rw [← (htri_eq _ _).1]; exact htriA
          · intro t1 t2 t3
            rw [t1] at e1; rw [t2] at e2; rw [t3] at e3; simp at e1 e2 e3
            have htriB := pairHyp_triB_fin42 (pairHyp_of_graphHyp5 H hab) huv huw hvw e1 e2 e3
            unfold isTri42 at htriB ⊢; rw [← (htri_eq _ _).2]; exact htriB
        · simp at h1
      have h1 := can2ColNTri_of_truth tris truth htris_ok [] forcedDiffs hfd_ok
      have h2 := can2ColNTri_of_truth tris truth htris_ok unk forcedDiffs hfd_ok
      simp only [can2ColNTri] at h1
      change (trisPartialOk tris forcedDiffs && can2ColNTri tris unk forcedDiffs) = true
      rw [h1, h2]; rfl
    rw [hnotReal] at hreal; exact Bool.noConfusion hreal

/-! ## Section 4: Soundness of Stage-3 Explicit-Witness Connected Closure Certificates -/

private def IsDiffOf (w : List Nat) (d : Nat) : Prop :=
  ∃ u ∈ w, ∃ v ∈ w, u ≠ v ∧ rep42 (v + 42 - u) = d

private theorem checkRefute_sound {pid : Fin 8} {a b : Fin 5} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp pid a b f colA colB) {w : List Nat}
    (hw_lt : ∀ u ∈ w, u < 42)
    (hw_cl : ∀ u ∈ w, ∀ v ∈ w, u ≠ v → f (z13Nat v - z13Nat u) = colA ∨ f (z13Nat v - z13Nat u) = colB) :
    ∀ (extra : List (Nat × Bool)) (r : Refute),
      (∀ p ∈ extra, IsDiffOf w p.1 → f (z13Nat p.1) = if p.2 then colA else colB) →
      checkRefute pid a b w extra r = true → False := by
  have hlu : ∀ (extra : List (Nat × Bool)) (d : Nat) (v : Bool),
      (∀ p ∈ extra, IsDiffOf w p.1 → f (z13Nat p.1) = if p.2 then colA else colB) →
      d % 42 ≠ 0 →
      IsDiffOf w (rep42 d) →
      lookupAsg pid a b extra d = some v →
      f (z13Nat d) = if v then colA else colB := by
    intro extra d v hex hd0 hdiff h
    have hrep_f : f (z13Nat (rep42 d)) = f (z13Nat d) := by
      rcases z13Nat_rep42_eq_or_neg d with he | hn
      · rw [he]
      · rw [hn, P.symm _ (fun h0 => hd0 ((z13_eq_zero_iff ⟨d % 42, Nat.mod_lt _ (by decide)⟩).mp (by simpa [z13_eq_z13Nat, z13Nat] using h0)))]
    unfold lookupAsg at h; dsimp only at h
    cases hf : extra.find? (fun p => p.1 == rep42 d) with
    | some p =>
      rw [hf] at h; dsimp only at h; simp only [Option.some.injEq] at h
      have hpred := List.find?_some hf; simp only [beq_iff_eq] at hpred
      have hmem := List.mem_of_find?_eq_some hf
      rw [← hrep_f, ← hpred, ← h]
      exact hex p hmem (hpred ▸ hdiff)
    | none =>
      rw [hf] at h; dsimp only at h
      cases hfc : forcedNat pid (rep42 d) with
      | none => rw [hfc] at h; dsimp only at h; cases h
      | some c =>
        rw [hfc] at h; dsimp only at h
        have hfc' : specForced pid ⟨rep42 d % 42, Nat.mod_lt _ (by decide)⟩ = some c := hfc
        have hpf := P.forced_ab _ c hfc'
        have hz : z13 ⟨rep42 d % 42, Nat.mod_lt _ (by decide)⟩ = z13Nat (rep42 d) := by
          unfold z13 z13Nat; rfl
        rw [hz, hrep_f] at hpf
        by_cases hca : c = a
        · simp only [hca, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; simpa using hpf.1 hca
        · by_cases hcb : c = b
          · have hba : (b == a) = false := beq_false_of_ne P.a_ne_b.symm
            rw [hcb] at h
            simp only [hba, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h; simpa using hpf.2.1 hcb
          · simp [hca, hcb] at h
  intro extra r
  induction r generalizing extra with
  | badDiff u v =>
    intro _ hchk
    simp only [checkRefute, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
    rcases hchk with ⟨⟨⟨hu, hv⟩, huv⟩, hfc⟩
    cases hfd : forcedNat pid (rep42 (v + 42 - u)) with
    | none => rw [hfd] at hfc; exact Bool.noConfusion hfc
    | some c =>
      rw [hfd] at hfc; simp only [Bool.and_eq_true, bne_iff_ne] at hfc
      have hpf := (P.forced_ab _ c hfd).2.2 hfc.1 hfc.2
      have hult := hw_lt u hu; have hvlt := hw_lt v hv
      have hd0 : (v + 42 - u) % 42 ≠ 0 := by omega
      have hsub : z13Nat v - z13Nat u = z13Nat (v + 42 - u) := by
        rw [z13Nat_sub hult hvlt]; unfold z13 z13Nat; rfl
      have hrep : f (z13 ⟨rep42 (v + 42 - u) % 42, Nat.mod_lt _ (by decide)⟩) = f (z13Nat v - z13Nat u) := by
        change f (z13Nat (rep42 (v + 42 - u))) = _
        rw [hsub]
        rcases z13Nat_rep42_eq_or_neg (v + 42 - u) with he | hn
        · rw [he]
        · rw [hn, P.symm _ (fun h0 => hd0 ((z13_eq_zero_iff ⟨(v + 42 - u) % 42, Nat.mod_lt _ (by decide)⟩).mp (by simpa [z13_eq_z13Nat, z13Nat] using h0)))]
      rw [hrep] at hpf
      rcases hw_cl u hu v hv huv with hA | hB
      · exact hpf.1 hA
      · exact hpf.2 hB
  | badTri u v x isA =>
    intro hex hchk
    simp only [checkRefute, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hx⟩, huv⟩, hvx⟩, hux⟩, hl1⟩, hl2⟩, hl3⟩, hnt⟩
    have hult := hw_lt u hu; have hvlt := hw_lt v hv; have hxlt := hw_lt x hx
    have h1 := hlu extra (v + 42 - u) isA hex (by omega) ⟨u, hu, v, hv, huv, rfl⟩ hl1
    have h2 := hlu extra (x + 42 - u) isA hex (by omega) ⟨u, hu, x, hx, hux, rfl⟩ hl2
    have h3 := hlu extra (x + 42 - v) isA hex (by omega) ⟨v, hv, x, hx, hvx, rfl⟩ hl3
    have e1 : z13 ⟨v, hvlt⟩ - z13 ⟨u, hult⟩ = z13Nat (v + 42 - u) := by rw [z13_eq_z13Nat, z13_eq_z13Nat, z13Nat_sub hult hvlt]; unfold z13 z13Nat; rfl
    have e2 : z13 ⟨x, hxlt⟩ - z13 ⟨u, hult⟩ = z13Nat (x + 42 - u) := by rw [z13_eq_z13Nat, z13_eq_z13Nat, z13Nat_sub hult hxlt]; unfold z13 z13Nat; rfl
    have e3 : z13 ⟨x, hxlt⟩ - z13 ⟨v, hvlt⟩ = z13Nat (x + 42 - v) := by rw [z13_eq_z13Nat, z13_eq_z13Nat, z13Nat_sub hvlt hxlt]; unfold z13 z13Nat; rfl
    rw [← e1] at h1; rw [← e2] at h2; rw [← e3] at h3
    cases isA
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 hnt
      have ht := pairHyp_triB_fin42 P (fun h => huv (congrArg Fin.val h)) (fun h => hux (congrArg Fin.val h)) (fun h => hvx (congrArg Fin.val h)) h1 h2 h3
      exact Bool.noConfusion (ht.symm.trans hnt)
    · simp only [↓reduceIte] at h1 h2 h3 hnt
      have ht := pairHyp_triA_fin42 P (fun h => huv (congrArg Fin.val h)) (fun h => hux (congrArg Fin.val h)) (fun h => hvx (congrArg Fin.val h)) h1 h2 h3
      exact Bool.noConfusion (ht.symm.trans hnt)
  | prop p q r isA next ih =>
    intro hex hchk
    simp only [checkRefute, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq, Bool.not_eq_true'] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hpq⟩, hqr⟩, hpr⟩, hl1⟩, hl2⟩, hnt⟩, hnext⟩
    have hplt := hw_lt p hp; have hqlt := hw_lt q hq; have hrlt := hw_lt r hr
    have h1 := hlu extra (q + 42 - p) isA hex (by omega) ⟨p, hp, q, hq, hpq, rfl⟩ hl1
    have h2 := hlu extra (r + 42 - p) isA hex (by omega) ⟨p, hp, r, hr, hpr, rfl⟩ hl2
    have e1 : z13 ⟨q, hqlt⟩ - z13 ⟨p, hplt⟩ = z13Nat (q + 42 - p) := by rw [z13_eq_z13Nat, z13_eq_z13Nat, z13Nat_sub hplt hqlt]; unfold z13 z13Nat; rfl
    have e2 : z13 ⟨r, hrlt⟩ - z13 ⟨p, hplt⟩ = z13Nat (r + 42 - p) := by rw [z13_eq_z13Nat, z13_eq_z13Nat, z13Nat_sub hplt hrlt]; unfold z13 z13Nat; rfl
    rw [← e1] at h1; rw [← e2] at h2
    have h3 : f (z13Nat (rep42 (r + 42 - q))) = if !isA then colA else colB := by
      have hrep : f (z13Nat (rep42 (r + 42 - q))) = f (z13Nat r - z13Nat q) := by
        rw [z13Nat_sub hqlt hrlt]
        change f (z13Nat (rep42 (r + 42 - q))) = f (z13Nat (r + 42 - q))
        rcases z13Nat_rep42_eq_or_neg (r + 42 - q) with he | hn
        · rw [he]
        · rw [hn, P.symm _ (fun h0 => (by omega : (r + 42 - q) % 42 ≠ 0) ((z13_eq_zero_iff ⟨(r + 42 - q) % 42, Nat.mod_lt _ (by decide)⟩).mp (by simpa [z13_eq_z13Nat, z13Nat] using h0)))]
      rw [hrep]
      have hqre := hw_cl q hq r hr hqr
      rw [← z13_eq_z13Nat ⟨r, hrlt⟩, ← z13_eq_z13Nat ⟨q, hqlt⟩] at hqre
      cases isA
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at h1 h2 hnt ⊢
        rcases hqre with hA | hB
        · simpa [z13_eq_z13Nat] using hA
        · exfalso
          have ht := pairHyp_triB_fin42 P (fun h => hpq (congrArg Fin.val h)) (fun h => hpr (congrArg Fin.val h)) (fun h => hqr (congrArg Fin.val h)) h1 h2 hB
          exact Bool.noConfusion (ht.symm.trans hnt)
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at h1 h2 hnt ⊢
        rcases hqre with hA | hB
        · exfalso
          have ht := pairHyp_triA_fin42 P (fun h => hpq (congrArg Fin.val h)) (fun h => hpr (congrArg Fin.val h)) (fun h => hqr (congrArg Fin.val h)) h1 h2 hA
          exact Bool.noConfusion (ht.symm.trans hnt)
        · simpa [z13_eq_z13Nat] using hB
    apply ih ((rep42 (r + 42 - q), !isA) :: extra) _ hnext
    intro pair hmem hpd; simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact h3
    · exact hex pair hmem hpd
  | branch d lt rt ihl ihr =>
    intro hex hchk
    simp only [checkRefute, Bool.and_eq_true] at hchk
    by_cases hexist : IsDiffOf w (rep42 d)
    · obtain ⟨u, hu, v, hv, huv, hrep_eq⟩ := hexist
      have hult := hw_lt u hu; have hvlt := hw_lt v hv
      have hsub : z13Nat v - z13Nat u = z13Nat (v + 42 - u) := by rw [z13Nat_sub hult hvlt]; unfold z13 z13Nat; rfl
      have hfeq : f (z13Nat (rep42 d)) = f (z13Nat v - z13Nat u) := by
        rw [← hrep_eq, hsub]
        rcases z13Nat_rep42_eq_or_neg (v + 42 - u) with he | hn
        · rw [he]
        · rw [hn, P.symm _ (fun h0 => (by omega : (v + 42 - u) % 42 ≠ 0) ((z13_eq_zero_iff ⟨(v + 42 - u) % 42, Nat.mod_lt _ (by decide)⟩).mp (by simpa [z13_eq_z13Nat, z13Nat] using h0)))]
      rcases hw_cl u hu v hv huv with hA | hB
      · apply ihl ((rep42 d, true) :: extra) _ hchk.1
        intro p hp hpd; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simpa [hfeq] using hA
        · exact hex p hp hpd
      · apply ihr ((rep42 d, false) :: extra) _ hchk.2
        intro p hp hpd; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · simpa [hfeq] using hB
        · exact hex p hp hpd
    · apply ihl ((rep42 d, true) :: extra) _ hchk.1
      intro p hp hpd; simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact (hexist hpd).elim
      · exact hex p hp hpd

private theorem checkZip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, checkZip f xs ys = true →
      ∀ x ∈ xs, ∃ y ∈ ys, f x y = true
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [checkZip] at h
  | x :: xs, y :: ys, h, a, ha => by
    simp only [checkZip, Bool.and_eq_true] at h
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨y, by simp, h.1⟩
    · obtain ⟨y', hy', hf⟩ := checkZip_mem h.2 a ha
      exact ⟨y', by simp [hy'], hf⟩

private theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on hnd' (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    have := hinj y (by simp [hy]) x (by simp) hyx
    exact hx (this ▸ hy)

private def affMap (t : ZMod 546) (s : Bool) (z : Nat) : ZMod 546 :=
  if s then t - z13Nat z else t + z13Nat z

private theorem affMap_inj {t : ZMod 546} {s : Bool} {u v : Nat} (hu : u < 42) (hv : v < 42)
    (h : affMap t s u = affMap t s v) : u = v := by
  cases s <;> simp only [affMap, Bool.false_eq_true, ↓reduceIte] at h
  · exact z13Nat_inj hu hv (add_left_cancel h)
  · exact z13Nat_inj hu hv (by have := sub_right_inj.mp h; exact this)

private theorem affMap_diff (t : ZMod 546) (s : Bool) (u v : Nat) :
    affMap t s v - affMap t s u = if s then -(z13Nat v - z13Nat u) else z13Nat v - z13Nat u := by
  cases s <;> simp only [affMap, Bool.false_eq_true, ↓reduceIte] <;> abel

private theorem z13Nat_affImg (h : Nat) (neg : Bool) (z : Nat) :
    z13Nat (affImg h neg z) = if neg then z13Nat h - z13Nat z else z13Nat z - z13Nat h := by
  have sub_mod : ∀ a b : Nat, z13Nat ((a + 42 - b % 42) % 42) = z13Nat a - z13Nat b := by
    intro a b
    have hlt1 : a % 42 < 42 := Nat.mod_lt a (by decide)
    have hlt2 : b % 42 < 42 := Nat.mod_lt b (by decide)
    have hm : (a + 42 - b % 42) % 42 = (a % 42 + 42 - b % 42) % 42 := by omega
    have hs := z13Nat_sub hlt2 hlt1
    have h1 : z13Nat (a % 42) = z13Nat a := by simp [z13Nat]
    have h2 : z13Nat (b % 42) = z13Nat b := by simp [z13Nat]
    rw [h1, h2] at hs
    rw [hm, hs]; unfold z13 z13Nat; simp
  cases neg <;> simp only [affImg, Bool.false_eq_true, ↓reduceIte]
  · exact sub_mod z h
  · exact sub_mod h z

private theorem affImg_inj_lt {h : Nat} {neg : Bool} {u v : Nat} (hu : u < 42) (hv : v < 42)
    (heq : affImg h neg u = affImg h neg v) : u = v := by
  have h1 := congrArg z13Nat heq
  rw [z13Nat_affImg, z13Nat_affImg] at h1
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1
  · exact z13Nat_inj hu hv (sub_left_inj.mp h1)
  · exact z13Nat_inj hu hv (sub_right_inj.mp h1)

private def IsAffImg (w : List Nat) (Y : Finset (ZMod 546)) : Prop :=
  ∃ (t : ZMod 546) (s : Bool),
    w.Nodup ∧ (∀ z ∈ w, z < 42) ∧ Y = (w.map (affMap t s)).toFinset

private theorem isAffImg_card {w : List Nat} {Y : Finset (ZMod 546)} (h : IsAffImg w Y) :
    Y.card = w.length := by
  obtain ⟨t, s, hnd, hlt, rfl⟩ := h
  have hndm : (w.map (affMap t s)).Nodup :=
    nodup_map_on hnd (fun u hu v hv heq => affMap_inj (hlt u hu) (hlt v hv) heq)
  rw [List.toFinset_card_of_nodup hndm, List.length_map]

private theorem isAffImg_clique {pid : Fin 8} {a b : Fin 5} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp pid a b f colA colB) {X Y : Finset (ZMod 546)} {w : List Nat}
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) = colA ∨ f (y - x) = colB)
    (hYX : Y ⊆ X) (himg : IsAffImg w Y) :
    ∀ u ∈ w, ∀ v ∈ w, u ≠ v → f (z13Nat v - z13Nat u) = colA ∨ f (z13Nat v - z13Nat u) = colB := by
  obtain ⟨t, s, _, hlt, rfl⟩ := himg
  intro u hu v hv huv
  have hmu : affMap t s u ∈ X := hYX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
  have hmv : affMap t s v ∈ X := hYX (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, hv, rfl⟩))
  have hne : affMap t s u ≠ affMap t s v := fun h => huv (affMap_inj (hlt u hu) (hlt v hv) h)
  have hedge := hX _ hmu _ hmv hne
  rw [affMap_diff] at hedge
  cases s
  · simpa using hedge
  · simp only [↓reduceIte] at hedge
    have hd0 : z13Nat v - z13Nat u ≠ 0 :=
      sub_ne_zero.mpr (fun h => huv (z13Nat_inj (hlt u hu) (hlt v hv) h.symm))
    rwa [P.symm _ hd0] at hedge

private theorem affImg_of_checkExtWit {cert : Stage3Cert} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp cert.pid cert.a cert.b f colA colB)
    (hcert : checkStage3Cert cert = true)
    {X Y : Finset (ZMod 546)} {w : List Nat} {wit : ExtWit}
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) = colA ∨ f (y - x) = colB)
    (hYX : Y ⊆ X) (himg : IsAffImg w Y) (hwit : checkExtWit cert w wit = true) :
    ∃ w' ∈ cert.reach, IsAffImg w' Y := by
  unfold checkStage3Cert at hcert
  simp only [Bool.and_eq_true] at hcert
  have hreachOk := List.all_eq_true.mp hcert.1.1.2
  cases wit with
  | refute r =>
    obtain ⟨t, s, _, hlt, rfl⟩ := himg
    exfalso
    exact checkRefute_sound P hlt (isAffImg_clique P hX hYX ⟨t, s, ‹_›, hlt, rfl⟩) [] r (by simp) hwit
  | inReach idx h neg =>
    unfold checkExtWit at hwit; dsimp only at hwit
    cases hget : cert.reach[idx]? with
    | none => rw [hget] at hwit; dsimp only at hwit; exact Bool.noConfusion hwit
    | some target =>
      rw [hget] at hwit; dsimp only at hwit
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hwit
      have htmem : target ∈ cert.reach := List.mem_of_getElem? hget
      have htok := hreachOk target htmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
      have htnd : target.Nodup := htok.1.1.1
      have htlt : ∀ z ∈ target, z < 42 := fun z hz => by
        simpa using List.all_eq_true.mp htok.1.1.2 z hz
      obtain ⟨t, s, hwnd, hwlt, rfl⟩ := himg
      have himg_eq : (w.map (affImg h neg)).toFinset = target.toFinset := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
          exact List.mem_toFinset.mpr (by simpa using hwit.2 u hu)
        · have hndm : (w.map (affImg h neg)).Nodup :=
            nodup_map_on hwnd (fun u hu v hv heq => affImg_inj_lt (hwlt u hu) (hwlt v hv) heq)
          rw [List.toFinset_card_of_nodup hndm, List.length_map,
              List.toFinset_card_of_nodup htnd, hwit.1]
      let t' : ZMod 546 := if s then t - z13Nat h else t + z13Nat h
      let s' : Bool := if neg then !s else s
      have hcomp : ∀ z : Nat, affMap t' s' (affImg h neg z) = affMap t s z := by
        intro z
        unfold affMap
        rw [z13Nat_affImg]
        cases s <;> cases neg <;> simp [t', s']
        abel
      refine ⟨target, htmem, t', s', htnd, htlt, ?_⟩
      ext y; simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hmem : affImg h neg u ∈ target :=
          List.mem_toFinset.mp (himg_eq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩))
        exact ⟨affImg h neg u, hmem, hcomp u⟩
      · rintro ⟨z', hz', rfl⟩
        have hmem : z' ∈ (w.map (affImg h neg)).toFinset := himg_eq.symm ▸ List.mem_toFinset.mpr hz'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
        exact ⟨u, hu, (hcomp u).symm⟩

private theorem exists_mono_tri_of_card_ge_6 {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    {X : Finset (ZMod 546)}
    (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) = colA ∨ f (y - x) = colB)
    (hcard : 6 ≤ X.card) :
    ∃ x0 ∈ X, ∃ x1 ∈ X, ∃ x2 ∈ X, x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 ∧
      ((f (x1 - x0) = colA ∧ f (x2 - x0) = colA ∧ f (x2 - x1) = colA) ∨
       (f (x1 - x0) = colB ∧ f (x2 - x0) = colB ∧ f (x2 - x1) = colB)) := by
  classical
  obtain ⟨x0, hx0⟩ := card_pos.mp (by omega : 0 < X.card)
  let Y := X.erase x0
  have hYcard : 5 ≤ Y.card := by rw [card_erase_of_mem hx0]; omega
  let NA := Y.filter fun y => f (y - x0) = colA
  let NB := Y.filter fun y => f (y - x0) = colB
  have hYsub : Y ⊆ NA ∪ NB := by
    intro y hy
    have hy' := mem_erase.mp hy
    rcases hX x0 hx0 y hy'.2 hy'.1.symm with hA | hB
    · exact mem_union_left _ (mem_filter.mpr ⟨hy, hA⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, hB⟩)
  have hsum : 5 ≤ NA.card + NB.card :=
    hYcard.trans ((card_le_card hYsub).trans (card_union_le NA NB))
  have pick3 : ∀ S : Finset (ZMod 546), 3 ≤ S.card →
      ∃ y1 ∈ S, ∃ y2 ∈ S, ∃ y3 ∈ S, y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
    intro S hS
    obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y2, hy2⟩ := card_pos.mp (by rw [card_erase_of_mem hy1]; omega : 0 < (S.erase y1).card)
    obtain ⟨y3, hy3⟩ := card_pos.mp (by rw [card_erase_of_mem hy2, card_erase_of_mem hy1]; omega : 0 < ((S.erase y1).erase y2).card)
    exact ⟨y1, hy1, y2, (mem_erase.mp hy2).2, y3, (mem_erase.mp (mem_erase.mp hy3).2).2,
      (mem_erase.mp hy2).1.symm, (mem_erase.mp (mem_erase.mp hy3).2).1.symm, (mem_erase.mp hy3).1.symm⟩
  by_cases hA3 : 3 ≤ NA.card
  · obtain ⟨y1, hy1, y2, hy2, y3, hy3, h12, h13, h23⟩ := pick3 NA hA3
    have m1 := mem_filter.mp hy1; have m2 := mem_filter.mp hy2; have m3 := mem_filter.mp hy3
    have e1 := mem_erase.mp m1.1; have e2 := mem_erase.mp m2.1; have e3 := mem_erase.mp m3.1
    rcases hX y1 e1.2 y2 e2.2 h12 with h12A | h12B
    · exact ⟨x0, hx0, y1, e1.2, y2, e2.2, e1.1.symm, e2.1.symm, h12, Or.inl ⟨m1.2, m2.2, h12A⟩⟩
    · rcases hX y1 e1.2 y3 e3.2 h13 with h13A | h13B
      · exact ⟨x0, hx0, y1, e1.2, y3, e3.2, e1.1.symm, e3.1.symm, h13, Or.inl ⟨m1.2, m3.2, h13A⟩⟩
      · rcases hX y2 e2.2 y3 e3.2 h23 with h23A | h23B
        · exact ⟨x0, hx0, y2, e2.2, y3, e3.2, e2.1.symm, e3.1.symm, h23, Or.inl ⟨m2.2, m3.2, h23A⟩⟩
        · exact ⟨y1, e1.2, y2, e2.2, y3, e3.2, h12, h13, h23, Or.inr ⟨h12B, h13B, h23B⟩⟩
  · have hB3 : 3 ≤ NB.card := by omega
    obtain ⟨y1, hy1, y2, hy2, y3, hy3, h12, h13, h23⟩ := pick3 NB hB3
    have m1 := mem_filter.mp hy1; have m2 := mem_filter.mp hy2; have m3 := mem_filter.mp hy3
    have e1 := mem_erase.mp m1.1; have e2 := mem_erase.mp m2.1; have e3 := mem_erase.mp m3.1
    rcases hX y1 e1.2 y2 e2.2 h12 with h12A | h12B
    · rcases hX y1 e1.2 y3 e3.2 h13 with h13A | h13B
      · rcases hX y2 e2.2 y3 e3.2 h23 with h23A | h23B
        · exact ⟨y1, e1.2, y2, e2.2, y3, e3.2, h12, h13, h23, Or.inl ⟨h12A, h13A, h23A⟩⟩
        · exact ⟨x0, hx0, y2, e2.2, y3, e3.2, e2.1.symm, e3.1.symm, h23, Or.inr ⟨m2.2, m3.2, h23B⟩⟩
      · exact ⟨x0, hx0, y1, e1.2, y3, e3.2, e1.1.symm, e3.1.symm, h13, Or.inr ⟨m1.2, m3.2, h13B⟩⟩
    · exact ⟨x0, hx0, y1, e1.2, y2, e2.2, e1.1.symm, e2.1.symm, h12, Or.inr ⟨m1.2, m2.2, h12B⟩⟩

private theorem filter_len6 {α : Type} (g : α → Bool) (a0 a1 a2 a3 a4 a5 : α) :
    ([a0, a1, a2, a3, a4, a5].filter g).length =
      (if g a0 then 1 else 0) + (if g a1 then 1 else 0) + (if g a2 then 1 else 0) +
      (if g a3 then 1 else 0) + (if g a4 then 1 else 0) + (if g a5 then 1 else 0) := by
  simp only [List.filter]
  cases g a0 <;> cases g a1 <;> cases g a2 <;> cases g a3 <;> cases g a4 <;> cases g a5 <;> rfl

private theorem split6_exists (g0 g1 g2 g3 g4 g5 : Bool)
    (h3 : (if g0 then 1 else 0) + (if g1 then 1 else 0) + (if g2 then 1 else 0) +
          (if g3 then 1 else 0) + (if g4 then 1 else 0) + (if g5 then 1 else 0) = 3) :
    ([(g0, g1, g2, g3, g4, g5), (g0, g1, g3, g2, g4, g5),
      (g0, g1, g4, g2, g3, g5), (g0, g1, g5, g2, g3, g4),
      (g0, g2, g3, g1, g4, g5), (g0, g2, g4, g1, g3, g5),
      (g0, g2, g5, g1, g3, g4), (g0, g3, g4, g1, g2, g5),
      (g0, g3, g5, g1, g2, g4), (g0, g4, g5, g1, g2, g3)] :
      List (Bool × Bool × Bool × Bool × Bool × Bool)).any
        (fun (a, b, c, d, e, f) =>
          (a && b && c && !d && !e && !f) || (!a && !b && !c && d && e && f)) = true := by
  cases g0 <;> cases g1 <;> cases g2 <;> cases g3 <;> cases g4 <;> cases g5 <;> simp_all

private theorem affImg_no_opp6 {cert : Stage3Cert} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp cert.pid cert.a cert.b f colA colB)
    (hcert : checkStage3Cert cert = true) (hbound : cert.bound ≤ 6)
    {w : List Nat} (hw : w ∈ cert.reach) {Z TA TB : Finset (ZMod 546)}
    (himg : IsAffImg w Z)
    (hTA_card : TA.card = 3) (hTB_card : TB.card = 3)
    (hdisj : Disjoint TA TB) (hunion : TA ∪ TB = Z)
    (hTA_cl : ∀ x ∈ TA, ∀ y ∈ TA, x ≠ y → f (y - x) = colA)
    (hTB_cl : ∀ x ∈ TB, ∀ y ∈ TB, x ≠ y → f (y - x) = colB) : False := by
  classical
  unfold checkStage3Cert at hcert
  simp only [Bool.and_eq_true] at hcert
  have htok := List.all_eq_true.mp hcert.1.1.2 w hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at htok
  have hnoOpp : hasOpp6 cert.pid cert.a cert.b w = false := by
    rcases htok.2 with hgt | hfls
    · omega
    · exact hfls
  have hZcard : Z.card = 6 := by rw [← hunion, card_union_of_disjoint hdisj, hTA_card, hTB_card]
  have hwlen : w.length = 6 := by rw [← isAffImg_card himg, hZcard]
  obtain ⟨t, s, hwnd, hwlt, hZeq⟩ := himg
  rcases w with _ | ⟨u0, _ | ⟨u1, _ | ⟨u2, _ | ⟨u3, _ | ⟨u4, _ | ⟨u5, _ | _⟩⟩⟩⟩⟩⟩
  · simp at hwlen
  · simp at hwlen
  · simp at hwlen
  · simp at hwlen
  · simp at hwlen
  · simp at hwlen
  swap
  · simp at hwlen
  have tri_of_TA : ∀ p1 p2 p3 : Nat, p1 ∈ [u0, u1, u2, u3, u4, u5] →
      p2 ∈ [u0, u1, u2, u3, u4, u5] → p3 ∈ [u0, u1, u2, u3, u4, u5] →
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      affMap t s p1 ∈ TA → affMap t s p2 ∈ TA → affMap t s p3 ∈ TA →
      isTri42Nat cert.pid cert.a p1 p2 p3 = true := by
    intro p1 p2 p3 h1 h2 h3 h12 h13 h23 m1 m2 m3
    have lt1 := hwlt p1 h1; have lt2 := hwlt p2 h2; have lt3 := hwlt p3 h3
    have e12 : f (z13 ⟨p2, lt2⟩ - z13 ⟨p1, lt1⟩) = colA := by
      have hne : affMap t s p1 ≠ affMap t s p2 := fun h => h12 (affMap_inj lt1 lt2 h)
      have hc := hTA_cl _ m1 _ m2 hne
      rw [affMap_diff] at hc
      rw [z13_eq_z13Nat, z13_eq_z13Nat]
      cases s
      · simpa using hc
      · simp only [↓reduceIte] at hc
        rwa [P.symm _ (sub_ne_zero.mpr (fun h => h12 (z13Nat_inj lt1 lt2 h.symm)))] at hc
    have e13 : f (z13 ⟨p3, lt3⟩ - z13 ⟨p1, lt1⟩) = colA := by
      have hne : affMap t s p1 ≠ affMap t s p3 := fun h => h13 (affMap_inj lt1 lt3 h)
      have hc := hTA_cl _ m1 _ m3 hne
      rw [affMap_diff] at hc; rw [z13_eq_z13Nat, z13_eq_z13Nat]
      cases s
      · simpa using hc
      · simp only [↓reduceIte] at hc
        rwa [P.symm _ (sub_ne_zero.mpr (fun h => h13 (z13Nat_inj lt1 lt3 h.symm)))] at hc
    have e23 : f (z13 ⟨p3, lt3⟩ - z13 ⟨p2, lt2⟩) = colA := by
      have hne : affMap t s p2 ≠ affMap t s p3 := fun h => h23 (affMap_inj lt2 lt3 h)
      have hc := hTA_cl _ m2 _ m3 hne
      rw [affMap_diff] at hc; rw [z13_eq_z13Nat, z13_eq_z13Nat]
      cases s
      · simpa using hc
      · simp only [↓reduceIte] at hc
        rwa [P.symm _ (sub_ne_zero.mpr (fun h => h23 (z13Nat_inj lt2 lt3 h.symm)))] at hc
    exact pairHyp_triA_fin42 P (fun h => h12 (congrArg Fin.val h))
      (fun h => h13 (congrArg Fin.val h)) (fun h => h23 (congrArg Fin.val h)) e12 e13 e23
  have tri_of_TB : ∀ p1 p2 p3 : Nat, p1 ∈ [u0, u1, u2, u3, u4, u5] →
      p2 ∈ [u0, u1, u2, u3, u4, u5] → p3 ∈ [u0, u1, u2, u3, u4, u5] →
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
      affMap t s p1 ∈ TB → affMap t s p2 ∈ TB → affMap t s p3 ∈ TB →
      isTri42Nat cert.pid cert.b p1 p2 p3 = true := by
    intro p1 p2 p3 h1 h2 h3 h12 h13 h23 m1 m2 m3
    have lt1 := hwlt p1 h1; have lt2 := hwlt p2 h2; have lt3 := hwlt p3 h3
    have e12 : f (z13 ⟨p2, lt2⟩ - z13 ⟨p1, lt1⟩) = colB := by
      have hne : affMap t s p1 ≠ affMap t s p2 := fun h => h12 (affMap_inj lt1 lt2 h)
      have hc := hTB_cl _ m1 _ m2 hne
      rw [affMap_diff] at hc; rw [z13_eq_z13Nat, z13_eq_z13Nat]
      cases s
      · simpa using hc
      · simp only [↓reduceIte] at hc
        rwa [P.symm _ (sub_ne_zero.mpr (fun h => h12 (z13Nat_inj lt1 lt2 h.symm)))] at hc
    have e13 : f (z13 ⟨p3, lt3⟩ - z13 ⟨p1, lt1⟩) = colB := by
      have hne : affMap t s p1 ≠ affMap t s p3 := fun h => h13 (affMap_inj lt1 lt3 h)
      have hc := hTB_cl _ m1 _ m3 hne
      rw [affMap_diff] at hc; rw [z13_eq_z13Nat, z13_eq_z13Nat]
      cases s
      · simpa using hc
      · simp only [↓reduceIte] at hc
        rwa [P.symm _ (sub_ne_zero.mpr (fun h => h13 (z13Nat_inj lt1 lt3 h.symm)))] at hc
    have e23 : f (z13 ⟨p3, lt3⟩ - z13 ⟨p2, lt2⟩) = colB := by
      have hne : affMap t s p2 ≠ affMap t s p3 := fun h => h23 (affMap_inj lt2 lt3 h)
      have hc := hTB_cl _ m2 _ m3 hne
      rw [affMap_diff] at hc; rw [z13_eq_z13Nat, z13_eq_z13Nat]
      cases s
      · simpa using hc
      · simp only [↓reduceIte] at hc
        rwa [P.symm _ (sub_ne_zero.mpr (fun h => h23 (z13Nat_inj lt2 lt3 h.symm)))] at hc
    exact pairHyp_triB_fin42 P (fun h => h12 (congrArg Fin.val h))
      (fun h => h13 (congrArg Fin.val h)) (fun h => h23 (congrArg Fin.val h)) e12 e13 e23
  let g (u : Nat) : Bool := decide (affMap t s u ∈ TA)
  have hmemZ : ∀ u ∈ [u0, u1, u2, u3, u4, u5], affMap t s u ∈ Z := fun u hu =>
    hZeq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩)
  have hmemTB : ∀ u ∈ [u0, u1, u2, u3, u4, u5], g u = false → affMap t s u ∈ TB := by
    intro u hu hfls
    have hnotA : affMap t s u ∉ TA := by simpa [g] using hfls
    rcases mem_union.mp (hunion.symm ▸ hmemZ u hu) with hA | hB
    · exact (hnotA hA).elim
    · exact hB
  have hmemTA : ∀ u, g u = true → affMap t s u ∈ TA := fun u h => by simpa [g] using h
  have hsum3 : (if g u0 then 1 else 0) + (if g u1 then 1 else 0) + (if g u2 then 1 else 0) +
      (if g u3 then 1 else 0) + (if g u4 then 1 else 0) + (if g u5 then 1 else 0) = 3 := by
    have hndm : ([u0, u1, u2, u3, u4, u5].map (affMap t s)).Nodup :=
      nodup_map_on hwnd (fun a ha b hb heq => affMap_inj (hwlt a ha) (hwlt b hb) heq)
    have hTA_eq : TA = (([u0, u1, u2, u3, u4, u5].filter g).map (affMap t s)).toFinset := by
      ext y; simp only [List.mem_toFinset, List.mem_map, List.mem_filter, g, decide_eq_true_eq]
      constructor
      · intro hyA
        have hyZ : y ∈ Z := hunion ▸ mem_union_left TB hyA
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hZeq ▸ hyZ))
        exact ⟨u, ⟨hu, hyA⟩, rfl⟩
      · rintro ⟨u, ⟨_, hyA⟩, rfl⟩; exact hyA
    have hndf : (([u0, u1, u2, u3, u4, u5].filter g).map (affMap t s)).Nodup :=
      nodup_map_on (hwnd.filter g) (fun a ha b hb heq =>
        affMap_inj (hwlt a (List.mem_of_mem_filter ha)) (hwlt b (List.mem_of_mem_filter hb)) heq)
    have hlen : ([u0, u1, u2, u3, u4, u5].filter g).length = 3 := by
      have hcard := congrArg Finset.card hTA_eq
      rw [hTA_card, List.toFinset_card_of_nodup hndf, List.length_map] at hcard
      exact hcard.symm
    rw [← filter_len6 g u0 u1 u2 u3 u4 u5, hlen]
  have hsp := split6_exists (g u0) (g u1) (g u2) (g u3) (g u4) (g u5) hsum3
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hwnd
  have mk_ok : ∀ p1 p2 p3 q1 q2 q3 : Nat,
      p1 ∈ [u0, u1, u2, u3, u4, u5] → p2 ∈ [u0, u1, u2, u3, u4, u5] → p3 ∈ [u0, u1, u2, u3, u4, u5] →
      q1 ∈ [u0, u1, u2, u3, u4, u5] → q2 ∈ [u0, u1, u2, u3, u4, u5] → q3 ∈ [u0, u1, u2, u3, u4, u5] →
      p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 → q1 ≠ q2 → q1 ≠ q3 → q2 ≠ q3 →
      ((g p1 && g p2 && g p3 && !g q1 && !g q2 && !g q3) ||
       (!g p1 && !g p2 && !g p3 && g q1 && g q2 && g q3)) = true →
      ((isTri42Nat cert.pid cert.a p1 p2 p3 && isTri42Nat cert.pid cert.b q1 q2 q3) ||
       (isTri42Nat cert.pid cert.b p1 p2 p3 && isTri42Nat cert.pid cert.a q1 q2 q3)) = true := by
    intro p1 p2 p3 q1 q2 q3 mp1 mp2 mp3 mq1 mq2 mq3 hp12 hp13 hp23 hq12 hq13 hq23 hcond
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hcond ⊢
    rcases hcond with ⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, hb1⟩, hb2⟩, hb3⟩ | ⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, ha1⟩, ha2⟩, ha3⟩
    · left
      exact ⟨tri_of_TA p1 p2 p3 mp1 mp2 mp3 hp12 hp13 hp23 (hmemTA p1 ha1) (hmemTA p2 ha2) (hmemTA p3 ha3),
             tri_of_TB q1 q2 q3 mq1 mq2 mq3 hq12 hq13 hq23 (hmemTB q1 mq1 hb1) (hmemTB q2 mq2 hb2) (hmemTB q3 mq3 hb3)⟩
    · right
      exact ⟨tri_of_TB p1 p2 p3 mp1 mp2 mp3 hp12 hp13 hp23 (hmemTB p1 mp1 hb1) (hmemTB p2 mp2 hb2) (hmemTB p3 mp3 hb3),
             tri_of_TA q1 q2 q3 mq1 mq2 mq3 hq12 hq13 hq23 (hmemTA q1 ha1) (hmemTA q2 ha2) (hmemTA q3 ha3)⟩
  have htrue : hasOpp6 cert.pid cert.a cert.b [u0, u1, u2, u3, u4, u5] = true := by
    unfold hasOpp6
    simp only [List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hsp ⊢
    rcases hsp with ⟨x, hx, hcond⟩
    rcases hwnd with ⟨⟨n01, n02, n03, n04, n05⟩, ⟨n12, n13, n14, n15⟩, ⟨n23, n24, n25⟩, ⟨n34, n35⟩, n45, _⟩
    have m0 : u0 ∈ [u0, u1, u2, u3, u4, u5] := by simp
    have m1 : u1 ∈ [u0, u1, u2, u3, u4, u5] := by simp
    have m2 : u2 ∈ [u0, u1, u2, u3, u4, u5] := by simp
    have m3 : u3 ∈ [u0, u1, u2, u3, u4, u5] := by simp
    have m4 : u4 ∈ [u0, u1, u2, u3, u4, u5] := by simp
    have m5 : u5 ∈ [u0, u1, u2, u3, u4, u5] := by simp
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨((u0, u1, u2), (u3, u4, u5)), by simp, mk_ok u0 u1 u2 u3 u4 u5 m0 m1 m2 m3 m4 m5 n01 n02 n12 n34 n35 n45 hcond⟩
    · exact ⟨((u0, u1, u3), (u2, u4, u5)), by simp, mk_ok u0 u1 u3 u2 u4 u5 m0 m1 m3 m2 m4 m5 n01 n03 n13 n24 n25 n45 hcond⟩
    · exact ⟨((u0, u1, u4), (u2, u3, u5)), by simp, mk_ok u0 u1 u4 u2 u3 u5 m0 m1 m4 m2 m3 m5 n01 n04 n14 n23 n25 n35 hcond⟩
    · exact ⟨((u0, u1, u5), (u2, u3, u4)), by simp, mk_ok u0 u1 u5 u2 u3 u4 m0 m1 m5 m2 m3 m4 n01 n05 n15 n23 n24 n34 hcond⟩
    · exact ⟨((u0, u2, u3), (u1, u4, u5)), by simp, mk_ok u0 u2 u3 u1 u4 u5 m0 m2 m3 m1 m4 m5 n02 n03 n23 n14 n15 n45 hcond⟩
    · exact ⟨((u0, u2, u4), (u1, u3, u5)), by simp, mk_ok u0 u2 u4 u1 u3 u5 m0 m2 m4 m1 m3 m5 n02 n04 n24 n13 n15 n35 hcond⟩
    · exact ⟨((u0, u2, u5), (u1, u3, u4)), by simp, mk_ok u0 u2 u5 u1 u3 u4 m0 m2 m5 m1 m3 m4 n02 n05 n25 n13 n14 n34 hcond⟩
    · exact ⟨((u0, u3, u4), (u1, u2, u5)), by simp, mk_ok u0 u3 u4 u1 u2 u5 m0 m3 m4 m1 m2 m5 n03 n04 n34 n12 n15 n25 hcond⟩
    · exact ⟨((u0, u3, u5), (u1, u2, u4)), by simp, mk_ok u0 u3 u5 u1 u2 u4 m0 m3 m5 m1 m2 m4 n03 n05 n35 n12 n14 n24 hcond⟩
    · exact ⟨((u0, u4, u5), (u1, u2, u3)), by simp, mk_ok u0 u4 u5 u1 u2 u3 m0 m4 m5 m1 m2 m3 n04 n05 n45 n12 n13 n23 hcond⟩
  rw [hnoOpp] at htrue; exact Bool.noConfusion htrue

/-- Soundness of Stage-3 explicit-witness connected closure certificates (`cert.bound ≥ 6`). -/
private theorem stage3_pair_bound {cert : Stage3Cert} {f : ZMod 546 → Fin 6} {colA colB : Fin 6}
    (P : PairHyp cert.pid cert.a cert.b f colA colB)
    (hcert : checkStage3Cert cert = true) (hbound6 : 6 ≤ cert.bound)
    {X : Finset (ZMod 546)} (hX : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) = colA ∨ f (y - x) = colB) :
    X.card ≤ cert.bound := by
  classical
  by_contra hgt
  push Not at hgt
  have hX6 : 6 ≤ X.card := by omega
  obtain ⟨x0, hx0, x1, hx1, x2, hx2, h01, h02, h12, htri⟩ := exists_mono_tri_of_card_ge_6 hX hX6
  have hcert' := hcert
  unfold checkStage3Cert at hcert'
  simp only [Bool.and_eq_true] at hcert'
  rcases hcert' with ⟨⟨⟨hlinks, hreachOk⟩, hbaseOk⟩, hextsOk⟩
  have hlink_of_tri : ∀ {u v q : ZMod 546} (s : Bool), u ≠ v → u ≠ q → v ≠ q →
      ((f (v - u) = colA ∧ f (q - u) = colA ∧ f (q - v) = colA) ∨
       (f (v - u) = colB ∧ f (q - u) = colB ∧ f (q - v) = colB)) →
      ∃ x y : Nat, x < 42 ∧ y < 42 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (x, y) ∈ cert.links ∧
        ((if s then u - z13Nat x else u + z13Nat x) = v ∧ (if s then u - z13Nat y else u + z13Nat y) = q ∨
         (if s then u - z13Nat x else u + z13Nat x) = q ∧ (if s then u - z13Nat y else u + z13Nat y) = v) := by
    intro u v q s huv huq hvq htr
    have extract : ∀ (i : Fin 5) (c : Fin 6)
        (htri_i : ∀ a1 a2 : ZMod 546, a1 ≠ 0 → a2 ≠ 0 → a1 ≠ a2 →
          f a1 = c → f a2 = c → f (a2 - a1) = c →
          ∃ p1 p2 : Fin 42, a1 = z13 p1 ∧ a2 = z13 p2 ∧ specTri42 cert.pid i p1 p2 = true)
        (hlink_i : (specVerts42 cert.pid i).all (fun x => (specVerts42 cert.pid i).all (fun y =>
          !(x.val < y.val && specTri42 cert.pid i x y) || (x.val, y.val) ∈ cert.links)) = true),
        f (v - u) = c → f (q - u) = c → f (q - v) = c →
        ∃ x y : Nat, x < 42 ∧ y < 42 ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (x, y) ∈ cert.links ∧
          ((if s then u - z13Nat x else u + z13Nat x) = v ∧ (if s then u - z13Nat y else u + z13Nat y) = q ∨
           (if s then u - z13Nat x else u + z13Nat x) = q ∧ (if s then u - z13Nat y else u + z13Nat y) = v) := by
      intro i c htri_i hlink_i h1 h2 h3
      have hdv : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
      have hdq : q - u ≠ 0 := sub_ne_zero.mpr huq.symm
      have hdqv : q - v ≠ 0 := sub_ne_zero.mpr hvq.symm
      obtain ⟨p1, p2, hp1, hp2, hp12⟩ : ∃ p1 p2 : Fin 42,
          (if s then u - v else v - u) = z13 p1 ∧
          (if s then u - q else q - u) = z13 p2 ∧
          specTri42 cert.pid i p1 p2 = true := by
        cases s
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact htri_i (v - u) (q - u) hdv hdq (fun h => hvq (sub_left_inj.mp h)) h1 h2
            (by rw [show (q - u) - (v - u) = q - v by abel]; exact h3)
        · simp only [↓reduceIte]
          have e1 : f (u - v) = c := by rw [show u - v = -(v - u) by abel, P.symm _ hdv]; exact h1
          have e2 : f (u - q) = c := by rw [show u - q = -(q - u) by abel, P.symm _ hdq]; exact h2
          have e3 : f ((u - q) - (u - v)) = c := by
            rw [show (u - q) - (u - v) = -(q - v) by abel, P.symm _ hdqv]; exact h3
          exact htri_i (u - v) (u - q) (sub_ne_zero.mpr huv) (sub_ne_zero.mpr huq)
            (fun h => hvq (sub_right_inj.mp h)) e1 e2 e3
      have hpr := (tri_props_unpack cert.pid i).2.2.1 p1 p2 hp12
      have h0not := (tri_props_unpack cert.pid i).2.1
      have hp10 : p1.val ≠ 0 := fun h => h0not (Fin.ext (show p1.val = (⟨0, by decide⟩ : Fin 42).val from h) ▸ hpr.2.1)
      have hp20 : p2.val ≠ 0 := fun h => h0not (Fin.ext (show p2.val = (⟨0, by decide⟩ : Fin 42).val from h) ▸ hpr.2.2.1)
      have hp12ne : p1.val ≠ p2.val := fun h => hpr.1 (Fin.ext h)
      have heq_v : (if s then u - z13Nat p1.val else u + z13Nat p1.val) = v := by
        rw [← z13_eq_z13Nat]; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp1 ⊢ <;>
          rw [← hp1] <;> abel
      have heq_q : (if s then u - z13Nat p2.val else u + z13Nat p2.val) = q := by
        rw [← z13_eq_z13Nat]; cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hp2 ⊢ <;>
          rw [← hp2] <;> abel
      rcases lt_or_gt_of_ne hp12ne with hlt | hgt'
      · have hlk := List.all_eq_true.mp (List.all_eq_true.mp hlink_i p1 hpr.2.1) p2 hpr.2.2.1
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlk
        have hmem : (p1.val, p2.val) ∈ cert.links := by
          rcases hlk with hfls | hm
          · simp [hlt, hp12] at hfls
          · exact hm
        exact ⟨p1.val, p2.val, p1.isLt, p2.isLt, hp10, hp20, hp12ne, hmem, Or.inl ⟨heq_v, heq_q⟩⟩
      · have hsym := hpr.2.2.2.1
        have hlk := List.all_eq_true.mp (List.all_eq_true.mp hlink_i p2 hpr.2.2.1) p1 hpr.2.1
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hlk
        have hmem : (p2.val, p1.val) ∈ cert.links := by
          rcases hlk with hfls | hm
          · simp [hgt', hsym] at hfls
          · exact hm
        exact ⟨p2.val, p1.val, p2.isLt, p1.isLt, hp20, hp10, hp12ne.symm, hmem, Or.inr ⟨heq_q, heq_v⟩⟩
    rcases htr with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact extract cert.a colA P.triA hlinks.1 h1 h2 h3
    · exact extract cert.b colB P.triB hlinks.2 h1 h2 h3
  -- Initial base triangle T = {x0, x1, x2} has an affine image in cert.reach
  let T : Finset (ZMod 546) := {x0, x1, x2}
  have hTX : T ⊆ X := by intro y hy; simp only [T, mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
  have hT_reach : ∃ w₀ ∈ cert.reach, IsAffImg w₀ T := by
    obtain ⟨x, y, hx, hy, hx0', hy0', hxy, hlk, hpair⟩ := hlink_of_tri false h01 h02 h12 htri
    obtain ⟨wit, _, hwit⟩ := checkZip_mem hbaseOk (x, y) hlk
    have himg0 : IsAffImg [0, x, y] T := by
      refine ⟨x0, false, ?_, ?_, ?_⟩
      · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton y⟩⟩
        · intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h <;> omega
        · intro hm; exact hxy (List.mem_singleton.mp hm)
      · intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> omega
      · ext z; simp only [T, mem_insert, mem_singleton, List.mem_toFinset, List.mem_map,
          List.mem_cons, List.not_mem_nil, or_false, affMap, Bool.false_eq_true, ↓reduceIte]
        have hz0 : x0 + z13Nat 0 = x0 := by simp [z13Nat]
        simp only [Bool.false_eq_true, ↓reduceIte] at hpair
        rcases hpair with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, Or.inl rfl, hz0⟩
            · exact ⟨x, Or.inr (Or.inl rfl), ex⟩
            · exact ⟨y, Or.inr (Or.inr rfl), ey⟩
          · rintro ⟨a', rfl | rfl | rfl, rfl⟩
            · exact Or.inl hz0
            · exact Or.inr (Or.inl ex)
            · exact Or.inr (Or.inr ey)
        · constructor
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, Or.inl rfl, hz0⟩
            · exact ⟨y, Or.inr (Or.inr rfl), ey⟩
            · exact ⟨x, Or.inr (Or.inl rfl), ex⟩
          · rintro ⟨a', rfl | rfl | rfl, rfl⟩
            · exact Or.inl hz0
            · exact Or.inr (Or.inr ex)
            · exact Or.inr (Or.inl ey)
    exact affImg_of_checkExtWit P hcert hX hTX himg0 hwit
  -- Pick Z ⊆ X of maximum cardinality with T ⊆ Z and ∃ w ∈ cert.reach, IsAffImg w Z
  let ℱ := X.powerset.filter fun Z => T ⊆ Z ∧ ∃ w ∈ cert.reach, IsAffImg w Z
  have hTℱ : T ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr hTX, Subset.rfl, hT_reach⟩
  obtain ⟨Z, hZℱ, hZmax⟩ := ℱ.exists_max_image Finset.card ⟨T, hTℱ⟩
  obtain ⟨hZpow, hTZ, w, hw_reach, himgZ⟩ := (by
    have h := mem_filter.mp hZℱ; exact ⟨h.1, h.2.1, h.2.2⟩ :
    Z ∈ X.powerset ∧ T ⊆ Z ∧ ∃ w ∈ cert.reach, IsAffImg w Z)
  have hZX : Z ⊆ X := mem_powerset.mp hZpow
  have hZle : Z.card ≤ cert.bound := by
    have htok := List.all_eq_true.mp hreachOk w hw_reach
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htok
    rw [isAffImg_card himgZ]; exact htok.1.2
  -- Key maximality property: NO monochromatic triangle {u, v, p} ⊆ X with u ∈ Z and p ∉ Z!
  have no_tri_cross : ∀ u ∈ Z, ∀ v ∈ X, ∀ p ∈ X, p ∉ Z → u ≠ v → u ≠ p → v ≠ p →
      ¬ ((f (v - u) = colA ∧ f (p - u) = colA ∧ f (p - v) = colA) ∨
         (f (v - u) = colB ∧ f (p - u) = colB ∧ f (p - v) = colB)) := by
    intro u huZ v hvX p hpX hpNotZ huv hup hvp htr
    obtain ⟨t, s, hwnd, hwlt, hZeq⟩ := himgZ
    obtain ⟨pu, hpu, hpu_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (hZeq ▸ huZ))
    obtain ⟨x, y, hx, hy, _, _, _, hlk, hpair⟩ := hlink_of_tri s huv hup hvp htr
    let v1 := (pu + x) % 42
    let v2 := (pu + y) % 42
    have hv1lt : v1 < 42 := Nat.mod_lt _ (by decide)
    have hv2lt : v2 < 42 := Nat.mod_lt _ (by decide)
    have ha1 : affMap t s v1 = if s then u - z13Nat x else u + z13Nat x := by
      rw [← hpu_eq]; cases s <;> simp only [affMap, Bool.false_eq_true, ↓reduceIte, v1, ← z13Nat_add] <;> abel
    have ha2 : affMap t s v2 = if s then u - z13Nat y else u + z13Nat y := by
      rw [← hpu_eq]; cases s <;> simp only [affMap, Bool.false_eq_true, ↓reduceIte, v2, ← z13Nat_add] <;> abel
    have hnew : v1 ∉ w ∨ v2 ∉ w := by
      rcases hpair with ⟨_, eqp⟩ | ⟨eqp, _⟩
      · right; intro hm
        have hpZ : p ∈ Z := hZeq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨v2, hm, ha2.trans eqp⟩)
        exact hpNotZ hpZ
      · left; intro hm
        have hpZ : p ∈ Z := hZeq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨v1, hm, ha1.trans eqp⟩)
        exact hpNotZ hpZ
    let w1 := if v1 ∈ w then w else v1 :: w
    let w2 := if v2 ∈ w1 then w1 else v2 :: w1
    have hw2_gt : w2.length > w.length := by
      rcases hnew with h1 | h2
      · have hw1 : w1 = v1 :: w := ite_eq_right_iff.mpr fun hm => (h1 hm).elim
        have hlen1 : w1.length = w.length + 1 := by simp [hw1]
        dsimp only [w2]; split_ifs <;> simp [hlen1]
      · by_cases h1 : v1 ∈ w
        · have hw1 : w1 = w := ite_eq_left_iff.mpr fun hm => (hm h1).elim
          have h2' : v2 ∉ w1 := hw1 ▸ h2
          dsimp only [w2]; rw [ite_eq_right_iff.mpr (fun hm => (h2' hm).elim), hw1]; simp
        · have hw1 : w1 = v1 :: w := ite_eq_right_iff.mpr fun hm => (h1 hm).elim
          have hlen1 : w1.length = w.length + 1 := by simp [hw1]
          dsimp only [w2]; split_ifs <;> simp [hlen1]
    have hmk : mkExt w pu x y = some w2 := by
      unfold mkExt; dsimp only [v1, v2, w1, w2] at hw2_gt ⊢; simp [hw2_gt]
    have hw2_mem : w2 ∈ listExts cert.links w := by
      unfold listExts
      exact List.mem_flatMap.mpr ⟨pu, hpu, List.mem_filterMap.mpr ⟨(x, y), hlk, hmk⟩⟩
    obtain ⟨wits, _, hwits⟩ := checkZip_mem hextsOk w hw_reach
    obtain ⟨wit, _, hwit⟩ := checkZip_mem hwits w2 hw2_mem
    have hw1_nd : w1.Nodup := by dsimp only [w1]; split_ifs with h; exact hwnd; exact List.nodup_cons.mpr ⟨h, hwnd⟩
    have hw2_nd : w2.Nodup := by dsimp only [w2]; split_ifs with h; exact hw1_nd; exact List.nodup_cons.mpr ⟨h, hw1_nd⟩
    have hw1_lt : ∀ z ∈ w1, z < 42 := by
      intro z hz; dsimp only [w1] at hz; split_ifs at hz
      · exact hwlt z hz
      · rcases List.mem_cons.mp hz with rfl | hz; exact hv1lt; exact hwlt z hz
    have hw2_lt : ∀ z ∈ w2, z < 42 := by
      intro z hz; dsimp only [w2] at hz; split_ifs at hz
      · exact hw1_lt z hz
      · rcases List.mem_cons.mp hz with rfl | hz; exact hv2lt; exact hw1_lt z hz
    let Z' := insert p (insert v Z)
    have hZ'_eq : Z' = (w2.map (affMap t s)).toFinset := by
      have hw1_mem : ∀ z, z ∈ w1 ↔ z = v1 ∨ z ∈ w := fun z => by
        dsimp only [w1]; split_ifs with h1
        · exact ⟨Or.inr, fun h => h.elim (fun e => e ▸ h1) id⟩
        · exact List.mem_cons
      have hw2_mem_iff : ∀ z, z ∈ w2 ↔ z = v2 ∨ z = v1 ∨ z ∈ w := fun z => by
        dsimp only [w2]; split_ifs with h2
        · exact ⟨fun hz => Or.inr ((hw1_mem z).mp hz), fun h => h.elim (fun e => e ▸ h2) ((hw1_mem z).mpr)⟩
        · simp only [List.mem_cons, hw1_mem]
      ext y'; simp only [Z', mem_insert, List.mem_toFinset, List.mem_map, hw2_mem_iff]
      have hz_iff : y' ∈ Z ↔ ∃ a ∈ w, affMap t s a = y' := by
        rw [hZeq, List.mem_toFinset, List.mem_map]
      rw [hz_iff]
      rcases hpair with ⟨ev, ep⟩ | ⟨ep, ev⟩
      · constructor
        · rintro (rfl | rfl | ⟨a', ha', rfl⟩)
          · exact ⟨v2, Or.inl rfl, ha2.trans ep⟩
          · exact ⟨v1, Or.inr (Or.inl rfl), ha1.trans ev⟩
          · exact ⟨a', Or.inr (Or.inr ha'), rfl⟩
        · rintro ⟨a', rfl | rfl | ha', rfl⟩
          · exact Or.inl (ha2.trans ep)
          · exact Or.inr (Or.inl (ha1.trans ev))
          · exact Or.inr (Or.inr ⟨a', ha', rfl⟩)
      · constructor
        · rintro (rfl | rfl | ⟨a', ha', rfl⟩)
          · exact ⟨v1, Or.inr (Or.inl rfl), ha1.trans ep⟩
          · exact ⟨v2, Or.inl rfl, ha2.trans ev⟩
          · exact ⟨a', Or.inr (Or.inr ha'), rfl⟩
        · rintro ⟨a', rfl | rfl | ha', rfl⟩
          · exact Or.inr (Or.inl (ha2.trans ev))
          · exact Or.inl (ha1.trans ep)
          · exact Or.inr (Or.inr ⟨a', ha', rfl⟩)
    have hZ'X : Z' ⊆ X := by
      intro y' hy'; simp only [Z', mem_insert] at hy'
      rcases hy' with rfl | rfl | hy'; exact hpX; exact hvX; exact hZX hy'
    have hZ'img : IsAffImg w2 Z' := ⟨t, s, hw2_nd, hw2_lt, hZ'_eq⟩
    obtain ⟨w', hw'_reach, hw'_img⟩ := affImg_of_checkExtWit P hcert hX hZ'X hZ'img hwit
    have hZ'ℱ : Z' ∈ ℱ := mem_filter.mpr ⟨mem_powerset.mpr hZ'X,
      hTZ.trans (fun y' hy' => mem_insert_of_mem (mem_insert_of_mem hy')), w', hw'_reach, hw'_img⟩
    have hmax := hZmax Z' hZ'ℱ
    have hlt_card : Z.card < Z'.card := by
      have h1 : Z.card ≤ (insert v Z).card := card_le_card (subset_insert v Z)
      have h2 : p ∉ insert v Z := by simp [mem_insert, hvp.symm, hpNotZ]
      rw [show Z' = insert p (insert v Z) from rfl, card_insert_of_notMem h2]; omega
    omega
  -- Now finish via a symmetric colour-swap helper on R := X \ Z!
  have hmono_le3 : ∀ i : Fin 5, specMono cert.pid i ≤ 3 := fun i => by unfold specMono; split_ifs <;> omega
  have hmonoA3 : ∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = colA) → Y.card ≤ 3 :=
    fun Y hY => (pairHyp_mono_bound P).1 Y hY |>.trans (hmono_le3 cert.a)
  have hmonoB3 : ∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = colB) → Y.card ≤ 3 :=
    fun Y hY => (pairHyp_mono_bound P).2 Y hY |>.trans (hmono_le3 cert.b)
  have close_given_T : ∀ (colT colO : Fin 6),
      colT ≠ colO →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → f (y - x) = colT ∨ f (y - x) = colO) →
      (∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = colT) → Y.card ≤ 3) →
      (∀ Y : Finset (ZMod 546), (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → f (v - u) = colO) → Y.card ≤ 3) →
      (∀ u ∈ Z, ∀ v ∈ X, ∀ p ∈ X, p ∉ Z → u ≠ v → u ≠ p → v ≠ p →
        ¬ ((f (v - u) = colT ∧ f (p - u) = colT ∧ f (p - v) = colT) ∨
           (f (v - u) = colO ∧ f (p - u) = colO ∧ f (p - v) = colO))) →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → f (b - a) = colT) →
      (∀ TA TB : Finset (ZMod 546), TA.card = 3 → TB.card = 3 → Disjoint TA TB → TA ∪ TB = Z →
        (∀ x ∈ TA, ∀ y ∈ TA, x ≠ y → f (y - x) = colT) →
        (∀ x ∈ TB, ∀ y ∈ TB, x ≠ y → f (y - x) = colO) → cert.bound ≤ 6 → False) →
      False := by
    intro colT colO hneTO hX' hmonoT hmonoO hnoCross' hT_cl hnoOpp'
    let R := X \ Z
    have hXR : Z.card + R.card = X.card := by
      change Z.card + (X \ Z).card = X.card
      have := card_sdiff_add_card_eq_card hZX; omega
    have hRpos : 1 ≤ R.card := by omega
    let NT (p : ZMod 546) : Finset (ZMod 546) := Z.filter fun z => f (z - p) = colT
    let NO (p : ZMod 546) : Finset (ZMod 546) := Z.filter fun z => f (z - p) = colO
    have hNT_cl : ∀ p ∈ R, ∀ u ∈ NT p, ∀ v ∈ NT p, u ≠ v → f (v - u) = colO := by
      intro p hp u hu v hv huv
      have hp' := mem_sdiff.mp hp
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hpu : u ≠ p := fun h => hp'.2 (h ▸ hu'.1)
      have hpv : v ≠ p := fun h => hp'.2 (h ▸ hv'.1)
      rcases hX' u (hZX hu'.1) v (hZX hv'.1) huv with hT | hO
      · exfalso
        have h1 : f (p - u) = colT := by rw [show p - u = -(u - p) by abel, P.symm _ (sub_ne_zero.mpr hpu)]; exact hu'.2
        have h2 : f (p - v) = colT := by rw [show p - v = -(v - p) by abel, P.symm _ (sub_ne_zero.mpr hpv)]; exact hv'.2
        exact hnoCross' u hu'.1 v (hZX hv'.1) p hp'.1 hp'.2 huv hpu hpv (Or.inl ⟨hT, h1, h2⟩)
      · exact hO
    have hNO_cl : ∀ p ∈ R, ∀ u ∈ NO p, ∀ v ∈ NO p, u ≠ v → f (v - u) = colT := by
      intro p hp u hu v hv huv
      have hp' := mem_sdiff.mp hp
      have hu' := mem_filter.mp hu; have hv' := mem_filter.mp hv
      have hpu : u ≠ p := fun h => hp'.2 (h ▸ hu'.1)
      have hpv : v ≠ p := fun h => hp'.2 (h ▸ hv'.1)
      rcases hX' u (hZX hu'.1) v (hZX hv'.1) huv with hT | hO
      · exact hT
      · exfalso
        have h1 : f (p - u) = colO := by rw [show p - u = -(u - p) by abel, P.symm _ (sub_ne_zero.mpr hpu)]; exact hu'.2
        have h2 : f (p - v) = colO := by rw [show p - v = -(v - p) by abel, P.symm _ (sub_ne_zero.mpr hpv)]; exact hv'.2
        exact hnoCross' u hu'.1 v (hZX hv'.1) p hp'.1 hp'.2 huv hpu hpv (Or.inr ⟨hO, h1, h2⟩)
    have hpartZ : ∀ p ∈ R, Disjoint (NT p) (NO p) ∧ NT p ∪ NO p = Z := by
      intro p hp
      have hp' := mem_sdiff.mp hp
      refine ⟨disjoint_left.mpr fun z h1 h2 => hneTO ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2), ?_⟩
      ext z; simp only [mem_union, mem_filter, NT, NO]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        have hpz : p ≠ z := fun h => hp'.2 (h ▸ hz)
        rcases hX' p hp'.1 z (hZX hz) hpz with hT | hO
        · exact Or.inl ⟨hz, hT⟩
        · exact Or.inr ⟨hz, hO⟩
    have hNT_le3 : ∀ p ∈ R, (NT p).card ≤ 3 := fun p hp => hmonoO (NT p) (hNT_cl p hp)
    have hNO_le3 : ∀ p ∈ R, (NO p).card ≤ 3 := fun p hp => hmonoT (NO p) (hNO_cl p hp)
    have hZ_sum : ∀ p ∈ R, (NT p).card + (NO p).card = Z.card := fun p hp => by
      rw [← card_union_of_disjoint (hpartZ p hp).1, (hpartZ p hp).2]
    by_cases hR1 : R.card = 1
    · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < R.card)
      have hNT3 := hNT_le3 p hp; have hNO3 := hNO_le3 p hp; have hZs := hZ_sum p hp
      have hZ6 : Z.card = 6 := by omega
      have hb6 : cert.bound ≤ 6 := by omega
      exact hnoOpp' (NO p) (NT p) (by omega) (by omega) (hpartZ p hp).1.symm
        (by rw [union_comm]; exact (hpartZ p hp).2) (hNO_cl p hp) (hNT_cl p hp) hb6
    · -- R.card ≥ 2!
      have hR2 : 2 ≤ R.card := by omega
      -- Every p ∈ R has |(NT p) ∩ T| ≤ 1, hence |(NO p) ∩ T| ≥ 2
      have hNO_T : ∀ p ∈ R, 2 ≤ (NO p ∩ T).card := by
        intro p hp
        have hNT_T : (NT p ∩ T).card ≤ 1 := by
          by_contra h2; push Not at h2
          obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (NT p ∩ T).card)
          obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((NT p ∩ T).erase u).card)
          have hv' := mem_erase.mp hv
          have huNT := (mem_inter.mp hu).1; have huT := (mem_inter.mp hu).2
          have hvNT := (mem_inter.mp hv'.2).1; have hvT := (mem_inter.mp hv'.2).2
          exact hneTO ((hT_cl u huT v hvT hv'.1.symm).symm.trans (hNT_cl p hp u huNT v hvNT hv'.1.symm))
        have hdisjT : Disjoint (NT p ∩ T) (NO p ∩ T) :=
          Disjoint.mono inter_subset_left inter_subset_left (hpartZ p hp).1
        have hunT : (NT p ∩ T) ∪ (NO p ∩ T) = T := by
          rw [← union_inter_distrib_right, (hpartZ p hp).2, inter_eq_right.mpr hTZ]
        have hsumT : (NT p ∩ T).card + (NO p ∩ T).card = 3 := by
          rw [← card_union_of_disjoint hdisjT, hunT, hTcard]
        omega
      -- Therefore R is a monochromatic colT-clique!
      have hR_clT : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → f (q - p) = colT := by
        intro p hp q hq hpq
        have hp' := mem_sdiff.mp hp; have hq' := mem_sdiff.mp hq
        rcases hX' p hp'.1 q hq'.1 hpq with hT | hO
        · exact hT
        · exfalso
          have hdisj_NO : Disjoint (NO p ∩ T) (NO q ∩ T) := by
            rw [disjoint_left]; intro z hz1 hz2
            have hzZ : z ∈ Z := (mem_filter.mp (mem_inter.mp hz1).1).1
            have h1 : f (z - p) = colO := (mem_filter.mp (mem_inter.mp hz1).1).2
            have h2 : f (z - q) = colO := (mem_filter.mp (mem_inter.mp hz2).1).2
            have hzp : z ≠ p := fun h => hp'.2 (h ▸ hzZ)
            have hzq : z ≠ q := fun h => hq'.2 (h ▸ hzZ)
            have e1 : f (p - z) = colO := by rw [show p - z = -(z - p) by abel, P.symm _ (sub_ne_zero.mpr hzp)]; exact h1
            have e2 : f (q - z) = colO := by rw [show q - z = -(z - q) by abel, P.symm _ (sub_ne_zero.mpr hzq)]; exact h2
            exact hnoCross' z hzZ p hp'.1 q hq'.1 hq'.2 hzp hzq hpq (Or.inr ⟨e1, e2, hO⟩)
          have hcardU := card_union_of_disjoint hdisj_NO
          have hle3 : ((NO p ∩ T) ∪ (NO q ∩ T)).card ≤ 3 :=
            (card_le_card (union_subset inter_subset_right inter_subset_right)).trans (by rw [hTcard])
          have := hNO_T p hp; have := hNO_T q hq; omega
      have hRle3 : R.card ≤ 3 := hmonoT R hR_clT
      -- For distinct p, q ∈ R, Disjoint (NT p) (NT q), so NT p ⊆ NO q, hence |NT p| ≤ 1!
      have hNT_disj : ∀ p ∈ R, ∀ q ∈ R, p ≠ q → Disjoint (NT p) (NT q) := by
        intro p hp q hq hpq
        have hp' := mem_sdiff.mp hp; have hq' := mem_sdiff.mp hq
        rw [disjoint_left]; intro z hz1 hz2
        have hzZ := (mem_filter.mp hz1).1
        have hzp : z ≠ p := fun h => hp'.2 (h ▸ hzZ)
        have hzq : z ≠ q := fun h => hq'.2 (h ▸ hzZ)
        have e1 : f (p - z) = colT := by rw [show p - z = -(z - p) by abel, P.symm _ (sub_ne_zero.mpr hzp)]; exact (mem_filter.mp hz1).2
        have e2 : f (q - z) = colT := by rw [show q - z = -(z - q) by abel, P.symm _ (sub_ne_zero.mpr hzq)]; exact (mem_filter.mp hz2).2
        exact hnoCross' z hzZ p hp'.1 q hq'.1 hq'.2 hzp hzq hpq (Or.inl ⟨e1, e2, hR_clT p hp q hq hpq⟩)
      have hNT_le1 : ∀ p ∈ R, (NT p).card ≤ 1 := by
        intro p hp
        obtain ⟨q, hq⟩ := card_pos.mp (by rw [card_erase_of_mem hp]; omega : 0 < (R.erase p).card)
        have hq' := mem_erase.mp hq
        have hsub : NT p ⊆ NO q := by
          intro z hz
          have hzZ := (mem_filter.mp hz).1
          rcases mem_union.mp ((hpartZ q hq'.2).2 ▸ hzZ) with h1 | h2
          · exact (disjoint_left.mp (hNT_disj p hp q hq'.2 hq'.1.symm) hz h1).elim
          · exact h2
        by_contra hgt1; push Not at hgt1
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (NT p).card)
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < ((NT p).erase u).card)
        have hv' := mem_erase.mp hv
        exact hneTO ((hNO_cl q hq'.2 u (hsub hu) v (hsub hv'.2) hv'.1.symm).symm.trans
          (hNT_cl p hp u hu v hv'.2 hv'.1.symm))
      obtain ⟨p0, hp0⟩ := card_pos.mp (by omega : 0 < R.card)
      have hZle4 : Z.card ≤ 4 := by
        have := hZ_sum p0 hp0; have := hNT_le1 p0 hp0; have := hNO_le3 p0 hp0; omega
      have hR3 : R.card = 3 := by omega
      have hZ4 : Z.card = 4 := by omega
      -- Pick all 3 distinct elements p1, p2, p3 ∈ R; each has |NT p_k| = 1!
      obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < R.card)
      obtain ⟨p2, hp2⟩ := card_pos.mp (by rw [card_erase_of_mem hp1]; omega : 0 < (R.erase p1).card)
      obtain ⟨p3, hp3⟩ := card_pos.mp (by rw [card_erase_of_mem hp2, card_erase_of_mem hp1]; omega : 0 < ((R.erase p1).erase p2).card)
      have hp2' := mem_erase.mp hp2
      have hp3' := mem_erase.mp hp3
      have hp3'' := mem_erase.mp hp3'.2
      have h1_card : (NT p1).card = 1 := by have := hZ_sum p1 hp1; have := hNT_le1 p1 hp1; have := hNO_le3 p1 hp1; omega
      have h2_card : (NT p2).card = 1 := by have := hZ_sum p2 hp2'.2; have := hNT_le1 p2 hp2'.2; have := hNO_le3 p2 hp2'.2; omega
      obtain ⟨u1, hu1⟩ := card_eq_one.mp h1_card
      obtain ⟨u2, hu2⟩ := card_eq_one.mp h2_card
      have hu1_in : u1 ∈ NT p1 := hu1 ▸ mem_singleton_self u1
      have hu2_in : u2 ∈ NT p2 := hu2 ▸ mem_singleton_self u2
      have hu1Z : u1 ∈ Z := (mem_filter.mp hu1_in).1
      have hu2Z : u2 ∈ Z := (mem_filter.mp hu2_in).1
      have hu1_NO3 : u1 ∈ NO p3 := by
        rcases mem_union.mp ((hpartZ p3 hp3''.2).2 ▸ hu1Z) with h | h
        · exact (disjoint_left.mp (hNT_disj p1 hp1 p3 hp3''.2 hp3''.1.symm) hu1_in h).elim
        · exact h
      have hu2_NO3 : u2 ∈ NO p3 := by
        rcases mem_union.mp ((hpartZ p3 hp3''.2).2 ▸ hu2Z) with h | h
        · exact (disjoint_left.mp (hNT_disj p2 hp2'.2 p3 hp3''.2 hp3'.1.symm) hu2_in h).elim
        · exact h
      -- Now EVERY edge inside Z is colT, contradicting hmonoT (Z.card = 4 > 3)!
      have hZ_clT : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → f (b - a) = colT := by
        intro a ha b hb hab
        by_cases ha1 : a = u1
        · by_cases hb2 : b = u2
          · rw [ha1, hb2]; exact hNO_cl p3 hp3''.2 u1 hu1_NO3 u2 hu2_NO3 (ha1 ▸ hb2 ▸ hab)
          · have haNO2 : a ∈ NO p2 := by
              rcases mem_union.mp ((hpartZ p2 hp2'.2).2 ▸ ha) with h | h
              · rw [hu2, mem_singleton] at h; exact (disjoint_left.mp (hNT_disj p1 hp1 p2 hp2'.2 hp2'.1.symm) hu1_in (ha1 ▸ h ▸ hu2_in)).elim
              · exact h
            have hbNO2 : b ∈ NO p2 := by
              rcases mem_union.mp ((hpartZ p2 hp2'.2).2 ▸ hb) with h | h
              · rw [hu2, mem_singleton] at h; exact (hb2 h).elim
              · exact h
            exact hNO_cl p2 hp2'.2 a haNO2 b hbNO2 hab
        · by_cases hb1 : b = u1
          · by_cases ha2 : a = u2
            · rw [ha2, hb1]; exact hNO_cl p3 hp3''.2 u2 hu2_NO3 u1 hu1_NO3 (ha2 ▸ hb1 ▸ hab)
            · have haNO2 : a ∈ NO p2 := by
                rcases mem_union.mp ((hpartZ p2 hp2'.2).2 ▸ ha) with h | h
                · rw [hu2, mem_singleton] at h; exact (ha2 h).elim
                · exact h
              have hbNO2 : b ∈ NO p2 := by
                rcases mem_union.mp ((hpartZ p2 hp2'.2).2 ▸ hb) with h | h
                · rw [hu2, mem_singleton] at h; exact (disjoint_left.mp (hNT_disj p1 hp1 p2 hp2'.2 hp2'.1.symm) hu1_in (hb1 ▸ h ▸ hu2_in)).elim
                · exact h
              exact hNO_cl p2 hp2'.2 a haNO2 b hbNO2 hab
          · have haNO1 : a ∈ NO p1 := by
              rcases mem_union.mp ((hpartZ p1 hp1).2 ▸ ha) with h | h
              · rw [hu1, mem_singleton] at h; exact (ha1 h).elim
              · exact h
            have hbNO1 : b ∈ NO p1 := by
              rcases mem_union.mp ((hpartZ p1 hp1).2 ▸ hb) with h | h
              · rw [hu1, mem_singleton] at h; exact (hb1 h).elim
              · exact h
            exact hNO_cl p1 hp1 a haNO1 b hbNO1 hab
      have hZle3 := hmonoT Z hZ_clT
      omega
  rcases htri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · apply close_given_T colA colB P.col_ne hX hmonoA3 hmonoB3 no_tri_cross
    · intro a ha b hb hab
      simp only [T, mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
      · exact (hab rfl).elim
      · exact h1
      · exact h2
      · rw [show x0 - x1 = -(x1 - x0) by abel, P.symm _ (sub_ne_zero.mpr h01.symm)]; exact h1
      · exact (hab rfl).elim
      · exact h3
      · rw [show x0 - x2 = -(x2 - x0) by abel, P.symm _ (sub_ne_zero.mpr h02.symm)]; exact h2
      · rw [show x1 - x2 = -(x2 - x1) by abel, P.symm _ (sub_ne_zero.mpr h12.symm)]; exact h3
      · exact (hab rfl).elim
    · intro TA TB hTA hTB hd hu cA cB hb6
      exact affImg_no_opp6 P hcert hb6 hw_reach himgZ hTA hTB hd hu cA cB
  · apply close_given_T colB colA P.col_ne.symm (fun x hx y hy hxy => (hX x hx y hy hxy).symm)
      hmonoB3 hmonoA3 (fun u hu v hv p hp hpn huv hup hvp htr => no_tri_cross u hu v hv p hp hpn huv hup hvp htr.symm)
    · intro a ha b hb hab
      simp only [T, mem_insert, mem_singleton] at ha hb
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at hab ⊢
      · exact (hab rfl).elim
      · exact h1
      · exact h2
      · rw [show x0 - x1 = -(x1 - x0) by abel, P.symm _ (sub_ne_zero.mpr h01.symm)]; exact h1
      · exact (hab rfl).elim
      · exact h3
      · rw [show x0 - x2 = -(x2 - x0) by abel, P.symm _ (sub_ne_zero.mpr h02.symm)]; exact h2
      · rw [show x1 - x2 = -(x2 - x1) by abel, P.symm _ (sub_ne_zero.mpr h12.symm)]; exact h3
      · exact (hab rfl).elim
    · intro TA TB hTA hTB hd hu cB cA hb6
      exact affImg_no_opp6 P hcert hb6 hw_reach himgZ hTB hTA hd.symm (union_comm TA TB ▸ hu) cA cB

/-! ## Section 5: Unified 5-colour degree recursion & negation-parity contradiction (`cap < 546`) -/

private theorem clique5_handAdj {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {A : Finset (Fin 5)} {X : Finset (ZMod 546)}
    (hX : IsClique5 f col A X) (b : Fin 5 → Nat)
    (hdeg : ∀ x ∈ X, ∀ i ∈ A, (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ b i)
    {L : List (Fin 5)} (hL : ∀ i ∈ L, i ∈ A) :
    X.card ≤ handAdj (1 + ∑ i ∈ A, b i) (L.map b) := by
  unfold handAdj
  split_ifs with h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_map] at h
    obtain ⟨hodd, _, ⟨i₀, hi₀L, rfl⟩, hodd_b⟩ := h
    exact clique5_handshaking H hX b hdeg (hL i₀ hi₀L) hodd hodd_b
  · exact clique5_cover_step H hX b hdeg

private theorem getS3Cert_props (uid : Nat) :
    (getS3Cert uid).a ≠ (getS3Cert uid).b ∧ 6 ≤ (getS3Cert uid).bound := by
  match uid with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
  | _ + 11 => dsimp only [getS3Cert]; decide

private theorem degBSpec_ne (idx : Nat) :
    (degBSpec idx).2.1 ≠ (degBSpec idx).2.2.1 := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
  | 30 | 31 | 32 | 33 | 34 => decide
  | _ + 35 => dsimp only [degBSpec]; decide

private theorem lt3Spec_ne (idx : Nat) :
    let t := lt3Spec idx
    t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2.1 ∧ t.2.2.1 ≠ t.2.2.2.1 := by
  match idx with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 => decide
  | _ + 17 => dsimp only [lt3Spec]; decide

private theorem deg_basic_of_cert {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {a b : Fin 5} (hab : a ≠ b)
    (hd : 0 < specDegBasic pid a b)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col {a, b} X) {x : ZMod 546} :
    (X.filter fun y => y ≠ x ∧ f (y - x) = col a).card ≤ specDegBasic pid a b := by
  have hXab : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → f (v - u) = col a ∨ f (v - u) = col b := by
    intro u hu v hv huv
    obtain ⟨j, hj, hfj⟩ := hX u hu v hv huv
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Or.inl hfj
    · exact Or.inr hfj
  have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert_degB_transfer
    pid (by simp [all8])) a (by simp [all5])) b (by simp [all5])
  have hd0 : (specDegBasic pid a b == 0) = false := beq_false_of_ne (by omega)
  simp only [hd0, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htr
  rcases htr with ⟨hemp, hmono⟩ | htgt
  · have hP := pairHyp_of_graphHyp5 H hab
    have hchk : checkDegBasic pid a b (specDegBasic pid a b) = true := by
      unfold checkDegBasic
      simp only [hd0, Bool.false_eq_true, ↓reduceIte, hemp, decide_eq_true_eq]
      exact hmono
    exact deg_basic_bound hP hd hchk hXab
  · cases hdt : degBTarget pid a b with
    | none => rw [hdt] at htgt; exact Bool.noConfusion htgt
    | some pair =>
      rcases pair with ⟨b', idx⟩
      rw [hdt] at htgt
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htgt
      have hmt := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert_degB_target_match
        pid (by simp [all8])) a (by simp [all5])) b (by simp [all5])
      rw [hdt] at hmt
      simp only [Bool.and_eq_true, beq_iff_eq] at hmt
      have hchk0 := cert_degB_by_idx idx
      dsimp only at hchk0 hmt
      rcases hmt with ⟨⟨⟨he1, he2⟩, he3⟩, he4⟩
      have hne' : a ≠ b' := by
        have h := degBSpec_ne idx
        rw [he2, he3] at h; exact h
      have hchk : checkDegBasic pid a b' (specDegBasic pid a b) = true := by
        rw [← htgt.2, ← he4, ← he3, ← he2, ← he1]; exact hchk0
      have hP' := pairHyp_transfer (pairHyp_of_graphHyp5 H hab) hne' htgt.1
      exact deg_basic_bound hP' hd hchk hXab

private theorem specB2_symm (pid : Fin 8) {a b : Fin 5} (hab : a ≠ b) :
    specB2 pid a b = specB2 pid b a := by
  rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
  · exact (cert_b2_sound pid a b hlt).1
  · exact (cert_b2_sound pid b a hgt).1.symm

private theorem B_pair5 {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {a b : Fin 5} (hab : a ≠ b)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col {a, b} X) :
    X.card ≤ specB2 pid a b := by
  have main : ∀ (a b : Fin 5), a.val < b.val → ∀ (X : Finset (ZMod 546)),
      IsClique5 f col {a, b} X → X.card ≤ specB2 pid a b := by
    intro a b hlt X hX
    have hab : a ≠ b := fun h => by rw [h] at hlt; omega
    have hXab : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → f (v - u) = col a ∨ f (v - u) = col b := by
      intro u hu v hv huv
      obtain ⟨j, hj, hfj⟩ := hX u hu v hv huv
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Or.inl hfj
      · exact Or.inr hfj
    have hsound := (cert_b2_sound pid a b hlt).2
    rcases hsound with hs3 | ⟨heA, heB, h5⟩ | ⟨hda, hdb, hadj⟩
    · cases hsu : s3UidOf pid a b with
      | none => rw [hsu] at hs3; simp at hs3
      | some uid =>
        have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert_s3_transfer
          pid (by simp [all8])) a (by simp [all5])) b (by simp [all5])
        have hnotlt : (!decide (a.val < b.val)) = false := by simp [hlt]
        rw [hnotlt, hsu] at htr
        simp only [Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at htr
        have hpr := getS3Cert_props uid
        have hP' := pairHyp_transfer (pairHyp_of_graphHyp5 H hab) hpr.1 htr.1
        have hbd := stage3_pair_bound hP' (cert_s3_all uid) hpr.2 hXab
        exact hbd.trans htr.2
    · have hle5 : X.card ≤ 5 := by
        by_contra h6; push Not at h6
        obtain ⟨x0, hx0, x1, hx1, x2, hx2, h01, h02, h12, htri⟩ := exists_mono_tri_of_card_ge_6 hXab h6
        have hmono := pairHyp_mono_bound (pairHyp_of_graphHyp5 H hab)
        have hTcard : ({x0, x1, x2} : Finset (ZMod 546)).card = 3 := by
          rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
        rcases htri with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · have hle2 : ({x0, x1, x2} : Finset (ZMod 546)).card ≤ specMono pid a := by
            apply hmono.1; intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv ⊢
            · exact (huv rfl).elim
            · exact h1
            · exact h2
            · rw [show x0 - x1 = -(x1 - x0) by abel, H.symm _ (sub_ne_zero.mpr h01.symm)]; exact h1
            · exact (huv rfl).elim
            · exact h3
            · rw [show x0 - x2 = -(x2 - x0) by abel, H.symm _ (sub_ne_zero.mpr h02.symm)]; exact h2
            · rw [show x1 - x2 = -(x2 - x1) by abel, H.symm _ (sub_ne_zero.mpr h12.symm)]; exact h3
            · exact (huv rfl).elim
          simp [specMono, heA] at hle2; omega
        · have hle2 : ({x0, x1, x2} : Finset (ZMod 546)).card ≤ specMono pid b := by
            apply hmono.2; intro u hu v hv huv
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv ⊢
            · exact (huv rfl).elim
            · exact h1
            · exact h2
            · rw [show x0 - x1 = -(x1 - x0) by abel, H.symm _ (sub_ne_zero.mpr h01.symm)]; exact h1
            · exact (huv rfl).elim
            · exact h3
            · rw [show x0 - x2 = -(x2 - x0) by abel, H.symm _ (sub_ne_zero.mpr h02.symm)]; exact h2
            · rw [show x1 - x2 = -(x2 - x1) by abel, H.symm _ (sub_ne_zero.mpr h12.symm)]; exact h3
            · exact (huv rfl).elim
          simp [specMono, heB] at hle2; omega
      exact hle5.trans h5
    · let bf : Fin 5 → Nat := fun i => if i = a then specDegBasic pid a b else specDegBasic pid b a
      have hdeg : ∀ x ∈ X, ∀ i ∈ ({a, b} : Finset (Fin 5)),
          (X.filter fun y => y ≠ x ∧ f (y - x) = col i).card ≤ bf i := by
        intro x _ i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with hi | hi
        · rw [hi]; simp only [bf, ↓reduceIte]; exact deg_basic_of_cert H hab hda hX
        · rw [hi]; simp only [bf, hab.symm, ↓reduceIte]
          have hX' : IsClique5 f col {b, a} X := by rwa [pair_comm]
          exact deg_basic_of_cert H hab.symm hdb hX'
      have hsum : ∑ i ∈ ({a, b} : Finset (Fin 5)), bf i = specDegBasic pid a b + specDegBasic pid b a := by
        rw [sum_pair hab]; simp [bf, hab.symm]
      have hbd := clique5_handAdj H hX bf hdeg (L := [a, b]) (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> simp)
      rw [hsum] at hbd
      have hlist : [a, b].map bf = [specDegBasic pid a b, specDegBasic pid b a] := by simp [bf, hab.symm]
      rw [hlist] at hbd
      have hadj_eq : handAdj (1 + (specDegBasic pid a b + specDegBasic pid b a)) [specDegBasic pid a b, specDegBasic pid b a] =
          if (1 + specDegBasic pid a b + specDegBasic pid b a) % 2 == 1 &&
             (specDegBasic pid a b % 2 == 1 || specDegBasic pid b a % 2 == 1)
          then 1 + specDegBasic pid a b + specDegBasic pid b a - 1
          else 1 + specDegBasic pid a b + specDegBasic pid b a := by
        unfold handAdj; simp [Nat.add_assoc]
      rw [hadj_eq] at hbd
      exact hbd.trans hadj
  rcases lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
  · exact main a b hlt X hX
  · rw [specB2_symm pid hab]
    exact main b a hgt X (by rwa [pair_comm])

private theorem sameTripleProblem_swap {pid : Fin 8} {i u v a' b' : Fin 5}
    (_hiu : i ≠ u) (_hiv : i ≠ v) (huv : u ≠ v)
    (_hia' : i ≠ a') (_hib' : i ≠ b') (hab' : a' ≠ b')
    (hsame : sameTripleProblem pid i u v b' a' = true) :
    sameTripleProblem pid i v u a' b' = true := by
  simp only [sameTripleProblem, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hsame ⊢
  refine ⟨fun x hx y hy => ?_, fun d hd => ?_⟩
  · have h := hsame.1 x hx y hy
    exact ⟨h.2, h.1⟩
  · have h := hsame.2 d hd
    cases hfc : specForced pid d with
    | none => simp
    | some c =>
      rw [hfc] at h
      dsimp only at h ⊢
      split_ifs at h ⊢ <;> simp_all [_hiu.symm, _hiv.symm, huv.symm, _hia'.symm, _hib'.symm, hab'.symm]

private theorem deg_triple5 {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {u v w : Fin 5} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col {u, v, w} X) {x : ZMod 546} :
    (X.filter fun y => y ≠ x ∧ f (y - x) = col u).card ≤ specB2 pid v w + specLT3 pid u v w := by
  have htr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert_lt3_transfer
    pid (by simp [all8])) u (by simp [all5])) v (by simp [all5])) w (by simp [all5])
  have h1 : (u == v) = false := beq_false_of_ne huv
  have h2 : (u == w) = false := beq_false_of_ne huw
  have h3 : (v == w) = false := beq_false_of_ne hvw
  simp only [h1, h2, h3, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at htr
  rcases htr with hvc | htgt
  · have hnb := nbr_cover_card_le H hX (x := x) (i := u) (m := specB2 pid v w) fun Y hY => by
      have her : ({u, v, w} : Finset (Fin 5)).erase u = {v, w} := by
        ext z; simp only [mem_erase, mem_insert, mem_singleton]; constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩
          · exact (hne rfl).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨huv.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨huw.symm, Or.inr (Or.inr rfl)⟩
      rw [her] at hY; exact B_pair5 H hvw hY
    omega
  · cases hlt : lt3Target pid u v w with
    | none => rw [hlt] at htgt; exact Bool.noConfusion htgt
    | some tup =>
      rcases tup with ⟨a', b', idx⟩
      rw [hlt] at htgt
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at htgt
      have hmt := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cert_lt3_target_match
        pid (by simp [all8])) u (by simp [all5])) v (by simp [all5])) w (by simp [all5])
      rw [hlt] at hmt
      simp only [Bool.and_eq_true, beq_iff_eq] at hmt
      have hchk0 := cert_lt3_by_idx idx
      dsimp only at hchk0 hmt
      rcases hmt with ⟨⟨⟨⟨he1, he2⟩, he3⟩, he4⟩, he5⟩
      have hne' := lt3Spec_ne idx
      dsimp only at hne'
      rw [he2, he3, he4] at hne'
      have hchk : checkLocalTau pid u a' b' (specLT3 pid u v w) = true := by
        rw [← htgt.2, ← he5, ← he4, ← he3, ← he2, ← he1]; exact hchk0
      rcases htgt.1 with hsame | hswap
      · exact local_tau_bound H huv huw hvw hne'.1 hne'.2.1 hne'.2.2 hsame hchk
          (fun Y hY => B_pair5 H hvw hY) hX
      · have hsame' := sameTripleProblem_swap huv huw hvw hne'.1 hne'.2.1 hne'.2.2 hswap
        have hX' : IsClique5 f col {u, w, v} X := by
          have heq : ({u, w, v} : Finset (Fin 5)) = {u, v, w} := by ext z; simp; tauto
          rwa [heq]
        exact local_tau_bound H huw huv hvw.symm hne'.1 hne'.2.1 hne'.2.2 hsame' hchk
          (cap_ab := specB2 pid v w)
          (fun Y hY => by rw [specB2_symm pid hvw]; exact B_pair5 H hvw.symm hY) hX' (x := x)

private theorem B_triple5 {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {i j k : Fin 5} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col {i, j, k} X) :
    X.card ≤ specB3 pid i j k := by
  let di := specB2 pid j k + specLT3 pid i j k
  let dj := specB2 pid i k + specLT3 pid j i k
  let dk := specB2 pid i j + specLT3 pid k i j
  let bf : Fin 5 → Nat := fun c => if c = i then di else if c = j then dj else dk
  have hdeg : ∀ x ∈ X, ∀ c ∈ ({i, j, k} : Finset (Fin 5)),
      (X.filter fun y => y ≠ x ∧ f (y - x) = col c).card ≤ bf c := by
    intro x _ c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with hc | hc | hc
    · rw [hc]; simp only [bf, ↓reduceIte]; exact deg_triple5 H hij hik hjk hX
    · rw [hc]; simp only [bf, hij.symm, ↓reduceIte]
      have hX' : IsClique5 f col {j, i, k} X := by
        have heq : ({j, i, k} : Finset (Fin 5)) = {i, j, k} := by ext z; simp; tauto
        rwa [heq]
      exact deg_triple5 H hij.symm hjk hik hX'
    · rw [hc]; simp only [bf, hik.symm, hjk.symm, ↓reduceIte]
      have hX' : IsClique5 f col {k, i, j} X := by
        have heq : ({k, i, j} : Finset (Fin 5)) = {i, j, k} := by ext z; simp; tauto
        rwa [heq]
      exact deg_triple5 H hik.symm hjk.symm hij hX'
  have hsum : ∑ c ∈ ({i, j, k} : Finset (Fin 5)), bf c = di + dj + dk := by
    rw [sum_insert (by simp [hij, hik]), sum_pair hjk]
    simp [bf, hij.symm, hik.symm, hjk.symm, Nat.add_assoc]
  have hbd := clique5_handAdj H hX bf hdeg (L := [i, j, k]) (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl <;> simp)
  rw [hsum] at hbd
  have hlist : [i, j, k].map bf = [di, dj, dk] := by simp [bf, hij.symm, hik.symm, hjk.symm]
  rw [hlist] at hbd
  simpa [specB3, di, dj, dk, Nat.add_assoc] using hbd

private theorem B_quad4_explicit {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) {c0 c1 c2 c3 : Fin 5}
    (h01 : c0 ≠ c1) (h02 : c0 ≠ c2) (h03 : c0 ≠ c3) (h12 : c1 ≠ c2) (h13 : c1 ≠ c3) (h23 : c2 ≠ c3)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col {c0, c1, c2, c3} X) :
    let d0 := specB3 pid c1 c2 c3 + (specVC42 pid c0).length
    let d1 := specB3 pid c0 c2 c3 + (specVC42 pid c1).length
    let d2 := specB3 pid c0 c1 c3 + (specVC42 pid c2).length
    let d3 := specB3 pid c0 c1 c2 + (specVC42 pid c3).length
    X.card ≤ handAdj (1 + d0 + d1 + d2 + d3) [d0, d1, d2, d3] := by
  intro d0 d1 d2 d3
  let bf : Fin 5 → Nat := fun c => if c = c0 then d0 else if c = c1 then d1 else if c = c2 then d2 else d3
  have hdeg : ∀ x ∈ X, ∀ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)),
      (X.filter fun y => y ≠ x ∧ f (y - x) = col c).card ≤ bf c := by
    intro x _ c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with hc | hc | hc | hc
    · rw [hc]; simp only [bf, ↓reduceIte]
      exact nbr_cover_card_le H hX fun Y hY => by
        have her : ({c0, c1, c2, c3} : Finset (Fin 5)).erase c0 = {c1, c2, c3} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
        rw [her] at hY; exact B_triple5 H h12 h13 h23 hY
    · rw [hc]; simp only [bf, h01.symm, ↓reduceIte]
      exact nbr_cover_card_le H hX fun Y hY => by
        have her : ({c0, c1, c2, c3} : Finset (Fin 5)).erase c1 = {c0, c2, c3} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
        rw [her] at hY; exact B_triple5 H h02 h03 h23 hY
    · rw [hc]; simp only [bf, h02.symm, h12.symm, ↓reduceIte]
      exact nbr_cover_card_le H hX fun Y hY => by
        have her : ({c0, c1, c2, c3} : Finset (Fin 5)).erase c2 = {c0, c1, c3} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
        rw [her] at hY; exact B_triple5 H h01 h03 h13 hY
    · rw [hc]; simp only [bf, h03.symm, h13.symm, h23.symm, ↓reduceIte]
      exact nbr_cover_card_le H hX fun Y hY => by
        have her : ({c0, c1, c2, c3} : Finset (Fin 5)).erase c3 = {c0, c1, c2} := by
          ext z; simp only [mem_erase, mem_insert, mem_singleton]; grind
        rw [her] at hY; exact B_triple5 H h01 h02 h12 hY
  have hsum : ∑ c ∈ ({c0, c1, c2, c3} : Finset (Fin 5)), bf c = d0 + d1 + d2 + d3 := by
    rw [sum_insert (by simp [h01, h02, h03]), sum_insert (by simp [h12, h13]), sum_pair h23]
    simp [bf, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, Nat.add_assoc]
  have hbd := clique5_handAdj H hX bf hdeg (L := [c0, c1, c2, c3]) (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> simp)
  rw [hsum] at hbd
  have hlist : [c0, c1, c2, c3].map bf = [d0, d1, d2, d3] := by
    simp [bf, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  rw [hlist] at hbd
  simpa [Nat.add_assoc] using hbd

private theorem B_quad5 {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) (skip : Fin 5)
    {X : Finset (ZMod 546)} (hX : IsClique5 f col (univ.erase skip) X) :
    X.card ≤ specB4 pid skip := by
  fin_cases skip <;> dsimp only at hX ⊢
  · have her : (univ : Finset (Fin 5)).erase ⟨0, by decide⟩ = {1, 2, 3, 4} := by decide
    rw [her] at hX
    exact B_quad4_explicit H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX
  · have her : (univ : Finset (Fin 5)).erase ⟨1, by decide⟩ = {0, 2, 3, 4} := by decide
    rw [her] at hX
    exact B_quad4_explicit H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX
  · have her : (univ : Finset (Fin 5)).erase ⟨2, by decide⟩ = {0, 1, 3, 4} := by decide
    rw [her] at hX
    exact B_quad4_explicit H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX
  · have her : (univ : Finset (Fin 5)).erase ⟨3, by decide⟩ = {0, 1, 2, 4} := by decide
    rw [her] at hX
    exact B_quad4_explicit H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX
  · have her : (univ : Finset (Fin 5)).erase ⟨4, by decide⟩ = {0, 1, 2, 3} := by decide
    rw [her] at hX
    exact B_quad4_explicit H (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX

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

private theorem cap546_eq (pid : Fin 8) :
    specCap546 pid =
      1 + ((specDeg5 pid 0 - specDeg5 pid 0 % 2) +
           (specDeg5 pid 1 - specDeg5 pid 1 % 2) +
           (specDeg5 pid 2 - specDeg5 pid 2 % 2) +
           (specDeg5 pid 3 - specDeg5 pid 3 % 2) +
           (specDeg5 pid 4 - specDeg5 pid 4 % 2)) +
      if specDeg5 pid 0 % 2 = 1 ∨ specDeg5 pid 1 % 2 = 1 ∨
         specDeg5 pid 2 % 2 = 1 ∨ specDeg5 pid 3 % 2 = 1 ∨
         specDeg5 pid 4 % 2 = 1 then 1 else 0 := by
  fin_cases pid <;> decide

private theorem graphHyp5_contradiction (pid : Fin 8) {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (H : GraphHyp5 pid f col) : False := by
  classical
  have hUcl : IsClique5 f col univ univ := fun x _ y _ hxy => by
    obtain ⟨i, hi⟩ := H.cover5 (y - x) (sub_ne_zero.mpr hxy.symm)
    exact ⟨i, mem_univ i, hi⟩
  let D (i : Fin 5) : Finset (ZMod 546) := (univ : Finset (ZMod 546)).filter fun y => y ≠ 0 ∧ f y = col i
  have hD_le : ∀ i : Fin 5, (D i).card ≤ specDeg5 pid i := fun i => by
    have h := nbr_cover_card_le H hUcl (x := 0) (i := i) (m := specB4 pid i) (fun Y hY => B_quad5 H i hY)
    simpa [D, specDeg5] using h
  have hD_even : ∀ i : Fin 5, f 273 ≠ col i → (D i).card % 2 = 0 := by
    intro i h273
    apply card_even_of_neg_inv (by simp [D]) (by simp [D, h273])
    intro x hx; have hx' := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr hx'.2.1, ?_⟩
    rw [H.symm _ hx'.2.1]; exact hx'.2.2
  have hD_par : ∀ i : Fin 5,
      (D i).card ≤ (specDeg5 pid i - specDeg5 pid i % 2) +
        if f 273 = col i ∧ specDeg5 pid i % 2 = 1 then 1 else 0 := by
    intro i
    have hle := hD_le i
    split_ifs with h
    · omega
    · by_cases h273 : f 273 = col i
      · have hev : specDeg5 pid i % 2 = 0 := by omega
        omega
      · have hce := hD_even i h273
        omega
  have hsum545 : ∑ i : Fin 5, (D i).card = 545 := by
    have hpart : ((univ : Finset (ZMod 546)).erase 0).card = ∑ i : Fin 5, (D i).card := by
      rw [← card_biUnion]
      · apply congrArg Finset.card
        ext y; simp only [mem_biUnion, mem_filter, mem_erase, mem_univ, true_and, and_true, D]
        constructor
        · intro hy0; obtain ⟨i, hi⟩ := H.cover5 y hy0; exact ⟨i, hy0, hi⟩
        · rintro ⟨_, hy0, _⟩; exact hy0
      · intro i _ j _ hne
        exact disjoint_left.mpr fun y h1 h2 =>
          hne (H.col_inj ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))
    have hcard : ((univ : Finset (ZMod 546)).erase 0).card = 545 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  have hlt546 : specCap546 pid < 546 := cert_all_caps_lt_546 pid
  rw [cap546_eq pid] at hlt546
  have h0 := hD_par 0; have h1 := hD_par 1; have h2 := hD_par 2; have h3 := hD_par 3; have h4 := hD_par 4
  rw [Fin.sum_univ_five] at hsum545
  have huniq : ∀ i j : Fin 5, i ≠ j → ¬ (f 273 = col i ∧ f 273 = col j) :=
    fun i j hij ⟨hi, hj⟩ => hij (H.col_inj (hi.symm.trans hj))
  by_cases c0 : f 273 = col 0 ∧ specDeg5 pid 0 % 2 = 1
  · have n1 : ¬ (f 273 = col 1 ∧ specDeg5 pid 1 % 2 = 1) := fun h => huniq 0 1 (by decide) ⟨c0.1, h.1⟩
    have n2 : ¬ (f 273 = col 2 ∧ specDeg5 pid 2 % 2 = 1) := fun h => huniq 0 2 (by decide) ⟨c0.1, h.1⟩
    have n3 : ¬ (f 273 = col 3 ∧ specDeg5 pid 3 % 2 = 1) := fun h => huniq 0 3 (by decide) ⟨c0.1, h.1⟩
    have n4 : ¬ (f 273 = col 4 ∧ specDeg5 pid 4 % 2 = 1) := fun h => huniq 0 4 (by decide) ⟨c0.1, h.1⟩
    simp only [c0, and_self, ↓reduceIte] at h0; simp only [n1, ↓reduceIte] at h1; simp only [n2, ↓reduceIte] at h2
    simp only [n3, ↓reduceIte] at h3; simp only [n4, ↓reduceIte] at h4
    simp only [Or.inl c0.2, ↓reduceIte] at hlt546; omega
  · by_cases c1 : f 273 = col 1 ∧ specDeg5 pid 1 % 2 = 1
    · have n2 : ¬ (f 273 = col 2 ∧ specDeg5 pid 2 % 2 = 1) := fun h => huniq 1 2 (by decide) ⟨c1.1, h.1⟩
      have n3 : ¬ (f 273 = col 3 ∧ specDeg5 pid 3 % 2 = 1) := fun h => huniq 1 3 (by decide) ⟨c1.1, h.1⟩
      have n4 : ¬ (f 273 = col 4 ∧ specDeg5 pid 4 % 2 = 1) := fun h => huniq 1 4 (by decide) ⟨c1.1, h.1⟩
      simp only [c0, ↓reduceIte] at h0; simp only [c1, and_self, ↓reduceIte] at h1; simp only [n2, ↓reduceIte] at h2
      simp only [n3, ↓reduceIte] at h3; simp only [n4, ↓reduceIte] at h4
      simp only [Or.inr (Or.inl c1.2), ↓reduceIte] at hlt546; omega
    · by_cases c2 : f 273 = col 2 ∧ specDeg5 pid 2 % 2 = 1
      · have n3 : ¬ (f 273 = col 3 ∧ specDeg5 pid 3 % 2 = 1) := fun h => huniq 2 3 (by decide) ⟨c2.1, h.1⟩
        have n4 : ¬ (f 273 = col 4 ∧ specDeg5 pid 4 % 2 = 1) := fun h => huniq 2 4 (by decide) ⟨c2.1, h.1⟩
        simp only [c0, ↓reduceIte] at h0; simp only [c1, ↓reduceIte] at h1; simp only [c2, and_self, ↓reduceIte] at h2
        simp only [n3, ↓reduceIte] at h3; simp only [n4, ↓reduceIte] at h4
        simp only [Or.inr (Or.inr (Or.inl c2.2)), ↓reduceIte] at hlt546; omega
      · by_cases c3 : f 273 = col 3 ∧ specDeg5 pid 3 % 2 = 1
        · have n4 : ¬ (f 273 = col 4 ∧ specDeg5 pid 4 % 2 = 1) := fun h => huniq 3 4 (by decide) ⟨c3.1, h.1⟩
          simp only [c0, ↓reduceIte] at h0; simp only [c1, ↓reduceIte] at h1; simp only [c2, ↓reduceIte] at h2
          simp only [c3, and_self, ↓reduceIte] at h3; simp only [n4, ↓reduceIte] at h4
          simp only [Or.inr (Or.inr (Or.inr (Or.inl c3.2))), ↓reduceIte] at hlt546; omega
        · by_cases c4 : f 273 = col 4 ∧ specDeg5 pid 4 % 2 = 1
          · simp only [c0, ↓reduceIte] at h0; simp only [c1, ↓reduceIte] at h1; simp only [c2, ↓reduceIte] at h2
            simp only [c3, ↓reduceIte] at h3; simp only [c4, and_self, ↓reduceIte] at h4
            simp only [Or.inr (Or.inr (Or.inr (Or.inr c4.2))), ↓reduceIte] at hlt546; omega
          · simp only [c0, ↓reduceIte] at h0; simp only [c1, ↓reduceIte] at h1; simp only [c2, ↓reduceIte] at h2
            simp only [c3, ↓reduceIte] at h3; simp only [c4, ↓reduceIte] at h4
            split_ifs at hlt546 <;> omega

/-! ## Section 6: Projected graph, `x ↦ 29 * x` automorphism, all 11 partitions, and `no_otherSignatures` -/

private def proj (c : Nat → Fin 6) (x : ZMod 546) : Fin 6 :=
  c (selected (n := 546) c (rep 546 x.val))

private theorem rep_eq_rep546 (x : ZMod 546) : rep 546 x.val = rep546 x.val := by
  have hx := x.val_lt
  unfold rep rep546
  rw [Nat.mod_eq_of_lt hx]

private theorem proj_neg (c : Nat → Fin 6) {x : ZMod 546} (hx : x ≠ 0) :
    proj c (-x) = proj c x := by
  have hxpos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hx)
  have hxlt : x.val < 546 := x.val_lt
  have hnv : (-x).val = 546 - x.val := by rw [ZMod.neg_val]; simp [hx]
  unfold proj rep
  rw [hnv]; congr 2; omega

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
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ otherSupport)
    {r : Nat} (hr : r ∈ labels) (hrD : r ∉ otherSupport) :
    ∀ x : ZMod 546, rep546 x.val = r → proj c x = c r := by
  intro x hrx
  have hm := matched_outside hD hr hrD
  unfold proj
  rw [rep_eq_rep546, hrx]
  exact selected_of_matched hm

private theorem mono_two_in_support {c : Nat → Fin 6} (hc : Proper 546 c)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ otherSupport)
    {u v : ZMod 546} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v)
    (h1 : proj c u = proj c (v - u)) (h2 : proj c u = proj c v) :
    (rep546 u.val ∈ otherSupport ∧ rep546 (v - u).val ∈ otherSupport) ∨
    (rep546 u.val ∈ otherSupport ∧ rep546 v.val ∈ otherSupport) ∨
    (rep546 (v - u).val ∈ otherSupport ∧ rep546 v.val ∈ otherSupport) := by
  have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have ha : 0 < u.val ∧ u.val < 546 := ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hu0), u.val_lt⟩
  have hb : 0 < (v - u).val ∧ (v - u).val < 546 := ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hvu0), (v - u).val_lt⟩
  have hz : 0 < v.val ∧ v.val < 546 := ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hv0), v.val_lt⟩
  have hsum : (u.val + (v - u).val) % 546 = v.val := by
    rw [← ZMod.val_add, show u + (v - u) = v by abel]
  have va := proj_available hc hu0
  have vb := proj_available hc hvu0
  have vz := proj_available hc hv0
  rw [← h1] at vb; rw [← h2] at vz
  have intact : ∀ w : ZMod 546, w ≠ 0 → rep546 w.val ∉ otherSupport →
      c w.val = c (546 - w.val) := by
    intro w hw hnot
    by_contra hmix
    have hwpos : 0 < w.val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hw)
    have hwlt : w.val < 546 := w.val_lt
    have hrb := rep_bounds hwpos hwlt
    have hlab : rep 546 w.val ∈ labels := mem_labels.mpr ⟨hrb.1, by unfold rep; omega⟩
    have hin := hD _ hlab ((mixed_rep hwlt).mpr hmix)
    rw [rep_eq_rep546] at hin
    exact hnot hin
  by_contra hnone
  apply no_lifted hc ha hb hz hsum va vb vz
  by_cases hA : rep546 u.val ∈ otherSupport
  · have hB : rep546 (v - u).val ∉ otherSupport := fun h => hnone (Or.inl ⟨hA, h⟩)
    have hC : rep546 v.val ∉ otherSupport := fun h => hnone (Or.inr (Or.inl ⟨hA, h⟩))
    exact Or.inr (Or.inr ⟨intact _ hvu0 hB, intact _ hv0 hC⟩)
  · by_cases hB : rep546 (v - u).val ∈ otherSupport
    · have hC : rep546 v.val ∉ otherSupport := fun h => hnone (Or.inr (Or.inr ⟨hB, h⟩))
      exact Or.inr (Or.inl ⟨intact _ hu0 hA, intact _ hv0 hC⟩)
    · exact Or.inl ⟨intact _ hu0 hA, intact _ hvu0 hB⟩

private theorem mul29_inv : (29 : ZMod 546) * 113 = 1 := by decide

private theorem mul29_preserves_supp :
    ∀ x : ZMod 546, rep546 (29 * x).val ∈ otherSupport → rep546 x.val ∈ otherSupport := by
  intro x hx
  have hx' : x = 113 * (29 * x) := by
    calc x = 1 * x := (one_mul x).symm
      _ = (29 * 113) * x := by rw [mul29_inv]
      _ = 113 * (29 * x) := by ring
  have hmem : (29 * x) = 26 ∨ (29 * x) = 520 ∨ (29 * x) = 182 ∨ (29 * x) = 364 ∨
              (29 * x) = 195 ∨ (29 * x) = 351 ∨ (29 * x) = 208 ∨ (29 * x) = 338 := by
    simp only [otherSupport, List.mem_cons, List.not_mem_nil, or_false] at hx
    have hlt := (29 * x).val_lt
    unfold rep546 at hx; rw [Nat.mod_eq_of_lt hlt] at hx
    have hval : (29 * x).val = 26 ∨ (29 * x).val = 520 ∨ (29 * x).val = 182 ∨ (29 * x).val = 364 ∨
                (29 * x).val = 195 ∨ (29 * x).val = 351 ∨ (29 * x).val = 208 ∨ (29 * x).val = 338 := by omega
    rcases hval with h | h | h | h | h | h | h | h
    · exact Or.inl (ZMod.val_injective 546 h)
    · exact Or.inr (Or.inl (ZMod.val_injective 546 h))
    · exact Or.inr (Or.inr (Or.inl (ZMod.val_injective 546 h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (ZMod.val_injective 546 h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ZMod.val_injective 546 h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ZMod.val_injective 546 h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ZMod.val_injective 546 h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ZMod.val_injective 546 h)))))))
  rw [hx']
  rcases hmem with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem rep546_eq_iff_val (x : ZMod 546) {r : Nat} (hr : r ≤ 273) :
    rep546 x.val = r ↔ x.val = r ∨ x.val = 546 - r := by
  have hx := x.val_lt
  unfold rep546
  rw [Nat.mod_eq_of_lt hx]
  omega

private theorem mem_specSignedD_of_rep546 (pid : Fin 8) (i : Fin 5) (x : ZMod 546)
    (h : rep546 x.val ∈ specDLabels pid i) : x.val ∈ specSignedD pid i := by
  have hle : ∀ r ∈ specDLabels pid i, r ≤ 273 := by
    have hall : ∀ p : Fin 8, ∀ j : Fin 5, ∀ r ∈ specDLabels p j, r ≤ 273 := by decide
    exact hall pid i
  unfold specSignedD
  rw [List.mem_flatMap]
  refine ⟨rep546 x.val, h, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact (rep546_eq_iff_val x (hle _ h)).mp rfl

private theorem forced_of_seven {pid : Fin 8} {f : ZMod 546 → Fin 6} {col : Fin 5 → Fin 6}
    (hsym : ∀ x ≠ 0, f (-x) = f x) {k1 k2 k3 ke : Fin 5}
    (h1 : f 26 = col k1 ∧ f 52 = col k1)
    (h2 : f 195 = col k2 ∧ f 156 = col k2)
    (h3 : f 208 = col k3 ∧ f 130 = col k3)
    (he : f 182 = col ke)
    (hspec : ∀ d : Fin 42, specForced pid d =
      match d.val with
      | 2 | 4 | 38 | 40 => some k1
      | 12 | 15 | 27 | 30 => some k2
      | 10 | 16 | 26 | 32 => some k3
      | 14 | 28 => some ke
      | _ => none) :
    ∀ d : Fin 42, ∀ i : Fin 5, specForced pid d = some i → f (z13 d) = col i := by
  intro d i h
  rw [hspec d] at h
  rcases d with ⟨v, hv⟩
  dsimp only at h ⊢
  match v, hv with
  | 2, _ => cases h; exact h1.1
  | 4, _ => cases h; exact h1.2
  | 10, _ => cases h; exact h3.2
  | 12, _ => cases h; exact h2.2
  | 14, _ => cases h; exact he
  | 15, _ => cases h; exact h2.1
  | 16, _ => cases h; exact h3.1
  | 26, _ =>
    cases h
    have hn : z13 ⟨26, by decide⟩ = -(208 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact h3.1
  | 27, _ =>
    cases h
    have hn : z13 ⟨27, by decide⟩ = -(195 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact h2.1
  | 28, _ =>
    cases h
    have hn : z13 ⟨28, by decide⟩ = -(182 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact he
  | 30, _ =>
    cases h
    have hn : z13 ⟨30, by decide⟩ = -(156 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact h2.2
  | 32, _ =>
    cases h
    have hn : z13 ⟨32, by decide⟩ = -(130 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact h3.2
  | 38, _ =>
    cases h
    have hn : z13 ⟨38, by decide⟩ = -(52 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact h1.2
  | 40, _ =>
    cases h
    have hn : z13 ⟨40, by decide⟩ = -(26 : ZMod 546) := by decide
    rw [hn, hsym _ (by decide)]; exact h1.1
  | 0, _ | 1, _ | 3, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 11, _ | 13, _ | 17, _ | 18, _
  | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 29, _ | 31, _ | 33, _ | 34, _
  | 35, _ | 36, _ | 37, _ | 39, _ | 41, _ => simp at h

private theorem run_partition {c : Nat → Fin 6} (hc : Proper 546 c)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ otherSupport)
    (pid : Fin 8) (m minv : ZMod 546) (hminv : m * minv = 1)
    (hmsupp : ∀ x : ZMod 546, rep546 (m * x).val ∈ otherSupport → rep546 x.val ∈ otherSupport)
    (col : Fin 5 → Fin 6) (hcol_inj : Function.Injective col) (hcol_neL : ∀ i, col i ≠ c 546)
    (k1 k2 k3 ke : Fin 5)
    (h1 : proj c (m * 26) = col k1 ∧ proj c (m * 52) = col k1)
    (h2 : proj c (m * 195) = col k2 ∧ proj c (m * 156) = col k2)
    (h3 : proj c (m * 208) = col k3 ∧ proj c (m * 130) = col k3)
    (he : proj c (m * 182) = col ke)
    (hspec : ∀ d : Fin 42, specForced pid d =
      match d.val with
      | 2 | 4 | 38 | 40 => some k1
      | 12 | 15 | 27 | 30 => some k2
      | 10 | 16 | 26 | 32 => some k3
      | 14 | 28 => some ke
      | _ => none)
    (hdlab_spec : 26 ∈ specDLabels pid k1 ∧ 195 ∈ specDLabels pid k2 ∧
                  208 ∈ specDLabels pid k3 ∧ 182 ∈ specDLabels pid ke)
    (hforbid : ∀ (i : Fin 5) (r : Nat), r ∈ specForbid pid i →
      ∀ x : ZMod 546, rep546 x.val = r → proj c (m * x) ≠ col i) : False := by
  let f : ZMod 546 → Fin 6 := fun x => proj c (m * x)
  have hmul_ne0 : ∀ x : ZMod 546, x ≠ 0 → m * x ≠ 0 := fun x hx h0 => by
    have : x = 0 := by calc x = 1 * x := (one_mul x).symm
      _ = (m * minv) * x := by rw [hminv]
      _ = minv * (m * x) := by ring
      _ = 0 := by rw [h0, mul_zero]
    exact hx this
  have hsym : ∀ x ≠ 0, f (-x) = f x := fun x hx => by
    show proj c (m * -x) = proj c (m * x)
    rw [mul_neg]; exact proj_neg c (hmul_ne0 x hx)
  have hcover5 : ∀ x ≠ 0, ∃ i : Fin 5, f x = col i := by
    have himg : (univ : Finset (Fin 5)).image col = (univ : Finset (Fin 6)).erase (c 546) := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨i, _, rfl⟩ := mem_image.mp hy
        exact mem_erase.mpr ⟨hcol_neL i, mem_univ _⟩
      · rw [card_image_of_injective _ hcol_inj, card_erase_of_mem (mem_univ _), card_univ, card_univ]
        decide
    intro x hx
    have hneL : f x ≠ c 546 := proj_ne_L hc (hmul_ne0 x hx)
    have hmem : f x ∈ (univ : Finset (Fin 5)).image col := by
      rw [himg]; exact mem_erase.mpr ⟨hneL, mem_univ _⟩
    obtain ⟨i, _, hi⟩ := mem_image.mp hmem
    exact ⟨i, hi.symm⟩
  have hforced := forced_of_seven hsym h1 h2 h3 he hspec
  have hrep_f : ∀ x : ZMod 546, rep546 x.val ∈ otherSupport →
      (rep546 x.val = 26 ∧ f x = col k1) ∨
      (rep546 x.val = 182 ∧ f x = col ke) ∨
      (rep546 x.val = 195 ∧ f x = col k2) ∨
      (rep546 x.val = 208 ∧ f x = col k3) := by
    intro x hx
    simp only [otherSupport, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · left; refine ⟨h, ?_⟩
      rcases (rep546_eq_iff_val x (by decide)).mp h with hv | hv
      · have hx26 : x = 26 := ZMod.val_injective 546 hv
        rw [hx26]; exact h1.1
      · have hx520 : x = -(26 : ZMod 546) := ZMod.val_injective 546 hv
        rw [hx520, hsym _ (by decide)]; exact h1.1
    · right; left; refine ⟨h, ?_⟩
      rcases (rep546_eq_iff_val x (by decide)).mp h with hv | hv
      · have hx182 : x = 182 := ZMod.val_injective 546 hv
        rw [hx182]; exact he
      · have hx364 : x = -(182 : ZMod 546) := ZMod.val_injective 546 hv
        rw [hx364, hsym _ (by decide)]; exact he
    · right; right; left; refine ⟨h, ?_⟩
      rcases (rep546_eq_iff_val x (by decide)).mp h with hv | hv
      · have hx195 : x = 195 := ZMod.val_injective 546 hv
        rw [hx195]; exact h2.1
      · have hx351 : x = -(195 : ZMod 546) := ZMod.val_injective 546 hv
        rw [hx351, hsym _ (by decide)]; exact h2.1
    · right; right; right; refine ⟨h, ?_⟩
      rcases (rep546_eq_iff_val x (by decide)).mp h with hv | hv
      · have hx208 : x = 208 := ZMod.val_injective 546 hv
        rw [hx208]; exact h3.1
      · have hx338 : x = -(208 : ZMod 546) := ZMod.val_injective 546 hv
        rw [hx338, hsym _ (by decide)]; exact h3.1
  have hdlab : ∀ (i : Fin 5) (x : ZMod 546), rep546 x.val ∈ otherSupport → f x = col i →
      rep546 x.val ∈ specDLabels pid i := by
    intro i x hx hfx
    rcases hrep_f x hx with ⟨hr, hf⟩ | ⟨hr, hf⟩ | ⟨hr, hf⟩ | ⟨hr, hf⟩
    · have := hcol_inj (hf.symm.trans hfx); subst this; rw [hr]; exact hdlab_spec.1
    · have := hcol_inj (hf.symm.trans hfx); subst this; rw [hr]; exact hdlab_spec.2.2.2
    · have := hcol_inj (hf.symm.trans hfx); subst this; rw [hr]; exact hdlab_spec.2.1
    · have := hcol_inj (hf.symm.trans hfx); subst this; rw [hr]; exact hdlab_spec.2.2.1
  have hsurv := List.all_eq_true.mp cert_surv_all pid (by simp [all8])
  have htri_ok : ∀ (i : Fin 5) (u v : ZMod 546), u ≠ 0 → v ≠ 0 → u ≠ v →
      f u = col i → f v = col i → f (v - u) = col i →
      ∃ a b : Fin 42, u = z13 a ∧ v = z13 b ∧ specTri42 pid i a b = true := by
    intro i u v hu0 hv0 huv hfu hfv hfuv
    have hsi := List.all_eq_true.mp hsurv i (by simp [all5])
    simp only [Bool.and_eq_true] at hsi
    rcases hsi with ⟨⟨h_ab, h_az⟩, h_bz⟩
    have hmu0 : m * u ≠ 0 := hmul_ne0 u hu0
    have hmv0 : m * v ≠ 0 := hmul_ne0 v hv0
    have hmuv : m * u ≠ m * v := fun h => huv (by
      have h' : m * (v - u) = 0 := by rw [mul_sub, h, sub_self]
      have : v - u = 0 := by by_contra hne; exact hmul_ne0 _ hne h'
      exact (sub_eq_zero.mp this).symm)
    have htwo := mono_two_in_support hc hD hmu0 hmv0 hmuv
      (by rw [← mul_sub]; exact hfu.trans hfuv.symm) (hfu.trans hfv.symm)
    have hokLab : ∀ w : ZMod 546, f w = col i →
        (!(decide (rep546 w.val ∈ otherSupport) && !(decide (rep546 w.val ∈ specDLabels pid i))) &&
         !(decide (rep546 w.val ∈ specForbid pid i))) = true := by
      intro w hfw
      have hnf : rep546 w.val ∉ specForbid pid i := fun hm => hforbid i _ hm w rfl hfw
      by_cases hmo : rep546 w.val ∈ otherSupport
      · have hdl := hdlab i w hmo hfw
        simp [hmo, hdl, hnf]
      · simp [hmo, hnf]
    have unpack_pair : ∀ (hpair : (specVerts42 pid i).any (fun a => (specVerts42 pid i).any (fun b =>
        u.val == 13 * a.val && v.val == 13 * b.val && specTri42 pid i a b)) = true),
        ∃ a b : Fin 42, u = z13 a ∧ v = z13 b ∧ specTri42 pid i a b = true := by
      intro hpair
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
      obtain ⟨a, _, b, _, ⟨ha, hb⟩, htr⟩ := hpair
      exact ⟨a, b, ZMod.val_injective 546 (ha.trans (z13_val a).symm),
             ZMod.val_injective 546 (hb.trans (z13_val b).symm), htr⟩
    rcases htwo with ⟨huM, hvuM⟩ | ⟨huM, hvM⟩ | ⟨hvuM, hvM⟩
    · rw [← mul_sub] at hvuM
      have huS := mem_specSignedD_of_rep546 pid i u (hdlab i u (hmsupp u huM) hfu)
      have hvuS := mem_specSignedD_of_rep546 pid i (v - u) (hdlab i (v - u) (hmsupp (v - u) hvuM) hfuv)
      have hv_eq : (u.val + (v - u).val) % 546 = v.val := by
        rw [← ZMod.val_add, show u + (v - u) = v by abel]
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp h_az u.val huS) (v - u).val hvuS
      rw [hv_eq] at hchk
      have hv0' : (v.val == 0) = false := beq_false_of_ne ((ZMod.val_ne_zero _).mpr hv0)
      have hok := hokLab v hfv
      simp only [hv0', hok, Bool.not_true, Bool.false_or] at hchk
      exact unpack_pair hchk
    · have huS := mem_specSignedD_of_rep546 pid i u (hdlab i u (hmsupp u huM) hfu)
      have hvS := mem_specSignedD_of_rep546 pid i v (hdlab i v (hmsupp v hvM) hfv)
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp h_ab u.val huS) v.val hvS
      have hne_val : (u.val == v.val) = false := beq_false_of_ne (fun h => huv (ZMod.val_injective 546 h))
      have hd_eq : (v.val + 546 - u.val) % 546 = (v - u).val := (zmod_sub_val u v).symm
      rw [hd_eq] at hchk
      have hok := hokLab (v - u) hfuv
      simp only [hne_val, hok, Bool.not_true, Bool.false_or] at hchk
      exact unpack_pair hchk
    · rw [← mul_sub] at hvuM
      have hvS := mem_specSignedD_of_rep546 pid i v (hdlab i v (hmsupp v hvM) hfv)
      have hvuS := mem_specSignedD_of_rep546 pid i (v - u) (hdlab i (v - u) (hmsupp (v - u) hvuM) hfuv)
      have hu_eq : (v.val + 546 - (v - u).val) % 546 = u.val := by
        rw [← zmod_sub_val (v - u) v, show v - (v - u) = u by abel]
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp h_bz v.val hvS) (v - u).val hvuS
      rw [hu_eq] at hchk
      have hu0' : (u.val == 0) = false := beq_false_of_ne ((ZMod.val_ne_zero _).mpr hu0)
      have hok := hokLab u hfu
      simp only [hu0', hok, Bool.not_true, Bool.false_or] at hchk
      exact unpack_pair hchk
  exact graphHyp5_contradiction pid ⟨hsym, hcol_inj, hcover5, hforced, htri_ok⟩

private theorem extend_col2 {L a0 a1 : Fin 6} (h0L : a0 ≠ L) (h1L : a1 ≠ L) (h01 : a0 ≠ a1) :
    ∃ col : Fin 5 → Fin 6, Function.Injective col ∧ (∀ i, col i ≠ L) ∧ col 0 = a0 ∧ col 1 = a1 := by
  classical
  let rem : Finset (Fin 6) := ((univ : Finset (Fin 6)).erase L).erase a0 |>.erase a1
  have hcard : rem.card = 3 := by simp [rem, card_erase_of_mem, h0L, h1L, h01.symm]
  obtain ⟨b2, b3, b4, h23, h24, h34, hrem⟩ := card_eq_three.mp hcard
  have hmem : ∀ u, u ∈ ({b2, b3, b4} : Finset (Fin 6)) → u ≠ L ∧ u ≠ a0 ∧ u ≠ a1 := by
    intro u hu; have hu' : u ∈ rem := hrem ▸ hu
    simp only [rem, mem_erase, mem_univ, and_true] at hu'; exact ⟨hu'.2.2, hu'.2.1, hu'.1⟩
  have h2 := hmem b2 (by simp); have h3 := hmem b3 (by simp); have h4 := hmem b4 (by simp)
  refine ⟨![a0, a1, b2, b3, b4], ?_, ?_, rfl, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp [h0L, h1L, h2.1, h3.1, h4.1]

private theorem extend_col3 {L a0 a1 a2 : Fin 6}
    (h0L : a0 ≠ L) (h1L : a1 ≠ L) (h2L : a2 ≠ L)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ col : Fin 5 → Fin 6, Function.Injective col ∧ (∀ i, col i ≠ L) ∧
      col 0 = a0 ∧ col 1 = a1 ∧ col 2 = a2 := by
  classical
  let rem : Finset (Fin 6) := (((univ : Finset (Fin 6)).erase L).erase a0).erase a1 |>.erase a2
  have hcard : rem.card = 2 := by
    simp [rem, card_erase_of_mem, h0L, h1L, h2L, h01.symm, h02.symm, h12.symm]
  obtain ⟨b3, b4, h34, hrem⟩ := card_eq_two.mp hcard
  have hmem : ∀ u, u ∈ ({b3, b4} : Finset (Fin 6)) → u ≠ L ∧ u ≠ a0 ∧ u ≠ a1 ∧ u ≠ a2 := by
    intro u hu; have hu' : u ∈ rem := hrem ▸ hu
    simp only [rem, mem_erase, mem_univ, and_true] at hu'; exact ⟨hu'.2.2.2, hu'.2.2.1, hu'.2.1, hu'.1⟩
  have h3 := hmem b3 (by simp); have h4 := hmem b4 (by simp)
  refine ⟨![a0, a1, a2, b3, b4], ?_, ?_, rfl, rfl, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp [h0L, h1L, h2L, h3.1, h4.1]

private theorem extend_col4 {L a0 a1 a2 a3 : Fin 6}
    (h0L : a0 ≠ L) (h1L : a1 ≠ L) (h2L : a2 ≠ L) (h3L : a3 ≠ L)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    ∃ col : Fin 5 → Fin 6, Function.Injective col ∧ (∀ i, col i ≠ L) ∧
      col 0 = a0 ∧ col 1 = a1 ∧ col 2 = a2 ∧ col 3 = a3 := by
  classical
  let rem : Finset (Fin 6) := ((((univ : Finset (Fin 6)).erase L).erase a0).erase a1).erase a2 |>.erase a3
  have hcard : rem.card = 1 := by
    simp [rem, card_erase_of_mem, h0L, h1L, h2L, h3L, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm]
  obtain ⟨b4, hrem⟩ := card_eq_one.mp hcard
  have h4 : b4 ≠ L ∧ b4 ≠ a0 ∧ b4 ≠ a1 ∧ b4 ≠ a2 ∧ b4 ≠ a3 := by
    have hu' : b4 ∈ rem := hrem ▸ mem_singleton_self b4
    simp only [rem, mem_erase, mem_univ, and_true] at hu'
    exact ⟨hu'.2.2.2.2, hu'.2.2.2.1, hu'.2.2.1, hu'.2.1, hu'.1⟩
  refine ⟨![a0, a1, a2, a3, b4], ?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> simp [h0L, h1L, h2L, h3L, h4.1]

/-- Ramsey-free exclusion of the `otherSignatures` support `[26, 182, 195, 208]`,
depending **only** on `MixedPairCore.NoFive` (`S(5) ≤ 160`). -/
theorem otherSignatures_excluded {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hform : ObstructionClosure546.mixedLabels c ⊆ [26, 182, 195, 208])
    (h26 : c 26 = c 546) (h195 : c 195 = c 546) (h208 : c 208 = c 546) : False := by
  have hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ otherSupport := by
    intro a ha hm
    have ha' := mem_labels.mp ha
    have hn : a ≠ 273 := fun he => hm (by rw [he])
    have hlist : a ∈ ObstructionClosure546.mixedLabels c :=
      ObstructionClosure546.mem_mixedLabels.mpr ⟨ha'.1, by omega, hm⟩
    exact hform hlist
  obtain ⟨h52, h494, h156, h390, h130, h416, h182L, hno123, hno13e, hno23e⟩ :=
    otherSignatures_forced hc hfive hD h26 h195 h208
  set L := c 546
  set c1 := c 520
  set c2 := c 351
  set c3 := c 338
  set e := c 182
  -- Basic proj values for m = 1
  have hp26 : proj c 26 = c1 := by unfold proj; rw [rep_eq_rep546, show rep546 (26 : ZMod 546).val = 26 by decide]; simp [selected, h26, c1, L]
  have hp195 : proj c 195 = c2 := by unfold proj; rw [rep_eq_rep546, show rep546 (195 : ZMod 546).val = 195 by decide]; simp [selected, h195, c2, L]
  have hp208 : proj c 208 = c3 := by unfold proj; rw [rep_eq_rep546, show rep546 (208 : ZMod 546).val = 208 by decide]; simp [selected, h208, c3, L]
  have hp182 : proj c 182 = e := by unfold proj; rw [rep_eq_rep546, show rep546 (182 : ZMod 546).val = 182 by decide]; simp [selected, e, L, h182L]
  have hp52 : proj c 52 = c1 := (proj_of_matched hD (by decide) (by decide) 52 (by decide)).trans h52
  have hp156 : proj c 156 = c2 := (proj_of_matched hD (by decide) (by decide) 156 (by decide)).trans h156
  have hp130 : proj c 130 = c3 := (proj_of_matched hD (by decide) (by decide) 130 (by decide)).trans h130
  have hc1L : c1 ≠ L := hp26 ▸ proj_ne_L hc (by decide)
  have hc2L : c2 ≠ L := hp195 ▸ proj_ne_L hc (by decide)
  have hc3L : c3 ≠ L := hp208 ▸ proj_ne_L hc (by decide)
  have heL : e ≠ L := h182L
  -- Basic proj values for m = 29 (swaps c1 ↔ c3, fixes c2 and e)
  have h29_26 : proj c (29 * 26) = c3 := by rw [show (29 : ZMod 546) * 26 = 208 by decide]; exact hp208
  have h29_52 : proj c (29 * 52) = c3 := by
    rw [show (29 : ZMod 546) * 52 = -(130 : ZMod 546) by decide, proj_neg c (by decide)]; exact hp130
  have h29_195 : proj c (29 * 195) = c2 := by rw [show (29 : ZMod 546) * 195 = 195 by decide]; exact hp195
  have h29_156 : proj c (29 * 156) = c2 := by rw [show (29 : ZMod 546) * 156 = 156 by decide]; exact hp156
  have h29_208 : proj c (29 * 208) = c1 := by rw [show (29 : ZMod 546) * 208 = 26 by decide]; exact hp26
  have h29_130 : proj c (29 * 130) = c1 := by
    rw [show (29 : ZMod 546) * 130 = -(52 : ZMod 546) by decide, proj_neg c (by decide)]; exact hp52
  have h29_182 : proj c (29 * 182) = e := by
    rw [show (29 : ZMod 546) * 182 = -(182 : ZMod 546) by decide, proj_neg c (by decide)]; exact hp182
  -- Generic value lookups for forbidden labels r ∈ {13, 156, 169} under m = 1 and m = 29
  have val1_13 : ∀ x : ZMod 546, rep546 x.val = 13 → proj c (1 * x) = c 13 := fun x hx => by
    rw [one_mul]; exact proj_of_matched hD (by decide) (by decide) x hx
  have val1_156 : ∀ x : ZMod 546, rep546 x.val = 156 → proj c (1 * x) = c2 := fun x hx => by
    rw [one_mul]; exact (proj_of_matched hD (by decide) (by decide) x hx).trans h156
  have val1_169 : ∀ x : ZMod 546, rep546 x.val = 169 → proj c (1 * x) = c 169 := fun x hx => by
    rw [one_mul]; exact proj_of_matched hD (by decide) (by decide) x hx
  have val29_13 : ∀ x : ZMod 546, rep546 x.val = 13 → proj c (29 * x) = c 169 := fun x hx => by
    apply proj_of_matched hD (by decide) (by decide)
    rcases (rep546_eq_iff_val x (by decide)).mp hx with hv | hv
    · have : x = 13 := ZMod.val_injective 546 hv; rw [this]; decide
    · have : x = 533 := ZMod.val_injective 546 hv; rw [this]; decide
  have val29_156 : ∀ x : ZMod 546, rep546 x.val = 156 → proj c (29 * x) = c2 := fun x hx => by
    refine (proj_of_matched hD (by decide) (by decide) (29 * x) ?_).trans h156
    rcases (rep546_eq_iff_val x (by decide)).mp hx with hv | hv
    · have : x = 156 := ZMod.val_injective 546 hv; rw [this]; decide
    · have : x = 390 := ZMod.val_injective 546 hv; rw [this]; decide
  have val29_169 : ∀ x : ZMod 546, rep546 x.val = 169 → proj c (29 * x) = c 13 := fun x hx => by
    apply proj_of_matched hD (by decide) (by decide)
    rcases (rep546_eq_iff_val x (by decide)).mp hx with hv | hv
    · have : x = 169 := ZMod.val_injective 546 hv; rw [this]; decide
    · have : x = 377 := ZMod.val_injective 546 hv; rw [this]; decide
  -- The 4 Proper-colouring forbidden-label facts
  have h169_ne_of_12 : c1 = c2 → c 169 ≠ c1 := fun h12 h =>
    hc 169 351 (by decide) (by decide) (by decide) ⟨h.trans h12, h12.symm⟩
  have h13_ne_of_23 : c2 = c3 → c 13 ≠ c2 := fun h23 h =>
    hc 13 338 (by decide) (by decide) (by decide) ⟨h.trans h23, h23.symm⟩
  have h13_ne_of_2e : c2 = e → c 13 ≠ c2 := fun h2e h => by
    have hm13 : c 13 = c 533 := matched_outside hD (by decide) (by decide)
    exact hc 182 351 (by decide) (by decide) (by decide) ⟨h2e.symm, h.symm.trans hm13⟩
  have h169_ne_of_2e : c2 = e → c 169 ≠ c2 := fun h2e h =>
    hc 169 182 (by decide) (by decide) (by decide) ⟨h.trans h2e, h2e.symm⟩
  -- Complete binary case split over all 11 surviving partitions of {c1, c2, c3, e}!
  by_cases h12 : c1 = c2
  · have h13 : c1 ≠ c3 := fun h => hno123 ⟨h12, h⟩
    by_cases h1e : c1 = e
    · -- P4: [[c1, c2, e], [c3]] (m = 1)
      have h2e : c2 = e := h12.symm.trans h1e
      obtain ⟨col, hinj, hneL, hc0, hc1⟩ := extend_col2 hc1L hc3L h13
      exact run_partition hc hD 4 1 1 (by decide) (fun x hx => by simpa using hx)
        col hinj hneL 0 0 1 0
        ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
        ⟨by simp [hc0, hp195, h12], by simp [hc0, hp156, h12]⟩
        ⟨by simp [hc1, hp208], by simp [hc1, hp130]⟩
        (by simp [hc0, hp182, h1e]) (by decide) (by decide)
        (fun i r hr x hx => by
          fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
          rcases hr with rfl | rfl
          · rw [val1_13 x hx, show col ⟨0, by decide⟩ = c1 from hc0, h12]; exact h13_ne_of_2e h2e
          · rw [val1_169 x hx, show col ⟨0, by decide⟩ = c1 from hc0, h12]; exact h169_ne_of_2e h2e)
    · by_cases h3e : c3 = e
      · -- P0: [[c1, c2], [c3, e]] (m = 1)
        obtain ⟨col, hinj, hneL, hc0, hc1⟩ := extend_col2 hc1L hc3L h13
        exact run_partition hc hD 0 1 1 (by decide) (fun x hx => by simpa using hx)
          col hinj hneL 0 0 1 1
          ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
          ⟨by simp [hc0, hp195, h12], by simp [hc0, hp156, h12]⟩
          ⟨by simp [hc1, hp208], by simp [hc1, hp130]⟩
          (by simp [hc1, hp182, h3e]) (by decide) (by decide)
          (fun i r hr x hx => by
            fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
            · subst hr; rw [val1_169 x hx, show col ⟨0, by decide⟩ = c1 from hc0]; exact h169_ne_of_12 h12
            · subst hr; rw [val1_156 x hx, show col ⟨1, by decide⟩ = c3 from hc1, ← h12]; exact h13)
      · -- Twin of P2: [[c1, c2], [c3], [e]] -> under m = 29: [[c3], [c2, c1], [e]] = P2!
        obtain ⟨col, hinj, hneL, hc0, hc1, hc2⟩ := extend_col3 hc3L hc1L heL h13.symm h3e h1e
        exact run_partition hc hD 2 29 113 mul29_inv mul29_preserves_supp
          col hinj hneL 0 1 1 2
          ⟨by simp [hc0, h29_26], by simp [hc0, h29_52]⟩
          ⟨by simp [hc1, h29_195, h12], by simp [hc1, h29_156, h12]⟩
          ⟨by simp [hc1, h29_208], by simp [hc1, h29_130]⟩
          (by simp [hc2, h29_182]) (by decide) (by decide)
          (fun i r hr x hx => by
            fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
            subst hr; rw [val29_13 x hx, show col ⟨1, by decide⟩ = c1 from hc1]; exact h169_ne_of_12 h12)
  · by_cases h23 : c2 = c3
    · have h2e : c2 ≠ e := fun h => hno23e ⟨h23, h⟩
      have h13 : c1 ≠ c3 := fun h => h12 (h.trans h23.symm)
      by_cases h1e : c1 = e
      · -- Twin of P0: [[c2, c3], [c1, e]] -> under m = 29: [[c3, c2], [c1, e]] = P0!
        obtain ⟨col, hinj, hneL, hc0, hc1⟩ := extend_col2 hc2L hc1L (Ne.symm h12)
        exact run_partition hc hD 0 29 113 mul29_inv mul29_preserves_supp
          col hinj hneL 0 0 1 1
          ⟨by simp [hc0, h29_26, h23], by simp [hc0, h29_52, h23]⟩
          ⟨by simp [hc0, h29_195], by simp [hc0, h29_156]⟩
          ⟨by simp [hc1, h29_208], by simp [hc1, h29_130]⟩
          (by simp [hc1, h29_182, h1e]) (by decide) (by decide)
          (fun i r hr x hx => by
            fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
            · subst hr; rw [val29_169 x hx, show col ⟨0, by decide⟩ = c2 from hc0]; exact h13_ne_of_23 h23
            · subst hr; rw [val29_156 x hx, show col ⟨1, by decide⟩ = c1 from hc1]; exact Ne.symm h12)
      · -- P2: [[c1], [c2, c3], [e]] (m = 1)
        obtain ⟨col, hinj, hneL, hc0, hc1, hc2⟩ := extend_col3 hc1L hc2L heL h12 h1e h2e
        exact run_partition hc hD 2 1 1 (by decide) (fun x hx => by simpa using hx)
          col hinj hneL 0 1 1 2
          ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
          ⟨by simp [hc1, hp195], by simp [hc1, hp156]⟩
          ⟨by simp [hc1, hp208, h23], by simp [hc1, hp130, h23]⟩
          (by simp [hc2, hp182]) (by decide) (by decide)
          (fun i r hr x hx => by
            fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
            subst hr; rw [val1_13 x hx, show col ⟨1, by decide⟩ = c2 from hc1]; exact h13_ne_of_23 h23)
    · by_cases h13 : c1 = c3
      · have h1e : c1 ≠ e := fun h => hno13e ⟨h13, h⟩
        by_cases h2e : c2 = e
        · -- P3: [[c1, c3], [c2, e]] (m = 1)
          obtain ⟨col, hinj, hneL, hc0, hc1⟩ := extend_col2 hc1L hc2L h12
          exact run_partition hc hD 3 1 1 (by decide) (fun x hx => by simpa using hx)
            col hinj hneL 0 1 0 1
            ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
            ⟨by simp [hc1, hp195], by simp [hc1, hp156]⟩
            ⟨by simp [hc0, hp208, h13], by simp [hc0, hp130, h13]⟩
            (by simp [hc1, hp182, h2e]) (by decide) (by decide)
            (fun i r hr x hx => by
              fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
              rcases hr with rfl | rfl
              · rw [val1_13 x hx, show col ⟨1, by decide⟩ = c2 from hc1]; exact h13_ne_of_2e h2e
              · rw [val1_169 x hx, show col ⟨1, by decide⟩ = c2 from hc1]; exact h169_ne_of_2e h2e)
        · -- P6: [[c1, c3], [c2], [e]] (m = 1)
          obtain ⟨col, hinj, hneL, hc0, hc1, hc2⟩ := extend_col3 hc1L hc2L heL h12 h1e h2e
          exact run_partition hc hD 6 1 1 (by decide) (fun x hx => by simpa using hx)
            col hinj hneL 0 1 0 2
            ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
            ⟨by simp [hc1, hp195], by simp [hc1, hp156]⟩
            ⟨by simp [hc0, hp208, h13], by simp [hc0, hp130, h13]⟩
            (by simp [hc2, hp182]) (by decide) (by decide)
            (fun i r hr _ _ => by simp [specForbid] at hr)
      · by_cases h3e : c3 = e
        · -- P1: [[c1], [c2], [c3, e]] (m = 1)
          obtain ⟨col, hinj, hneL, hc0, hc1, hc2⟩ := extend_col3 hc1L hc2L hc3L h12 h13 h23
          exact run_partition hc hD 1 1 1 (by decide) (fun x hx => by simpa using hx)
            col hinj hneL 0 1 2 2
            ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
            ⟨by simp [hc1, hp195], by simp [hc1, hp156]⟩
            ⟨by simp [hc2, hp208], by simp [hc2, hp130]⟩
            (by simp [hc2, hp182, h3e]) (by decide) (by decide)
            (fun i r hr x hx => by
              fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
              subst hr; rw [val1_156 x hx, show col ⟨2, by decide⟩ = c3 from hc2]; exact h23)
        · by_cases h1e : c1 = e
          · -- Twin of P1: [[c3], [c2], [c1, e]] (m = 29)
            obtain ⟨col, hinj, hneL, hc0, hc1, hc2⟩ := extend_col3 hc3L hc2L hc1L (Ne.symm h23) (Ne.symm h13) (Ne.symm h12)
            exact run_partition hc hD 1 29 113 mul29_inv mul29_preserves_supp
              col hinj hneL 0 1 2 2
              ⟨by simp [hc0, h29_26], by simp [hc0, h29_52]⟩
              ⟨by simp [hc1, h29_195], by simp [hc1, h29_156]⟩
              ⟨by simp [hc2, h29_208], by simp [hc2, h29_130]⟩
              (by simp [hc2, h29_182, h1e]) (by decide) (by decide)
              (fun i r hr x hx => by
                fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
                subst hr; rw [val29_156 x hx, show col ⟨2, by decide⟩ = c1 from hc2]; exact Ne.symm h12)
          · by_cases h2e : c2 = e
            · -- P5: [[c1], [c2, e], [c3]] (m = 1)
              obtain ⟨col, hinj, hneL, hc0, hc1, hc2⟩ := extend_col3 hc1L hc2L hc3L h12 h13 h23
              exact run_partition hc hD 5 1 1 (by decide) (fun x hx => by simpa using hx)
                col hinj hneL 0 1 2 1
                ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
                ⟨by simp [hc1, hp195], by simp [hc1, hp156]⟩
                ⟨by simp [hc2, hp208], by simp [hc2, hp130]⟩
                (by simp [hc1, hp182, h2e]) (by decide) (by decide)
                (fun i r hr x hx => by
                  fin_cases i <;> dsimp only at hr ⊢ <;> simp [specForbid] at hr
                  rcases hr with rfl | rfl
                  · rw [val1_13 x hx, show col ⟨1, by decide⟩ = c2 from hc1]; exact h13_ne_of_2e h2e
                  · rw [val1_169 x hx, show col ⟨1, by decide⟩ = c2 from hc1]; exact h169_ne_of_2e h2e)
            · -- P7: [[c1], [c2], [c3], [e]] (m = 1)
              obtain ⟨col, hinj, hneL, hc0, hc1, hc2, hc3⟩ :=
                extend_col4 hc1L hc2L hc3L heL h12 h13 h1e h23 h2e h3e
              exact run_partition hc hD 7 1 1 (by decide) (fun x hx => by simpa using hx)
                col hinj hneL 0 1 2 3
                ⟨by simp [hc0, hp26], by simp [hc0, hp52]⟩
                ⟨by simp [hc1, hp195], by simp [hc1, hp156]⟩
                ⟨by simp [hc2, hp208], by simp [hc2, hp130]⟩
                (by simp [hc3, hp182]) (by decide) (by decide)
                (fun i r hr _ _ => by simp [specForbid] at hr)

/-- Ramsey-free row exclusion matching `ObstructionClosure546.InRow c (.listed .otherSignatures)`. -/
theorem no_otherSignatures_of_noFive (hfive : MixedPairCore.NoFive) {c : ℕ → Fin 6}
    (hc : ObstructionClosure546.Proper c)
    (hlow : ∀ x ∈ ObstructionClosure546.mixedLabels c, x ≠ 182 → c x = c 546) :
    ¬ ObstructionClosure546.InRow c (.listed .otherSignatures) := by
  intro hrow
  have hlist : ObstructionClosure546.mixedLabels c = [26, 182, 195, 208] := by
    simpa [ObstructionClosure546.InRow, ObstructionClosure546.Matches,
      ObstructionClosure546.supports, ObstructionClosure546.extras,
      ObstructionClosure546.support] using hrow.2
  have h26 : c 26 = c 546 := hlow 26 (by rw [hlist]; decide) (by decide)
  have h195 : c 195 = c 546 := hlow 195 (by rw [hlist]; decide) (by decide)
  have h208 : c 208 = c 546 := hlow 208 (by rw [hlist]; decide) (by decide)
  apply otherSignatures_excluded (show Proper 546 c from hc) hfive _ h26 h195 h208
  intro x hx
  rw [hlist] at hx
  exact hx

/-- Drop-in replacement for the `sorry` in `ClassicalSchur.BlueprintS6.no_otherSignatures`. -/
theorem no_otherSignatures : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 60 → ∀ {c : ℕ → Fin 6}, ObstructionClosure546.Proper c →
    (∀ x ∈ ObstructionClosure546.mixedLabels c, x ≠ 182 → c x = c 546) →
    ¬ ObstructionClosure546.InRow c (.listed .otherSignatures) :=
  fun hfive _ _ _ hc hlow => no_otherSignatures_of_noFive hfive hc hlow

end ClassicalSchur.OtherSignaturesExclusion

