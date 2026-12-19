/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.Initial13ExclusionCert
import ClassicalSchur.Reflection546Core
import ClassicalSchur.ObstructionClosure546
import ClassicalSchur.IntervalExtension
import ClassicalSchur.Ramsey

/-!
# Ramsey-Free Exclusion of `BlueprintS6.no_initial13`

Proves that no proper 6-colouring `c : ℕ → Fin 6` of `[1, 546]` can lie in the
`.listed .initial13` row of `ObstructionClosure546` / `BlueprintS6.lean`, using
**only** `MixedPairCore.NoFive` (`S(5) ≤ 160`) and `LowEndpoints c` — with zero
dependence on `RamseyFour60` / `TriangleRamsey 4 62` or `RamseyFive307`, zero
`sorry`, and zero `native_decide`.
-/

namespace ClassicalSchur.Initial13Exclusion

open Finset MixedPairCore Reflection546 Initial13ExclusionCert
open scoped BigOperators

/-! ## Section 1: `ZMod 546` ↔ `Fin 42` Arithmetic Bridges -/

private theorem elem_true {α} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.elem a = true ↔ a ∈ l := List.elem_iff

private theorem elem_false {α} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.elem a = false ↔ a ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, List.elem_iff]

private theorem list_getElem!_of_some {α} [Inhabited α] {l : List α} {i : Nat} {v : α}
    (h : l[i]? = some v) : l[i]! = v := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact getElem!_pos l i hi

private theorem list_getElem?_eq_some_getElem! {α} [Inhabited α] {l : List α} {i : Nat}
    (hi : i < l.length) : l[i]? = some l[i]! := by
  rw [List.getElem?_eq_getElem hi, getElem!_pos l i hi]

private theorem array_getElem!_push_lt {α} [Inhabited α] (a : Array α) (v : α) {k : Nat}
    (hk : k < a.size) : (a.push v)[k]! = a[k]! := by
  rw [getElem!_pos (a.push v) k (by simp; omega), getElem!_pos a k hk, Array.getElem_push_lt hk]

private theorem array_getElem!_push_eq {α} [Inhabited α] (a : Array α) (v : α) :
    (a.push v)[a.size]! = v := by
  rw [getElem!_pos (a.push v) a.size (by simp), Array.getElem_push_eq]

private theorem add42_def (a b : Nat) : add42 a b = if a + b < 42 then a + b else a + b - 42 := rfl

private theorem fold42_def (x y : Nat) :
    fold42 x y = if (if x ≥ y then x - y else y - x) ≤ 21 then (if x ≥ y then x - y else y - x)
                 else 42 - (if x ≥ y then x - y else y - x) := rfl

private def z42 (x : Nat) : ZMod 546 := ((13 * (x % 42) : Nat) : ZMod 546)

private theorem z42_val {x : Nat} (hx : x < 42) : (z42 x).val = 13 * x := by
  unfold z42
  rw [Nat.mod_eq_of_lt hx, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem z42_inj {a b : Nat} (ha : a < 42) (hb : b < 42) (h : z42 a = z42 b) : a = b := by
  have hv := congrArg ZMod.val h
  rw [z42_val ha, z42_val hb] at hv
  omega

private theorem z42_eq_zero_iff {a : Nat} (ha : a < 42) : z42 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rw [z42_val ha] at hv
    change 13 * a = 0 at hv
    omega
  · rintro rfl; decide

private theorem z42_mod (x : Nat) : z42 (x % 42) = z42 x := by
  unfold z42; rw [Nat.mod_mod]

private theorem z42_add_nat (a b : Nat) : z42 (a + b) = z42 a + z42 b := by
  apply ZMod.val_injective
  unfold z42
  rw [ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast]
  have h1 : (a + b) % 42 = (a % 42 + b % 42) % 42 := Nat.add_mod a b 42
  rw [h1]
  have ha : a % 42 < 42 := Nat.mod_lt _ (by decide)
  have hb : b % 42 < 42 := Nat.mod_lt _ (by decide)
  omega

private theorem z42_add {a b : Nat} (ha : a < 42) (hb : b < 42) :
    z42 (add42 a b) = z42 a + z42 b := by
  rw [← z42_add_nat, add42_def]
  split_ifs with h
  · rfl
  · rw [← z42_mod (a + b), show (a + b) % 42 = a + b - 42 by omega]

private theorem add42_lt {a b : Nat} (ha : a < 42) (hb : b < 42) : add42 a b < 42 := by
  rw [add42_def]; split_ifs <;> omega

private theorem sub42_lt {a b : Nat} (ha : a < 42) (hb : b < 42) : sub42 a b < 42 := by
  unfold sub42; split_ifs <;> omega

private theorem z42_sub {a b : Nat} (ha : a < 42) (hb : b < 42) :
    z42 (sub42 a b) = z42 a - z42 b := by
  apply eq_sub_of_add_eq
  rw [← z42_add_nat]
  unfold sub42
  split_ifs with h
  · rw [show a - b + b = a by omega]
  · rw [← z42_mod (42 + a - b + b), show (42 + a - b + b) % 42 = a by omega]

private theorem z42_neg {a : Nat} (ha : a < 42) (h0 : a ≠ 0) : -z42 a = z42 (42 - a) := by
  have h := z42_sub (a := 0) (b := a) (by omega) ha
  have h0' : z42 0 = 0 := by decide
  rw [h0', zero_sub] at h
  have hs : sub42 0 a = 42 - a := by unfold sub42; split_ifs <;> omega
  rw [hs] at h
  exact h.symm

private theorem z42_fold42 {a b : Nat} (ha : a < 42) (hb : b < 42) :
    z42 a - z42 b = z42 (fold42 a b) ∨ z42 a - z42 b = -z42 (fold42 a b) := by
  rw [← z42_sub ha hb, fold42_def]
  unfold sub42
  by_cases h1 : a ≥ b
  · by_cases h2 : a - b ≤ 21
    · left; simp [h1, h2]
    · right
      have hne : 42 - (a - b) ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [z42_neg (by omega) hne, show 42 - (42 - (a - b)) = a - b by omega]
  · by_cases h2 : b - a ≤ 21
    · right
      have hne : b - a ≠ 0 := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [z42_neg (by omega) hne, show 42 - (b - a) = 42 + a - b by omega]
    · left
      simp only [h1, h2, ↓reduceIte]
      congr 1; omega

private theorem fold42_bounds {a b : Nat} (ha : a < 42) (hb : b < 42) (hne : a ≠ b) :
    1 ≤ fold42 a b ∧ fold42 a b ≤ 21 := by
  rw [fold42_def]; split_ifs <;> omega

private theorem fold42_symm (a b : Nat) : fold42 a b = fold42 b a := by
  rw [fold42_def, fold42_def]; split_ifs <;> omega

private theorem fold42_zero (a : Nat) :
    fold42 a 0 = if a ≤ 21 then a else 42 - a := by
  rw [fold42_def]; simp

private theorem fold42_sub42_zero {a b : Nat} (ha : a < 42) (hb : b < 42) :
    fold42 (sub42 a b) 0 = fold42 a b := by
  rw [fold42_zero, fold42_def]; unfold sub42; split_ifs <;> omega

private theorem mem_signed42_iff {F : List Nat} {x : Nat}
    (hF : ∀ d ∈ F, 1 ≤ d ∧ d ≤ 21) :
    x ∈ signed42 F ↔ 0 < x ∧ x < 42 ∧ fold42 x 0 ∈ F := by
  unfold signed42
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨d, hdF, hxd⟩
    have hd := hF d hdF
    split_ifs at hxd with h21
    · simp only [beq_iff_eq] at h21
      simp only [List.mem_singleton] at hxd
      subst x; subst h21
      exact ⟨by decide, by decide, by simpa [fold42_zero] using hdF⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxd
      rcases hxd with rfl | rfl
      · exact ⟨by omega, by omega, by simpa [fold42_zero, hd.2] using hdF⟩
      · refine ⟨by omega, by omega, ?_⟩
        have hf : fold42 (42 - d) 0 = d := by rw [fold42_zero]; split_ifs <;> omega
        rwa [hf]
  · rintro ⟨hx0, hx42, hfF⟩
    refine ⟨fold42 x 0, hfF, ?_⟩
    rw [fold42_zero] at hfF ⊢
    by_cases hle : x ≤ 21
    · simp only [hle, ↓reduceIte]
      by_cases h21 : x = 21
      · subst h21; simp
      · simp [h21]
    · simp only [hle, ↓reduceIte]
      have h21 : (42 - x == 21) = false := by
        simp only [beq_eq_false_iff_ne]; omega
      simp only [h21, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      right; omega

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

private theorem div13_of_z42 (x : Nat) : (z42 x).val % 13 = 0 := by
  rw [← z42_mod x, z42_val (Nat.mod_lt x (by decide))]
  omega

private theorem exists_z42_of_div13 {x : ZMod 546} (h : x.val % 13 = 0) :
    ∃ a < 42, x = z42 a := by
  refine ⟨x.val / 13, by have := x.val_lt; omega, ?_⟩
  apply ZMod.val_injective
  rw [z42_val (by have := x.val_lt; omega)]
  omega

private theorem isTri42_witness {d1 d2 d3 : Nat}
    (h1 : d1 ≤ 21) (h2 : d2 ≤ 21) (h3 : d3 ≤ 21) (ht : isTri42 d1 d2 d3 = true) :
    ∃ x y z : ZMod 546, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (y - x = z42 d1 ∨ y - x = -z42 d1) ∧
      (z - y = z42 d2 ∨ z - y = -z42 d2) ∧
      (z - x = z42 d3 ∨ z - x = -z42 d3) := by
  simp only [isTri42, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at ht
  obtain ⟨⟨⟨hd1, hd2⟩, hd3⟩, hsum⟩ := ht
  have hz1 : z42 d1 ≠ 0 := fun h => hd1 ((z42_eq_zero_iff (by omega)).mp h)
  have hz2 : z42 d2 ≠ 0 := fun h => hd2 ((z42_eq_zero_iff (by omega)).mp h)
  have hz3 : z42 d3 ≠ 0 := fun h => hd3 ((z42_eq_zero_iff (by omega)).mp h)
  rcases hsum with ((heq | heq) | heq) | heq
  · refine ⟨0, z42 d1, z42 d3, hz1.symm, ?_, hz3.symm, Or.inl (by simp), Or.inl ?_, Or.inl (by simp)⟩
    · intro h; apply hz2
      have hadd : z42 d1 + z42 d2 = z42 d3 := by rw [← z42_add_nat, heq]
      linear_combination hadd - h
    · rw [← heq, z42_add_nat]; abel
  · refine ⟨0, z42 d1, -z42 d3, hz1.symm, ?_, by simpa [eq_comm] using hz3,
      Or.inl (by simp), Or.inr ?_, Or.inr (by simp)⟩
    · intro h; apply hz2
      have h2' : z42 d1 + z42 d3 = z42 d2 := by rw [← z42_add_nat, heq]
      rw [← h2', h]; abel
    · rw [← heq, z42_add_nat]; abel
  · refine ⟨0, z42 d1, z42 d3, hz1.symm, ?_, hz3.symm, Or.inl (by simp), Or.inr ?_, Or.inl (by simp)⟩
    · intro h; apply hz2
      have h1' : z42 d2 + z42 d3 = z42 d1 := by rw [← z42_add_nat, heq]
      linear_combination h1' + h
    · rw [← heq, z42_add_nat]; abel
  · refine ⟨0, z42 d1, -z42 d3, hz1.symm, ?_, by simpa [eq_comm] using hz3,
      Or.inl (by simp), Or.inl ?_, Or.inr (by simp)⟩
    · have h42 : z42 d1 + z42 d2 + z42 d3 = 0 := by
        rw [← z42_add_nat, ← z42_add_nat, heq]; decide
      intro h; apply hz2
      linear_combination h42 - h
    · have h42 : z42 d1 + z42 d2 + z42 d3 = 0 := by
        rw [← z42_add_nat, ← z42_add_nat, heq]; decide
      linear_combination -h42

private theorem shiftPt_lt {p h : Nat} (hp : p < 42) (hh : h < 42) (neg : Bool) :
    shiftPt p h neg < 42 := by
  unfold shiftPt; split_ifs <;> exact sub42_lt (by assumption) (by assumption)

private theorem shiftPt_inj {h : Nat} (hh : h < 42) (neg : Bool) {p q : Nat}
    (hp : p < 42) (hq : q < 42) (heq : shiftPt p h neg = shiftPt q h neg) : p = q := by
  unfold shiftPt sub42 at heq
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq <;> split_ifs at heq <;> omega

private theorem z42_shiftPt {p h : Nat} (hp : p < 42) (hh : h < 42) (neg : Bool) :
    z42 (shiftPt p h neg) = if neg then z42 h - z42 p else z42 p - z42 h := by
  unfold shiftPt
  cases neg
  · simp [z42_sub hp hh]
  · simp [z42_sub hh hp]

private theorem fold42_shiftPt {p q h : Nat} (hp : p < 42) (hq : q < 42) (hh : h < 42) (neg : Bool) :
    fold42 (shiftPt p h neg) (shiftPt q h neg) = fold42 p q := by
  rw [fold42_def, fold42_def]
  unfold shiftPt sub42
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> omega

private theorem shiftPt_comp {h1 h2 : Nat} (hh1 : h1 < 42) (hh2 : h2 < 42) (n1 n2 : Bool) :
    ∃ h3 < 42, ∃ n3 : Bool, ∀ p < 42,
      shiftPt (shiftPt p h1 n1) h2 n2 = shiftPt p h3 n3 := by
  cases n1 <;> cases n2
  · refine ⟨add42 h1 h2, add42_lt hh1 hh2, false, fun p hp => ?_⟩
    apply z42_inj (shiftPt_lt (shiftPt_lt hp hh1 false) hh2 false) (shiftPt_lt hp (add42_lt hh1 hh2) false)
    simp only [z42_shiftPt (shiftPt_lt hp hh1 false) hh2 false, z42_shiftPt hp hh1 false,
      z42_shiftPt hp (add42_lt hh1 hh2) false, z42_add hh1 hh2, Bool.false_eq_true, ↓reduceIte]
    abel
  · refine ⟨add42 h1 h2, add42_lt hh1 hh2, true, fun p hp => ?_⟩
    apply z42_inj (shiftPt_lt (shiftPt_lt hp hh1 false) hh2 true) (shiftPt_lt hp (add42_lt hh1 hh2) true)
    simp only [z42_shiftPt (shiftPt_lt hp hh1 false) hh2 true, z42_shiftPt hp hh1 false,
      z42_shiftPt hp (add42_lt hh1 hh2) true, z42_add hh1 hh2, Bool.false_eq_true, ↓reduceIte]
    abel
  · refine ⟨sub42 h1 h2, sub42_lt hh1 hh2, true, fun p hp => ?_⟩
    apply z42_inj (shiftPt_lt (shiftPt_lt hp hh1 true) hh2 false) (shiftPt_lt hp (sub42_lt hh1 hh2) true)
    simp only [z42_shiftPt (shiftPt_lt hp hh1 true) hh2 false, z42_shiftPt hp hh1 true,
      z42_shiftPt hp (sub42_lt hh1 hh2) true, z42_sub hh1 hh2, Bool.false_eq_true, ↓reduceIte]
    abel
  · refine ⟨sub42 h1 h2, sub42_lt hh1 hh2, false, fun p hp => ?_⟩
    apply z42_inj (shiftPt_lt (shiftPt_lt hp hh1 true) hh2 true) (shiftPt_lt hp (sub42_lt hh1 hh2) false)
    simp only [z42_shiftPt (shiftPt_lt hp hh1 true) hh2 true, z42_shiftPt hp hh1 true,
      z42_shiftPt hp (sub42_lt hh1 hh2) false, z42_sub hh1 hh2, Bool.false_eq_true, ↓reduceIte]
    abel

/-! ## Section 2: General `CyclicSpec` Engine (34 Colour Partitions → `False`) -/

private structure CyclicSpec (h : ZMod 546 → Fin 5) (Fs : Fin 5 → List Nat) : Prop where
  symm : ∀ x ≠ 0, h (-x) = h x
  validF : ∀ i, ∀ d ∈ Fs i, 1 ≤ d ∧ d ≤ 21
  disjF : ∀ i j, i ≠ j → ∀ d ∈ Fs i, d ∉ Fs j
  req : ∀ i, ∀ d ∈ Fs i, h (z42 d) = i
  exact_tri : ∀ i x y z, x ≠ y → y ≠ z → x ≠ z →
    h (y - x) = i → h (z - y) = i → h (z - x) = i →
    (∃ a ∈ signed42 (Fs i), y - x = z42 a) ∧
    (∃ b ∈ signed42 (Fs i), z - y = z42 b) ∧
    (∃ c ∈ signed42 (Fs i), z - x = z42 c)

private theorem CyclicSpec.req_signed {h Fs} (H : CyclicSpec h Fs) {i : Fin 5} {x : Nat}
    (hx : x ∈ signed42 (Fs i)) : h (z42 x) = i := by
  have ⟨hx0, hx42, hf⟩ := (mem_signed42_iff (H.validF i)).mp hx
  have hreq := H.req i _ hf
  have hz : z42 x = z42 (fold42 x 0) ∨ z42 x = -z42 (fold42 x 0) := by
    have := z42_fold42 hx42 (by omega : 0 < 42)
    have h0 : z42 0 = 0 := by decide
    simpa [h0] using this
  rcases hz with hz | hz
  · rw [hz]; exact hreq
  · have hne : z42 (fold42 x 0) ≠ 0 := by
      have hfb := H.validF i _ hf
      intro he; exact absurd ((z42_eq_zero_iff (by omega)).mp he) (by omega)
    rw [hz, H.symm _ hne]; exact hreq

private theorem CyclicSpec.no_tri_outside {h Fs} (H : CyclicSpec h Fs) {i : Fin 5}
    {d d1 d2 : Nat} (hd : 1 ≤ d ∧ d ≤ 21) (hd1 : 1 ≤ d1 ∧ d1 ≤ 21) (hd2 : 1 ≤ d2 ∧ d2 ≤ 21)
    (hnot : d ∉ Fs i) (hc : h (z42 d) = i) (hc1 : h (z42 d1) = i) (hc2 : h (z42 d2) = i)
    (ht : isTri42 d d1 d2 = true) : False := by
  obtain ⟨x, y, z, hxy, hyz, hxz, e1, e2, e3⟩ := isTri42_witness hd.2 hd1.2 hd2.2 ht
  have col_of : ∀ {u : ZMod 546} {k : Nat}, 1 ≤ k → k ≤ 21 → h (z42 k) = i →
      (u = z42 k ∨ u = -z42 k) → h u = i := by
    intro u k hk1 hk2 hck hu
    have hk0 : z42 k ≠ 0 := fun h0 => absurd ((z42_eq_zero_iff (by omega)).mp h0) (by omega)
    rcases hu with rfl | rfl
    · exact hck
    · rw [H.symm _ hk0]; exact hck
  have h1 := col_of hd.1 hd.2 hc e1
  have h2 := col_of hd1.1 hd1.2 hc1 e2
  have h3 := col_of hd2.1 hd2.2 hc2 e3
  obtain ⟨⟨a, haS, haEq⟩, _, _⟩ := H.exact_tri i x y z hxy hyz hxz h1 h2 h3
  have ⟨ha0, ha42, haF⟩ := (mem_signed42_iff (H.validF i)).mp haS
  have hd_eq : d = fold42 a 0 := by
    rcases e1 with e1 | e1
    · have := z42_inj (by omega) ha42 (e1.symm.trans haEq)
      subst this; rw [fold42_zero]; split_ifs <;> omega
    · rw [z42_neg (by omega) (by omega)] at e1
      have := z42_inj (by omega) ha42 (e1.symm.trans haEq)
      subst this; rw [fold42_zero]; split_ifs <;> omega
  exact hnot (hd_eq ▸ haF)

private theorem refute_sound {h Fs} (H : CyclicSpec h Fs) {a b : Fin 5}
    (L : List Nat) (hL : ∀ d ∈ L, 1 ≤ d ∧ d ≤ 21 ∧ (h (z42 d) = a ∨ h (z42 d) = b))
    (rf : Refute) :
    ∀ curA curB : List Nat,
      (∀ d ∈ curA, 1 ≤ d ∧ d ≤ 21 ∧ h (z42 d) = a) →
      (∀ d ∈ curB, 1 ≤ d ∧ d ≤ 21 ∧ h (z42 d) = b) →
      checkRefute (Fs a) (Fs b) curA curB L rf = true → False := by
  induction rf with
  | doneA d d1 d2 =>
    intro curA curB hA _ hchk
    simp only [checkRefute, Bool.and_eq_true, Bool.not_eq_true', elem_false,
      elem_true] at hchk
    obtain ⟨⟨⟨⟨hnot, hd⟩, hd1⟩, hd2⟩, ht⟩ := hchk
    have c0 := hA d hd; have c1 := hA d1 hd1; have c2 := hA d2 hd2
    exact H.no_tri_outside ⟨c0.1, c0.2.1⟩ ⟨c1.1, c1.2.1⟩ ⟨c2.1, c2.2.1⟩ hnot c0.2.2 c1.2.2 c2.2.2 ht
  | doneB d d1 d2 =>
    intro curA curB _ hB hchk
    simp only [checkRefute, Bool.and_eq_true, Bool.not_eq_true', elem_false,
      elem_true] at hchk
    obtain ⟨⟨⟨⟨hnot, hd⟩, hd1⟩, hd2⟩, ht⟩ := hchk
    have c0 := hB d hd; have c1 := hB d1 hd1; have c2 := hB d2 hd2
    exact H.no_tri_outside ⟨c0.1, c0.2.1⟩ ⟨c1.1, c1.2.1⟩ ⟨c2.1, c2.2.1⟩ hnot c0.2.2 c1.2.2 c2.2.2 ht
  | forceA d d1 d2 rest ih =>
    intro curA curB hA hB hchk
    simp only [checkRefute, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      elem_false, elem_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hdL, hnotB⟩, hd1⟩, hd2⟩, ht⟩, hrest⟩ := hchk
    have hd := hL d hdL
    have hda : h (z42 d) = a := by
      rcases hd.2.2 with ha | hb
      · exact ha
      · exfalso
        have c1 : 1 ≤ d1 ∧ d1 ≤ 21 ∧ h (z42 d1) = b :=
          hd1.elim (fun e => e ▸ ⟨hd.1, hd.2.1, hb⟩) (hB d1)
        have c2 : 1 ≤ d2 ∧ d2 ≤ 21 ∧ h (z42 d2) = b :=
          hd2.elim (fun e => e ▸ ⟨hd.1, hd.2.1, hb⟩) (hB d2)
        exact H.no_tri_outside ⟨hd.1, hd.2.1⟩ ⟨c1.1, c1.2.1⟩ ⟨c2.1, c2.2.1⟩ hnotB hb c1.2.2 c2.2.2 ht
    apply ih (d :: curA) curB _ hB hrest
    intro x hx; simp only [List.mem_cons] at hx
    exact hx.elim (fun e => e ▸ ⟨hd.1, hd.2.1, hda⟩) (hA x)
  | forceB d d1 d2 rest ih =>
    intro curA curB hA hB hchk
    simp only [checkRefute, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      elem_false, elem_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hdL, hnotA⟩, hd1⟩, hd2⟩, ht⟩, hrest⟩ := hchk
    have hd := hL d hdL
    have hdb : h (z42 d) = b := by
      rcases hd.2.2 with ha | hb
      · exfalso
        have c1 : 1 ≤ d1 ∧ d1 ≤ 21 ∧ h (z42 d1) = a :=
          hd1.elim (fun e => e ▸ ⟨hd.1, hd.2.1, ha⟩) (hA d1)
        have c2 : 1 ≤ d2 ∧ d2 ≤ 21 ∧ h (z42 d2) = a :=
          hd2.elim (fun e => e ▸ ⟨hd.1, hd.2.1, ha⟩) (hA d2)
        exact H.no_tri_outside ⟨hd.1, hd.2.1⟩ ⟨c1.1, c1.2.1⟩ ⟨c2.1, c2.2.1⟩ hnotA ha c1.2.2 c2.2.2 ht
      · exact hb
    apply ih curA (d :: curB) hA _ hrest
    intro x hx; simp only [List.mem_cons] at hx
    exact hx.elim (fun e => e ▸ ⟨hd.1, hd.2.1, hdb⟩) (hB x)
  | split d ifA ifB ihA ihB =>
    intro curA curB hA hB hchk
    simp only [checkRefute, Bool.and_eq_true, elem_true] at hchk
    obtain ⟨⟨hdL, hchkA⟩, hchkB⟩ := hchk
    have hd := hL d hdL
    rcases hd.2.2 with ha | hb
    · apply ihA (d :: curA) curB _ hB hchkA
      intro x hx; simp only [List.mem_cons] at hx
      exact hx.elim (fun e => e ▸ ⟨hd.1, hd.2.1, ha⟩) (hA x)
    · apply ihB curA (d :: curB) hA _ hchkB
      intro x hx; simp only [List.mem_cons] at hx
      exact hx.elim (fun e => e ▸ ⟨hd.1, hd.2.1, hb⟩) (hB x)

/-! ### Cliques, Covers, `mono`, and Subgroup-Closure Cut -/

private def IsClique (h : ZMod 546 → Fin 5) (A : Finset (Fin 5)) (X : Finset (ZMod 546)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → h (y - x) ∈ A

private theorem isClique_translate {h : ZMod 546 → Fin 5} {A : Finset (Fin 5)}
    {X : Finset (ZMod 546)} (hX : IsClique h A X) (t : ZMod 546) :
    IsClique h A (X.image (· - t)) := by
  intro u hu v hv huv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  have hxy : x ≠ y := fun e => huv (by rw [e])
  simpa [sub_sub_sub_cancel_right] using hX x hx y hy hxy

private theorem card_translate (X : Finset (ZMod 546)) (t : ZMod 546) :
    (X.image (· - t)).card = X.card :=
  card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)

private theorem isClique_subset {h A} {X Y : Finset (ZMod 546)}
    (hX : IsClique h A X) (hsub : Y ⊆ X) : IsClique h A Y :=
  fun x hx y hy hxy => hX x (hsub hx) y (hsub hy) hxy

private theorem clique_deg_sum {h : ZMod 546 → Fin 5} {A : Finset (Fin 5)}
    {X : Finset (ZMod 546)} (hX : IsClique h A X) {x : ZMod 546} (hx : x ∈ X) :
    X.card = 1 + ∑ col ∈ A, (X.filter fun y => y ≠ x ∧ h (y - x) = col).card := by
  classical
  let Y := X.erase x
  have hYc : Y.card + 1 = X.card := by
    rw [card_erase_of_mem hx]; have := card_pos.mpr ⟨x, hx⟩; omega
  have hpart : Y.card = ∑ col ∈ A, (Y.filter fun y => h (y - x) = col).card := by
    rw [← card_biUnion]
    · congr 1; ext y
      simp only [mem_biUnion, mem_filter, Y, mem_erase]
      constructor
      · intro hy; exact ⟨h (y - x), hX x hx y hy.2 hy.1.symm, hy, rfl⟩
      · rintro ⟨_, _, hy, _⟩; exact hy
    · intro c1 _ c2 _ hne
      exact Finset.disjoint_left.mpr fun y h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have heq : ∀ col ∈ A, Y.filter (fun y => h (y - x) = col) =
      X.filter (fun y => y ≠ x ∧ h (y - x) = col) := by
    intro col _; ext y; simp [Y, and_assoc, and_left_comm]
  rw [sum_congr rfl (fun col hcol => congrArg Finset.card (heq col hcol))] at hpart
  omega

private theorem cover_nbr_isClique {h Fs} (H : CyclicSpec h Fs) {i : Fin 5} {Ci : List Nat}
    (hcov : checkCover (Fs i) Ci = true)
    {A : Finset (Fin 5)} {X : Finset (ZMod 546)} (hX : IsClique h A X) {x : ZMod 546} :
    let K := (Ci.map (fun d => x + z42 d)).toFinset
    IsClique h (A.erase i) ((X.filter fun y => y ≠ x ∧ h (y - x) = i) \ K) := by
  intro K u hu v hv huv
  have hu' := mem_sdiff.mp hu
  have hv' := mem_sdiff.mp hv
  have huF := mem_filter.mp hu'.1
  have hvF := mem_filter.mp hv'.1
  refine mem_erase.mpr ⟨?_, hX u huF.1 v hvF.1 huv⟩
  intro hcol
  obtain ⟨⟨a, haS, haEq⟩, ⟨b, hbS, hbEq⟩, ⟨c, hcS, hcEq⟩⟩ :=
    H.exact_tri i x u v huF.2.1.symm huv hvF.2.1.symm huF.2.2 hcol hvF.2.2
  -- Note: x, u, v gives y-x = u-x = z42 a, z-y = v-u = z42 b, z-x = v-x = z42 c!
  simp only [checkCover, Bool.and_eq_true, List.all_eq_true] at hcov
  have hcov_pair := hcov.2 a haS c hcS
  have ha42 := ((mem_signed42_iff (H.validF i)).mp haS).2.1
  have hc42 := ((mem_signed42_iff (H.validF i)).mp hcS).2.1
  have hb42 := ((mem_signed42_iff (H.validF i)).mp hbS).2.1
  have hac : a ≠ c := by
    intro e; apply huv
    have : u - x = v - x := by rw [haEq, hcEq, e]
    exact sub_left_inj.mp this
  have hsub_eq : sub42 c a = b := by
    apply z42_inj (sub42_lt hc42 ha42) hb42
    rw [z42_sub hc42 ha42, ← hcEq, ← haEq, ← hbEq]; abel
  simp only [beq_iff_eq, hac, ↓reduceIte, hsub_eq, elem_true, hbS, Bool.or_eq_true] at hcov_pair
  rcases hcov_pair with haC | hcC
  · apply hu'.2
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨a, haC, by rw [← haEq]; abel⟩
  · apply hv'.2
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨c, hcC, by rw [← hcEq]; abel⟩

private theorem cover_nbr_card_le {h Fs} (H : CyclicSpec h Fs) {i : Fin 5} {Ci : List Nat}
    (hcov : checkCover (Fs i) Ci = true)
    {A : Finset (Fin 5)} {X : Finset (ZMod 546)} (hX : IsClique h A X) {x : ZMod 546} {m : Nat}
    (hm : ∀ Y : Finset (ZMod 546), IsClique h (A.erase i) Y → Y.card ≤ m) :
    let N := X.filter fun y => y ≠ x ∧ h (y - x) = i
    let K := (Ci.map (fun d => x + z42 d)).toFinset
    N.card ≤ m + (N ∩ K).card ∧ (N ∩ K).card ≤ Ci.length := by
  intro N K
  have hle : (N \ K).card ≤ m := hm (N \ K) (cover_nbr_isClique H hcov hX (x := x))
  have hsplit : N.card = (N \ K).card + (N ∩ K).card := by
    rw [card_sdiff_add_card_inter]
  have hKcard : (N ∩ K).card ≤ Ci.length := by
    calc (N ∩ K).card ≤ K.card := card_le_card inter_subset_right
      _ ≤ (Ci.map (fun d => x + z42 d)).length := List.toFinset_card_le _
      _ = Ci.length := List.length_map _
  exact ⟨by omega, hKcard⟩

private theorem B_empty {h : ZMod 546 → Fin 5} {X : Finset (ZMod 546)} (hX : IsClique h ∅ X) :
    X.card ≤ 1 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have := clique_deg_sum hX hx; simp at this; omega

private theorem B_mono_empty {h Fs} (H : CyclicSpec h Fs) {i : Fin 5} (he : Fs i = [])
    {X : Finset (ZMod 546)} (hX : IsClique h {i} X) : X.card ≤ 2 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hcov : checkCover (Fs i) [] = true := by simp [checkCover, he, signed42, isNodup]
    have hdeg := (cover_nbr_card_le H hcov hX (x := x) (m := 1) (fun Y hY => by
      rw [erase_singleton] at hY; exact B_empty hY)).1
    have hK : ((X.filter fun y => y ≠ x ∧ h (y - x) = i) ∩ ([].map (fun d => x + z42 d)).toFinset).card = 0 := by simp
    have hsum := clique_deg_sum hX hx
    simp only [sum_singleton] at hsum
    omega

private theorem B_mono_three {h Fs} (H : CyclicSpec h Fs) {i : Fin 5}
    (hm3 : checkMono3 (Fs i) = true) {X : Finset (ZMod 546)} (hX : IsClique h {i} X) :
    X.card ≤ 3 := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · let Y := (X.image (· - x)).erase 0
    have h0 : (0 : ZMod 546) ∈ X.image (· - x) := mem_image.mpr ⟨x, hx, sub_self x⟩
    have hYc : Y.card + 1 = X.card := by
      rw [card_erase_of_mem h0, card_translate]; have := card_pos.mpr ⟨x, hx⟩; omega
    have hYcl := isClique_translate hX x
    by_cases hle : Y.card ≤ 2
    · omega
    · exfalso
      obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :
          ∃ u ∈ Y, ∃ v ∈ Y, ∃ w ∈ Y, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
        have h3 : 3 ≤ Y.card := by omega
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < Y.card)
        have hY1 : 2 ≤ (Y.erase u).card := by rw [card_erase_of_mem hu]; omega
        obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (Y.erase u).card)
        have hY2 : 1 ≤ ((Y.erase u).erase v).card := by rw [card_erase_of_mem hv]; omega
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < ((Y.erase u).erase v).card)
        exact ⟨u, hu, v, (mem_erase.mp hv).2, w, (mem_erase.mp (mem_erase.mp hw).2).2,
          (mem_erase.mp hv).1.symm, (mem_erase.mp (mem_erase.mp hw).2).1.symm, (mem_erase.mp hw).1.symm⟩
      have get_sF : ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q →
          (∃ a ∈ signed42 (Fs i), p = z42 a) ∧ (∃ b ∈ signed42 (Fs i), q = z42 b) ∧
          (∃ c ∈ signed42 (Fs i), q - p = z42 c) := by
        intro p hp q hq hpq
        have hp0 : p ≠ 0 := (mem_erase.mp hp).1
        have hq0 : q ≠ 0 := (mem_erase.mp hq).1
        have h1 : h (p - 0) = i := mem_singleton.mp (hYcl 0 h0 p (mem_erase.mp hp).2 hp0.symm)
        have h2 : h (q - p) = i := mem_singleton.mp (hYcl p (mem_erase.mp hp).2 q (mem_erase.mp hq).2 hpq)
        have h3 : h (q - 0) = i := mem_singleton.mp (hYcl 0 h0 q (mem_erase.mp hq).2 hq0.symm)
        obtain ⟨⟨a, ha, e1⟩, ⟨b, hb, e2⟩, ⟨c, hc, e3⟩⟩ := H.exact_tri i 0 p q hp0.symm hpq hq0.symm h1 h2 h3
        exact ⟨⟨a, ha, by simpa using e1⟩, ⟨c, hc, by simpa using e3⟩, ⟨b, hb, e2⟩⟩
      obtain ⟨⟨a, haS, rfl⟩, ⟨b, hbS, rfl⟩, _⟩ := get_sF u hu v hv huv
      obtain ⟨_, ⟨c, hcS, rfl⟩, _⟩ := get_sF (z42 a) hu w hw huw
      have ha42 := ((mem_signed42_iff (H.validF i)).mp haS).2.1
      have hb42 := ((mem_signed42_iff (H.validF i)).mp hbS).2.1
      have hc42 := ((mem_signed42_iff (H.validF i)).mp hcS).2.1
      have hab : a ≠ b := fun e => huv (by rw [e])
      have hac : a ≠ c := fun e => huw (by rw [e])
      have hbc : b ≠ c := fun e => hvw (by rw [e])
      have diff_mem : ∀ p q, p ∈ signed42 (Fs i) → q ∈ signed42 (Fs i) → p < q →
          z42 p ∈ Y → z42 q ∈ Y → sub42 q p ∈ signed42 (Fs i) := by
        intro p q hpS hqS hpq hpY hqY
        have hp42 := ((mem_signed42_iff (H.validF i)).mp hpS).2.1
        have hq42 := ((mem_signed42_iff (H.validF i)).mp hqS).2.1
        have hne : z42 p ≠ z42 q := fun e => absurd (z42_inj hp42 hq42 e) (by omega)
        obtain ⟨_, _, ⟨d, hdS, hdEq⟩⟩ := get_sF _ hpY _ hqY hne
        have hd42 := ((mem_signed42_iff (H.validF i)).mp hdS).2.1
        have heq : sub42 q p = d := z42_inj (sub42_lt hq42 hp42) hd42 ((z42_sub hq42 hp42).trans hdEq)
        rwa [heq]
      -- Sort {a, b, c} into p < q < r
      have no3 : ∀ p q r, p ∈ signed42 (Fs i) → q ∈ signed42 (Fs i) → r ∈ signed42 (Fs i) →
          p < q → q < r → z42 p ∈ Y → z42 q ∈ Y → z42 r ∈ Y → False := by
        intro p q r hpS hqS hrS hpq hqr hpY hqY hrY
        have hm3' : ¬ (signed42 (Fs i)).any (fun u => (signed42 (Fs i)).any fun v =>
            (signed42 (Fs i)).any fun w =>
              u < v && v < w && (signed42 (Fs i)).elem (sub42 v u) &&
              (signed42 (Fs i)).elem (sub42 w u) && (signed42 (Fs i)).elem (sub42 w v)) = true := by
          unfold checkMono3 at hm3; simpa using hm3
        apply hm3'
        simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, elem_true]
        exact ⟨p, hpS, q, hqS, r, hrS,
          ⟨⟨⟨⟨hpq, hqr⟩, diff_mem p q hpS hqS hpq hpY hqY⟩,
            diff_mem p r hpS hrS (by omega) hpY hrY⟩,
            diff_mem q r hqS hrS hqr hqY hrY⟩⟩
      rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact no3 a b c haS hbS hcS h1 h3 hu hv hw
      · exact no3 a c b haS hcS hbS h2 h3 hu hw hv
      · omega
      · exact no3 c a b hcS haS hbS h2 h1 hw hu hv
      · exact no3 b a c hbS haS hcS h1 h2 hv hu hw
      · omega
      · exact no3 b c a hbS hcS haS h3 h2 hv hw hu
      · exact no3 c b a hcS hbS haS h3 h1 hw hv hu

private theorem B_clean2 {h Fs} (H : CyclicSpec h Fs) {a b : Fin 5} (hab : a ≠ b)
    (ha : Fs a = []) (hb : Fs b = []) {X : Finset (ZMod 546)} (hX : IsClique h {a, b} X) :
    X.card ≤ 5 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · have hcova : checkCover (Fs a) [] = true := by simp [checkCover, ha, signed42, isNodup]
    have hcovb : checkCover (Fs b) [] = true := by simp [checkCover, hb, signed42, isNodup]
    have hda : (X.filter fun y => y ≠ x ∧ h (y - x) = a).card ≤ 2 := by
      have h1 := (cover_nbr_card_le H hcova hX (x := x) (m := 2) (fun Y hY => by
        have heq : ({a, b} : Finset (Fin 5)).erase a = {b} := by ext u; simp; grind
        rw [heq] at hY; exact B_mono_empty H hb hY)).1
      simpa using h1
    have hdb : (X.filter fun y => y ≠ x ∧ h (y - x) = b).card ≤ 2 := by
      have h1 := (cover_nbr_card_le H hcovb hX (x := x) (m := 2) (fun Y hY => by
        have heq : ({a, b} : Finset (Fin 5)).erase b = {a} := by ext u; simp; grind
        rw [heq] at hY; exact B_mono_empty H ha hY)).1
      simpa using h1
    have hsum := clique_deg_sum hX hx
    rw [sum_pair hab] at hsum
    omega

/-- Subgroup-closure cut: if `X` is nonempty and closed under `+ z42 d`, then `order42 d ≤ X.card`. -/
private theorem orbit_card_le {X : Finset (ZMod 546)} (hne : X.Nonempty)
    {d : Nat} (_hd0 : 0 < d) (hd42 : d < 42)
    (hclosed : ∀ x ∈ X, x + z42 d ∈ X) : order42 d ≤ X.card := by
  obtain ⟨x0, hx0⟩ := hne
  let m := order42 d
  let f : Fin m → ZMod 546 := fun k => x0 + (k.val : ZMod 546) * z42 d
  have hmem : ∀ n : Nat, x0 + (n : ZMod 546) * z42 d ∈ X := by
    intro n
    induction n with
    | zero => simpa using hx0
    | succ n ih =>
      have h1 := hclosed _ ih
      have heq : x0 + ((n + 1 : Nat) : ZMod 546) * z42 d = (x0 + (n : ZMod 546) * z42 d) + z42 d := by
        push_cast; ring
      rwa [heq]
  have hinj : Function.Injective f := by
    intro k1 k2 heq
    have hsub : ((k2.val : ZMod 546) - (k1.val : ZMod 546)) * z42 d = 0 := by
      have : (k1.val : ZMod 546) * z42 d = (k2.val : ZMod 546) * z42 d := add_left_cancel heq
      linear_combination -this
    suffices hlt : ∀ a b : Fin m, a.val < b.val → ((b.val - a.val : Nat) : ZMod 546) * z42 d = 0 → False by
      by_contra hne'
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt' | hlt'
      · apply hlt k1 k2 hlt'
        rw [Nat.cast_sub (le_of_lt hlt')]; exact hsub
      · apply hlt k2 k1 hlt'
        rw [Nat.cast_sub (le_of_lt hlt')]; linear_combination -hsub
    intro a b hab hz
    have hmul : (((b.val - a.val) * (13 * d) : Nat) : ZMod 546) = 0 := by
      have hd' : z42 d = ((13 * d : Nat) : ZMod 546) := by unfold z42; rw [Nat.mod_eq_of_lt hd42]
      rw [hd'] at hz; push_cast at hz ⊢; exact hz
    have hdiv546 : 546 ∣ (b.val - a.val) * (13 * d) := (ZMod.natCast_eq_zero_iff _ _).mp hmul
    have hdiv42 : 42 ∣ (b.val - a.val) * d := by
      obtain ⟨q, hq⟩ := hdiv546
      refine ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 13) ?_⟩
      linarith
    let g := Nat.gcd 42 d
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left d (by decide)
    have hcop : Nat.Coprime (42 / g) (d / g) := Nat.coprime_div_gcd_div_gcd hgpos
    have h42g : 42 = g * (42 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left 42 d)).symm
    have hdg : d = g * (d / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right 42 d)).symm
    have hdiv_ord : (42 / g) ∣ (b.val - a.val) * (d / g) := by
      obtain ⟨q, hq⟩ := hdiv42
      refine ⟨q, ?_⟩
      have h1 : g * ((b.val - a.val) * (d / g)) = g * ((42 / g) * q) := by
        calc g * ((b.val - a.val) * (d / g)) = (b.val - a.val) * (g * (d / g)) := by ring
          _ = (b.val - a.val) * d := by rw [← hdg]
          _ = 42 * q := hq
          _ = (g * (42 / g)) * q := congrArg (· * q) h42g
          _ = g * ((42 / g) * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left hgpos h1
    have hdiv_ba : (42 / g) ∣ (b.val - a.val) := hcop.dvd_of_dvd_mul_right hdiv_ord
    have hle : 42 / g ≤ b.val - a.val := Nat.le_of_dvd (by omega) hdiv_ba
    have hb_lt : b.val < 42 / g := b.isLt
    omega
  have hsub : (univ.image f) ⊆ X := by
    intro y hy; obtain ⟨k, _, rfl⟩ := mem_image.mp hy; exact hmem k.val
  calc m = (univ : Finset (Fin m)).card := by simp
    _ = (univ.image f).card := (card_image_of_injective _ hinj).symm
    _ ≤ X.card := card_le_card hsub

/-- Cover recursion with optional subgroup-closure cut when `order42 d > s`. -/
private theorem clique_cover_step_cut {h Fs} (H : CyclicSpec h Fs) {covs : Fin 5 → List Nat}
    (hcov : ∀ i, checkCover (Fs i) (covs i) = true)
    {A : Finset (Fin 5)} {Bsub : Fin 5 → Nat}
    (hBsub : ∀ i ∈ A, ∀ Y, IsClique h (A.erase i) Y → Y.card ≤ Bsub i)
    {X : Finset (ZMod 546)} (hX : IsClique h A X) :
    let s := 1 + ∑ i ∈ A, (Bsub i + (covs i).length)
    X.card ≤ s ∧
    ((∃ i ∈ A, ∃ d ∈ covs i, order42 d > s) → X.card ≤ s - 1) := by
  intro s
  have hle : X.card ≤ s := by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · rw [clique_deg_sum hX hx]
      have hsum : ∑ i ∈ A, (X.filter fun y => y ≠ x ∧ h (y - x) = i).card ≤
          ∑ i ∈ A, (Bsub i + (covs i).length) := by
        apply sum_le_sum; intro i hi
        have hci := cover_nbr_card_le H (hcov i) hX (x := x) (hBsub i hi)
        omega
      omega
  refine ⟨hle, ?_⟩
  rintro ⟨i0, hi0, d, hdC, hord⟩
  by_contra hgt
  have hcard : X.card = s := by omega
  have hne : X.Nonempty := card_pos.mp (by omega)
  have hclosed : ∀ x ∈ X, x + z42 d ∈ X := by
    intro x hx
    have hsum := clique_deg_sum hX hx
    have hbound : ∀ i ∈ A, (X.filter fun y => y ≠ x ∧ h (y - x) = i).card ≤
        Bsub i + (covs i).length := by
      intro i hi
      have hci := cover_nbr_card_le H (hcov i) hX (x := x) (hBsub i hi)
      omega
    have htight : (X.filter fun y => y ≠ x ∧ h (y - x) = i0).card = Bsub i0 + (covs i0).length := by
      by_contra hne_t
      have hlt : (X.filter fun y => y ≠ x ∧ h (y - x) = i0).card < Bsub i0 + (covs i0).length := by
        have := hbound i0 hi0; omega
      have hsum_lt : ∑ i ∈ A, (X.filter fun y => y ≠ x ∧ h (y - x) = i).card <
          ∑ i ∈ A, (Bsub i + (covs i).length) :=
        sum_lt_sum hbound ⟨i0, hi0, hlt⟩
      omega
    have hci := cover_nbr_card_le H (hcov i0) hX (x := x) (hBsub i0 hi0)
    let N := X.filter fun y => y ≠ x ∧ h (y - x) = i0
    let K := ((covs i0).map (fun e => x + z42 e)).toFinset
    have hci' : N.card ≤ Bsub i0 + (N ∩ K).card ∧ (N ∩ K).card ≤ (covs i0).length := hci
    have htight' : N.card = Bsub i0 + (covs i0).length := htight
    have hNK : (N ∩ K).card = (covs i0).length := by omega
    have hK_le : K.card ≤ (covs i0).length :=
      (List.toFinset_card_le _).trans (by simp)
    have hNK_eq : N ∩ K = K := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hxdK : x + z42 d ∈ K := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hdC, rfl⟩)
    rw [← hNK_eq] at hxdK
    exact (mem_filter.mp (mem_inter.mp hxdK).1).1
  have hcov0 := hcov i0
  simp only [checkCover, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcov0
  have hd_rng := hcov0.1.2 d hdC
  have hle_ord := orbit_card_le hne hd_rng.1 hd_rng.2 hclosed
  omega

/-! ### Section 2.2: `degSpecs` (`degree_42`) Soundness -/

private theorem maxBClique42_sound {sFb cand : List Nat}
    (hcand : ∀ x ∈ cand, x < 42)
    {R : Finset (ZMod 546)}
    (hRsub : ∀ r ∈ R, ∃ x ∈ cand, r = z42 x)
    (hRcl : ∀ r1 ∈ R, ∀ r2 ∈ R, r1 ≠ r2 → ∃ d ∈ sFb, r2 - r1 = z42 d)
    (hsFb : ∀ d ∈ sFb, d < 42) (hRle3 : R.card ≤ 3) :
    R.card ≤ maxBClique42 sFb cand := by
  classical
  have toC : ∀ r ∈ R, ∃ x ∈ cand, r = z42 x := hRsub
  have diff_ok : ∀ {a b : Nat}, a < 42 → b < 42 → a < b → z42 a ∈ R → z42 b ∈ R →
      sub42 b a ∈ sFb := by
    intro a b ha hb hab haR hbR
    have hne : z42 a ≠ z42 b := fun e => absurd (z42_inj ha hb e) (by omega)
    obtain ⟨d, hdS, hdEq⟩ := hRcl _ haR _ hbR hne
    have : sub42 b a = d := z42_inj (sub42_lt hb ha) (hsFb d hdS) ((z42_sub hb ha).trans hdEq)
    rwa [this]
  unfold maxBClique42
  by_cases h0 : cand.isEmpty = true
  · simp only [h0, ↓reduceIte]
    have : R = ∅ := by
      ext r; simp only [notMem_empty, iff_false]
      intro hr; obtain ⟨x, hx, _⟩ := toC r hr
      rw [List.isEmpty_iff] at h0; subst h0; simp at hx
    simp [this]
  · have h0f : cand.isEmpty = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : R.card = 3
    · have hex3 : cand.any (fun a => cand.any fun b => cand.any fun c =>
          a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = true := by
        obtain ⟨r1, hr1, r2, hr2, r3, hr3, h12, h13, h23⟩ :
            ∃ r1 ∈ R, ∃ r2 ∈ R, ∃ r3 ∈ R, r1 ≠ r2 ∧ r1 ≠ r3 ∧ r2 ≠ r3 := by
          obtain ⟨r1, hr1⟩ := card_pos.mp (by omega : 0 < R.card)
          have hR1 : (R.erase r1).card = 2 := by rw [card_erase_of_mem hr1]; omega
          obtain ⟨r2, hr2⟩ := card_pos.mp (by omega : 0 < (R.erase r1).card)
          have hR2 : ((R.erase r1).erase r2).card = 1 := by rw [card_erase_of_mem hr2]; omega
          obtain ⟨r3, hr3⟩ := card_pos.mp (by omega : 0 < ((R.erase r1).erase r2).card)
          exact ⟨r1, hr1, r2, (mem_erase.mp hr2).2, r3, (mem_erase.mp (mem_erase.mp hr3).2).2,
            (mem_erase.mp hr2).1.symm, (mem_erase.mp (mem_erase.mp hr3).2).1.symm, (mem_erase.mp hr3).1.symm⟩
        obtain ⟨a, ha, rfl⟩ := toC r1 hr1
        obtain ⟨b, hb, rfl⟩ := toC r2 hr2
        obtain ⟨c, hc, rfl⟩ := toC r3 hr3
        have hab : a ≠ b := fun e => h12 (by rw [e])
        have hac : a ≠ c := fun e => h13 (by rw [e])
        have hbc : b ≠ c := fun e => h23 (by rw [e])
        have mk3 : ∀ p q s, p ∈ cand → q ∈ cand → s ∈ cand → p < q → q < s →
            z42 p ∈ R → z42 q ∈ R → z42 s ∈ R →
            cand.any (fun a => cand.any fun b => cand.any fun c =>
              a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = true := by
          intro p q s hp hq hs hpq hqs hpR hqR hsR
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, elem_true]
          exact ⟨p, hp, q, hq, s, hs, ⟨⟨⟨⟨hpq, hqs⟩, diff_ok (hcand p hp) (hcand q hq) hpq hpR hqR⟩,
            diff_ok (hcand p hp) (hcand s hs) (by omega) hpR hsR⟩,
            diff_ok (hcand q hq) (hcand s hs) hqs hqR hsR⟩⟩
        rcases lt_or_gt_of_ne hab with e1 | e1 <;>
        rcases lt_or_gt_of_ne hac with e2 | e2 <;>
        rcases lt_or_gt_of_ne hbc with e3 | e3
        · exact mk3 a b c ha hb hc e1 e3 hr1 hr2 hr3
        · exact mk3 a c b ha hc hb e2 e3 hr1 hr3 hr2
        · omega
        · exact mk3 c a b hc ha hb e2 e1 hr3 hr1 hr2
        · exact mk3 b a c hb ha hc e1 e2 hr2 hr1 hr3
        · omega
        · exact mk3 b c a hb hc ha e3 e2 hr2 hr3 hr1
        · exact mk3 c b a hc hb ha e3 e1 hr3 hr2 hr1
      simp only [hex3, ↓reduceIte, h3, le_refl]
    · by_cases h2 : R.card = 2
      · by_cases h3' : cand.any (fun a => cand.any fun b => cand.any fun c =>
            a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = true
        · simp only [h3', ↓reduceIte]; omega
        · have hex2 : cand.any (fun a => cand.any fun b => a < b && sFb.elem (sub42 b a)) = true := by
            obtain ⟨r1, hr1⟩ := card_pos.mp (by omega : 0 < R.card)
            obtain ⟨r2, hr2⟩ := card_pos.mp (by rw [card_erase_of_mem hr1]; omega : 0 < (R.erase r1).card)
            have h12 : r1 ≠ r2 := (mem_erase.mp hr2).1.symm
            obtain ⟨a, ha, rfl⟩ := toC r1 hr1
            obtain ⟨b, hb, rfl⟩ := toC r2 (mem_erase.mp hr2).2
            have hab : a ≠ b := fun e => h12 (by rw [e])
            simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, elem_true]
            rcases lt_or_gt_of_ne hab with e1 | e1
            · exact ⟨a, ha, b, hb, e1, diff_ok (hcand a ha) (hcand b hb) e1 hr1 (mem_erase.mp hr2).2⟩
            · exact ⟨b, hb, a, ha, e1, diff_ok (hcand b hb) (hcand a ha) e1 (mem_erase.mp hr2).2 hr1⟩
          have h3f : (cand.any fun a => cand.any fun b => cand.any fun c =>
              a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = false :=
            Bool.eq_false_iff.mpr h3'
          simp only [h3f, Bool.false_eq_true, ↓reduceIte, hex2, h2]
          exact le_refl 2
      · split_ifs <;> omega

private theorem degDfs_sound (sp : DegSpec) (sFb : List Nat) (rem : List Nat) :
    ∀ (chosen joined common : List Nat) (hasBEdge : Bool) (Q : List Nat),
      degDfs sp sFb chosen rem hasBEdge joined common = true →
      Q.Sublist rem →
      (Q ++ chosen).Nodup →
      (∀ u ∈ Q ++ chosen, ∀ v ∈ Q ++ chosen, u ≠ v →
        fold42 v u ∉ sp.Fother) →
      (∀ u ∈ Q ++ chosen, ∀ v ∈ Q ++ chosen, ∀ w ∈ Q ++ chosen,
        u ≠ v → u ≠ w → v ≠ w →
        fold42 v u ∈ sp.Fa ∨ fold42 w u ∈ sp.Fa ∨ fold42 w v ∈ sp.Fa ∨
        (fold42 v u ∈ sp.Fb ∧ fold42 w u ∈ sp.Fb ∧ fold42 w v ∈ sp.Fb)) →
      (Q ++ chosen).length ≤ sp.bound ∧
      (∀ r ∈ joined,
        (hasBEdge = true ∨ ∃ u ∈ Q, ∃ v ∈ Q ++ chosen, u ≠ v ∧ fold42 v u ∉ sp.Fa) →
        (∀ u ∈ Q, ∀ v ∈ Q ++ chosen, u ≠ v → fold42 v u ∉ sp.Fa →
          fold42 v u ∈ sp.Fb ∧ sub42 r u ∈ sFb ∧ sub42 r v ∈ sFb) →
        (Q ++ chosen).length + 1 ≤ sp.bound) ∧
      (∀ cand : List Nat,
        (∀ r ∈ cand, r ∈ common ∧ ∀ u ∈ Q, sub42 r u ∈ sFb) →
        (Q ++ chosen ≠ []) →
        (Q ++ chosen).length + maxBClique42 sFb cand ≤ sp.bound) := by
  have hmono_cl : ∀ c1 c2 : List Nat, (∀ x ∈ c1, x ∈ c2) →
      maxBClique42 sFb c1 ≤ maxBClique42 sFb c2 := by
    intro c1 c2 hsub
    unfold maxBClique42
    by_cases e1 : c1.isEmpty = true
    · simp [e1]
    · have e1f : c1.isEmpty = false := Bool.eq_false_iff.mpr e1
      have e2 : c2.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem] at e1f ⊢
        obtain ⟨x, hx⟩ := e1f; exact ⟨x, hsub x hx⟩
      simp only [e1f, e2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3a : (c1.any fun a => c1.any fun b => c1.any fun c =>
          a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = true
      · have h3b : (c2.any fun a => c2.any fun b => c2.any fun c =>
            a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = true := by
          simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, elem_true] at h3a ⊢
          obtain ⟨a, ha, b, hb, c, hc, rest⟩ := h3a
          exact ⟨a, hsub a ha, b, hsub b hb, c, hsub c hc, rest⟩
        simp only [h3a, h3b, ↓reduceIte, le_refl]
      · simp only [h3a]
        by_cases h3b : (c2.any fun a => c2.any fun b => c2.any fun c =>
            a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) = true
        · simp only [h3b, ↓reduceIte]; split_ifs <;> omega
        · simp only [h3b]
          by_cases h2a : (c1.any fun a => c1.any fun b => a < b && sFb.elem (sub42 b a)) = true
          · have h2b : (c2.any fun a => c2.any fun b => a < b && sFb.elem (sub42 b a)) = true := by
              simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, elem_true] at h2a ⊢
              obtain ⟨a, ha, b, hb, rest⟩ := h2a
              exact ⟨a, hsub a ha, b, hsub b hb, rest⟩
            simp only [h2a, h2b, ↓reduceIte, le_refl]
          · simp only [h2a]; split_ifs <;> omega
  induction rem with
  | nil =>
    intro chosen joined common hasBEdge Q hdfs hsub _ _ _
    cases List.sublist_nil.mp hsub
    simp only [List.nil_append]
    rw [degDfs] at hdfs
    dsimp +zetaDelta only at hdfs
    cases hok : (decide (chosen.length ≤ sp.bound) &&
        (!hasBEdge || joined.isEmpty || decide (chosen.length + 1 ≤ sp.bound)) &&
        ((chosen.length == 0) || decide (chosen.length + maxBClique42 sFb common ≤ sp.bound)))
    · rw [hok] at hdfs; exact Bool.noConfusion hdfs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      have h0 : chosen.length ≤ sp.bound := hok.1.1
      have h1 : hasBEdge = false ∨ joined.isEmpty = true ∨ chosen.length + 1 ≤ sp.bound := by
        have := hok.1.2
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        tauto
      have h2 : chosen.length = 0 ∨ chosen.length + maxBClique42 sFb common ≤ sp.bound := by
        have := hok.2
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        exact this
      refine ⟨h0, ?_, ?_⟩
      · intro r hr hbe _
        rcases hbe with hbe | ⟨u, hu, _⟩
        · rcases h1 with h1 | h1 | h1
          · rw [h1] at hbe; exact Bool.noConfusion hbe
          · rw [List.isEmpty_iff] at h1; subst h1; simp at hr
          · exact h1
        · simp at hu
      · intro cand hcand hne
        have hlen0 : chosen.length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
        have h2' := h2.resolve_left hlen0
        have hm := hmono_cl cand common (fun r hr => (hcand r hr).1)
        omega
  | cons x rest ih =>
    intro chosen joined common hasBEdge Q hdfs hsub hnd hpair htri
    have hdfs' := hdfs
    rw [degDfs] at hdfs'
    dsimp +zetaDelta only at hdfs'
    cases hok : (decide (chosen.length ≤ sp.bound) &&
        (!hasBEdge || joined.isEmpty || decide (chosen.length + 1 ≤ sp.bound)) &&
        ((chosen.length == 0) || decide (chosen.length + maxBClique42 sFb common ≤ sp.bound)))
    · rw [hok] at hdfs'; exact Bool.noConfusion hdfs'
    · rw [hok] at hdfs'
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs'
      cases hskip : degDfs sp sFb chosen rest hasBEdge joined common
      · rw [hskip] at hdfs'
        simp only [Bool.not_false, ↓reduceIte] at hdfs'
        exact Bool.noConfusion hdfs'
      · cases hsub with
        | cons _ hsub' =>
          exact ih chosen joined common hasBEdge Q hskip hsub' hnd hpair htri
        | cons_cons _ hsub' =>
          rename_i Q'
          rw [hskip] at hdfs'
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs'
          have hxnot : x ∉ Q' ++ chosen := (List.nodup_cons.mp (by simpa using hnd)).1
          have hnd_rest : (Q' ++ chosen).Nodup := (List.nodup_cons.mp (by simpa using hnd)).2
          have hnd2 : (Q' ++ x :: chosen).Nodup := by
            rw [List.nodup_append] at hnd_rest ⊢
            refine ⟨hnd_rest.1, List.nodup_cons.mpr ⟨fun hx => hxnot (List.mem_append_right _ hx), hnd_rest.2.1⟩, ?_⟩
            intro a ha b hb
            simp only [List.mem_cons] at hb
            rcases hb with rfl | hb
            · exact fun e => hxnot (List.mem_append_left _ (e ▸ ha))
            · exact hnd_rest.2.2 a ha b hb
          have liftM : ∀ u, u ∈ Q' ++ x :: chosen → u ∈ (x :: Q') ++ chosen := by
            intro u hu; simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto
          have liftM' : ∀ u, u ∈ (x :: Q') ++ chosen → u ∈ Q' ++ x :: chosen := by
            intro u hu; simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto
          have hpairOk : (chosen.all fun u => !(sp.Fother.elem (fold42 x u))) = true := by
            simp only [List.all_eq_true, Bool.not_eq_true', elem_false]
            intro u hu
            have hux : u ≠ x := fun e => hxnot (List.mem_append_right _ (e ▸ hu))
            exact hpair u (by simp [hu]) x (by simp) hux
          have htriOk : (chosen.all fun u => chosen.all fun v =>
              if u < v then
                sp.Fa.elem (fold42 v u) || sp.Fa.elem (fold42 x u) || sp.Fa.elem (fold42 x v) ||
                (sp.Fb.elem (fold42 v u) && sp.Fb.elem (fold42 x u) && sp.Fb.elem (fold42 x v))
              else true) = true := by
            simp only [List.all_eq_true]
            intro u hu v hv
            split_ifs with huv
            · have hux : u ≠ x := fun e => hxnot (List.mem_append_right _ (e ▸ hu))
              have hvx : v ≠ x := fun e => hxnot (List.mem_append_right _ (e ▸ hv))
              have ht := htri u (by simp [hu]) v (by simp [hv]) x (by simp) (by omega) hux hvx
              simp only [Bool.or_eq_true, Bool.and_eq_true, elem_true]
              rcases ht with h | h | h | ⟨h1, h2, h3⟩
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inl (Or.inr h)
              · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
            · rfl
          simp only [hpairOk, htriOk, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdfs'
          let newHasB := hasBEdge || chosen.any (fun u => !(sp.Fa.elem (fold42 x u)))
          let newJoined := chosen.foldl (fun j u =>
            let d := fold42 x u
            if sp.Fa.elem d then j
            else if sp.Fb.elem d then
              j.filter fun r => sFb.elem (sub42 r u) && sFb.elem (sub42 r x)
            else []) joined
          let newCommon := common.filter fun r => sFb.elem (sub42 r x)
          have hih := ih (x :: chosen) newJoined newCommon newHasB Q' hdfs' hsub' hnd2
            (fun u hu v hv huv => hpair u (liftM u hu) v (liftM v hv) huv)
            (fun u hu v hv w hw huv huw hvw => htri u (liftM u hu) v (liftM v hv) w (liftM w hw) huv huw hvw)
          have hlen_eq : (Q' ++ x :: chosen).length = ((x :: Q') ++ chosen).length := by simp; omega
          refine ⟨by omega, ?_, ?_⟩
          · intro r hr hbe hjoin
            -- Prove r ∈ newJoined!
            have hr_new : r ∈ newJoined := by
              suffices hfold : ∀ (L : List Nat) (j : List Nat),
                  (∀ u ∈ L, u ∈ chosen) → r ∈ j →
                  r ∈ L.foldl (fun acc u =>
                    let d := fold42 x u
                    if sp.Fa.elem d then acc
                    else if sp.Fb.elem d then
                      acc.filter fun rr => sFb.elem (sub42 rr u) && sFb.elem (sub42 rr x)
                    else []) j from hfold chosen joined (fun _ hu => hu) hr
              intro L
              induction L with
              | nil => intro j _ hj; exact hj
              | cons u us ihl =>
                intro j hL hj
                simp only [List.foldl_cons]
                apply ihl _ (fun v hv => hL v (by simp [hv]))
                have huC : u ∈ chosen := hL u (by simp)
                have hxu : x ≠ u := fun e => hxnot (List.mem_append_right _ (e ▸ huC))
                by_cases hfa : sp.Fa.elem (fold42 x u) = true
                · simp only [hfa, ↓reduceIte]; exact hj
                · have hnotFa : fold42 u x ∉ sp.Fa := by
                    rw [fold42_symm]; simpa [elem_true] using hfa
                  have ⟨hfb, hrx, hru⟩ := hjoin x (by simp) u (by simp [huC]) hxu hnotFa
                  rw [fold42_symm] at hfb
                  have hfb' : sp.Fb.elem (fold42 x u) = true := elem_true.mpr hfb
                  simp only [hfa, Bool.false_eq_true, ↓reduceIte, hfb', List.mem_filter,
                    Bool.and_eq_true, elem_true]
                  exact ⟨hj, hru, hrx⟩
            have hbe' : newHasB = true ∨ ∃ u ∈ Q', ∃ v ∈ Q' ++ x :: chosen, u ≠ v ∧ fold42 v u ∉ sp.Fa := by
              rcases hbe with hbe | ⟨u, hu, v, hv, huv, hnf⟩
              · left; simp [newHasB, hbe]
              · simp only [List.mem_cons] at hu
                rcases hu with rfl | hu'
                · have hv' := liftM' v hv
                  simp only [List.mem_append, List.mem_cons] at hv'
                  rcases hv' with hvQ | rfl | hvC
                  · right; exact ⟨v, hvQ, u, by simp, huv.symm, by rwa [fold42_symm]⟩
                  · exact absurd rfl huv
                  · left
                    simp only [newHasB, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true',
                      elem_false]
                    right; exact ⟨v, hvC, by rwa [fold42_symm]⟩
                · right; exact ⟨u, hu', v, liftM' v hv, huv, hnf⟩
            have h1 := hih.2.1 r hr_new hbe' (fun u hu v hv huv hnf =>
              hjoin u (by simp [hu]) v (liftM v hv) huv hnf)
            omega
          · intro cand hcand _
            have h2 := hih.2.2 cand (fun r hr => by
              have ⟨hrc, hru⟩ := hcand r hr
              refine ⟨?_, fun u hu => hru u (by simp [hu])⟩
              simp only [newCommon, List.mem_filter, elem_true]
              exact ⟨hrc, hru x (by simp)⟩) (by simp)
            omega

private def filterNodup (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    if p x && !((filterNodup p xs).elem x) then x :: filterNodup p xs else filterNodup p xs

private theorem filterNodup_sublist (p : Nat → Bool) (l : List Nat) :
    (filterNodup p l).Sublist l := by
  induction l with
  | nil => exact .slnil
  | cons x xs ih =>
    unfold filterNodup
    split_ifs
    · exact .cons_cons x ih
    · exact .cons x ih

private theorem filterNodup_nodup (p : Nat → Bool) (l : List Nat) :
    (filterNodup p l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold filterNodup
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', elem_false] at h
      exact List.nodup_cons.mpr ⟨h.2, ih⟩
    · exact ih

private theorem mem_filterNodup (p : Nat → Bool) (l : List Nat) (a : Nat) :
    a ∈ filterNodup p l ↔ a ∈ l ∧ p a = true := by
  induction l with
  | nil => simp [filterNodup]
  | cons x xs ih =>
    unfold filterNodup
    split_ifs with h
    · simp only [Bool.and_eq_true, Bool.not_eq_true', elem_false] at h
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h.1⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true', elem_false,
        not_and, Classical.not_not] at h
      simp only [List.mem_cons, ih]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact ih.mp (h h2)
        · exact ⟨h1, h2⟩

private theorem B_degSpec {h Fs} (H : CyclicSpec h Fs) {a b : Fin 5} (hab : a ≠ b)
    {sp : DegSpec} (hsp : checkDegSpec sp = true)
    (hFa : sameSet sp.Fa (Fs a) = true) (hFb : sameSet sp.Fb (Fs b) = true)
    (hFother : ∀ d ∈ sp.Fother, ∃ c : Fin 5, c ≠ a ∧ c ≠ b ∧ d ∈ Fs c)
    (hmonoA : ∀ Y, IsClique h {a} Y → Y.card ≤ 3)
    (hmonoB : ∀ Y, IsClique h {b} Y → Y.card ≤ 3)
    {X : Finset (ZMod 546)} (hX : IsClique h {a, b} X) (_h0 : (0 : ZMod 546) ∈ X) :
    (X.filter fun y => y ≠ 0 ∧ h y = a).card ≤ sp.bound := by
  classical
  have hsp' := hsp
  unfold checkDegSpec at hsp'
  by_cases hlt3 : sp.bound < 3
  · simp only [hlt3, ↓reduceIte] at hsp'; exact Bool.noConfusion hsp'
  · simp only [hlt3, ↓reduceIte] at hsp'
    have hbound3 : 3 ≤ sp.bound := by omega
    have hFa_iff : ∀ d, d ∈ sp.Fa ↔ d ∈ Fs a := by
      intro d; simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hFa
      exact ⟨hFa.1 d, hFa.2 d⟩
    have hFb_iff : ∀ d, d ∈ sp.Fb ↔ d ∈ Fs b := by
      intro d; simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hFb
      exact ⟨hFb.1 d, hFb.2 d⟩
    have hFa_valid : ∀ d ∈ sp.Fa, 1 ≤ d ∧ d ≤ 21 := fun d hd => H.validF a d ((hFa_iff d).mp hd)
    have hFb_valid : ∀ d ∈ sp.Fb, 1 ≤ d ∧ d ≤ 21 := fun d hd => H.validF b d ((hFb_iff d).mp hd)
    have hsFa_iff : ∀ x, x ∈ signed42 sp.Fa ↔ x ∈ signed42 (Fs a) := by
      intro x; rw [mem_signed42_iff hFa_valid, mem_signed42_iff (H.validF a), hFa_iff]
    have hsFb_iff : ∀ x, x ∈ signed42 sp.Fb ↔ x ∈ signed42 (Fs b) := by
      intro x; rw [mem_signed42_iff hFb_valid, mem_signed42_iff (H.validF b), hFb_iff]
    let Y := X.filter fun y => y ≠ 0 ∧ h y = a
    change Y.card ≤ sp.bound
    let SfaZ : Finset (ZMod 546) := ((signed42 sp.Fa).map z42).toFinset
    let Qz := Y ∩ SfaZ
    let Rz := Y \ SfaZ
    have hYsplit : Y.card = Qz.card + Rz.card := by
      rw [add_comm, card_sdiff_add_card_inter]
    have h_not_a : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → (u ∈ Rz ∨ v ∈ Rz) → h (v - u) = b := by
      intro u hu v hv huv hR
      have huF := mem_filter.mp hu; have hvF := mem_filter.mp hv
      have hcol := hX u huF.1 v hvF.1 huv
      simp only [mem_insert, mem_singleton] at hcol
      rcases hcol with ha | hb
      · exfalso
        obtain ⟨⟨x1, hx1, hx1Eq⟩, _, ⟨x3, hx3, hx3Eq⟩⟩ :=
          H.exact_tri a 0 u v huF.2.1.symm huv hvF.2.1.symm (by simpa using huF.2.2) ha (by simpa using hvF.2.2)
        rcases hR with huR | hvR
        · apply (mem_sdiff.mp huR).2
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨x1, (hsFa_iff x1).mpr hx1, by simpa using hx1Eq.symm⟩
        · apply (mem_sdiff.mp hvR).2
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨x3, (hsFa_iff x3).mpr hx3, by simpa using hx3Eq.symm⟩
      · exact hb
    have hRz_cl : IsClique h {b} Rz := fun u hu v hv huv =>
      mem_singleton.mpr (h_not_a u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 huv (Or.inl hu))
    have hRz_le3 : Rz.card ≤ 3 := hmonoB Rz hRz_cl
    let sFa := signed42 sp.Fa
    let sFb := signed42 sp.Fb
    let RCand := (List.range' 1 41).filter fun r =>
      !(sFa.elem r) && !(sp.Fb.elem (fold42 r 0)) && !(sp.Fother.elem (fold42 r 0))
    let Q := filterNodup (fun x => decide (z42 x ∈ Qz)) sFa
    have hQsub : Q.Sublist sFa := filterNodup_sublist _ _
    have hQnd : Q.Nodup := filterNodup_nodup _ _
    have hQmem : ∀ x, x ∈ Q ↔ x ∈ sFa ∧ z42 x ∈ Qz := by
      intro x; rw [mem_filterNodup]; simp
    have hQlen : Q.length = Qz.card := by
      have hmap : (Q.map z42).toFinset = Qz := by
        ext z
        simp only [List.mem_toFinset, List.mem_map, hQmem]
        constructor
        · rintro ⟨x, ⟨_, hxz⟩, rfl⟩; exact hxz
        · intro hz
          have hzS := (mem_inter.mp hz).2
          rw [List.mem_toFinset, List.mem_map] at hzS
          obtain ⟨x, hx, rfl⟩ := hzS
          exact ⟨x, ⟨hx, hz⟩, rfl⟩
      have hndZ : (Q.map z42).Nodup := by
        refine List.Nodup.map_on ?_ hQnd
        intro x hx y hy hxy
        have hx42 := ((mem_signed42_iff hFa_valid).mp ((hQmem x).mp hx).1).2.1
        have hy42 := ((mem_signed42_iff hFa_valid).mp ((hQmem y).mp hy).1).2.1
        exact z42_inj hx42 hy42 hxy
      rw [← hmap, List.toFinset_card_of_nodup hndZ, List.length_map]
    have hcol_fold : ∀ {u v : Nat}, u < 42 → v < 42 → u ≠ v →
        h (z42 v - z42 u) = h (z42 (fold42 v u)) := by
      intro u v hu hv huv
      have hne : z42 (fold42 v u) ≠ 0 := by
        have hfb := fold42_bounds hv hu huv.symm
        intro e; exact absurd ((z42_eq_zero_iff (by omega)).mp e) (by omega)
      rcases z42_fold42 hv hu with e | e
      · rw [e]
      · rw [e, H.symm _ hne]
    have hQ_col : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → h (z42 v - z42 u) = a ∨ h (z42 v - z42 u) = b := by
      intro u hu v hv huv
      have hu42 := ((mem_signed42_iff hFa_valid).mp ((hQmem u).mp hu).1).2.1
      have hv42 := ((mem_signed42_iff hFa_valid).mp ((hQmem v).mp hv).1).2.1
      have hne : z42 u ≠ z42 v := fun e => huv (z42_inj hu42 hv42 e)
      have huX := (mem_filter.mp (mem_inter.mp ((hQmem u).mp hu).2).1).1
      have hvX := (mem_filter.mp (mem_inter.mp ((hQmem v).mp hv).2).1).1
      simpa using hX _ huX _ hvX hne
    have hQ_notFa_is_b : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → fold42 v u ∉ sp.Fa → h (z42 v - z42 u) = b := by
      intro u hu v hv huv hnf
      rcases hQ_col u hu v hv huv with ha | hb
      · exfalso
        have hu42 := ((mem_signed42_iff hFa_valid).mp ((hQmem u).mp hu).1).2.1
        have hv42 := ((mem_signed42_iff hFa_valid).mp ((hQmem v).mp hv).1).2.1
        have huF := mem_filter.mp (mem_inter.mp ((hQmem u).mp hu).2).1
        have hvF := mem_filter.mp (mem_inter.mp ((hQmem v).mp hv).2).1
        have hne : z42 u ≠ z42 v := fun e => huv (z42_inj hu42 hv42 e)
        obtain ⟨_, ⟨d, hdS, hdEq⟩, _⟩ :=
          H.exact_tri a 0 (z42 u) (z42 v) huF.2.1.symm hne hvF.2.1.symm
            (by simpa using huF.2.2) ha (by simpa using hvF.2.2)
        have ⟨_, hd42, hdF⟩ := (mem_signed42_iff (H.validF a)).mp hdS
        have hd_eq : fold42 v u = fold42 d 0 := by
          have hsub : sub42 v u = d := z42_inj (sub42_lt hv42 hu42) hd42 ((z42_sub hv42 hu42).trans hdEq)
          rw [← hsub, fold42_sub42_zero hv42 hu42]
        exact hnf ((hFa_iff _).mpr (hd_eq ▸ hdF))
      · exact hb
    have hQ_pair : ∀ u ∈ Q ++ [], ∀ v ∈ Q ++ [], u ≠ v → fold42 v u ∉ sp.Fother := by
      intro u hu v hv huv hfo
      simp only [List.append_nil] at hu hv
      have hu42 := ((mem_signed42_iff hFa_valid).mp ((hQmem u).mp hu).1).2.1
      have hv42 := ((mem_signed42_iff hFa_valid).mp ((hQmem v).mp hv).1).2.1
      obtain ⟨c, hca, hcb, hdc⟩ := hFother _ hfo
      have hcol := hQ_col u hu v hv huv
      rw [hcol_fold hu42 hv42 huv, H.req c _ hdc] at hcol
      rcases hcol with e | e
      · exact hca e
      · exact hcb e
    have hQ_tri : ∀ u ∈ Q ++ [], ∀ v ∈ Q ++ [], ∀ w ∈ Q ++ [], u ≠ v → u ≠ w → v ≠ w →
        fold42 v u ∈ sp.Fa ∨ fold42 w u ∈ sp.Fa ∨ fold42 w v ∈ sp.Fa ∨
        (fold42 v u ∈ sp.Fb ∧ fold42 w u ∈ sp.Fb ∧ fold42 w v ∈ sp.Fb) := by
      intro u hu v hv w hw huv huw hvw
      simp only [List.append_nil] at hu hv hw
      by_cases h1 : fold42 v u ∈ sp.Fa; · exact Or.inl h1
      by_cases h2 : fold42 w u ∈ sp.Fa; · exact Or.inr (Or.inl h2)
      by_cases h3 : fold42 w v ∈ sp.Fa; · exact Or.inr (Or.inr (Or.inl h3))
      right; right; right
      have hu42 := ((mem_signed42_iff hFa_valid).mp ((hQmem u).mp hu).1).2.1
      have hv42 := ((mem_signed42_iff hFa_valid).mp ((hQmem v).mp hv).1).2.1
      have hw42 := ((mem_signed42_iff hFa_valid).mp ((hQmem w).mp hw).1).2.1
      have b1 := hQ_notFa_is_b u hu v hv huv h1
      have b2 := hQ_notFa_is_b v hv w hw hvw h3
      have b3 := hQ_notFa_is_b u hu w hw huw h2
      obtain ⟨⟨d1, hd1S, hd1Eq⟩, ⟨d2, hd2S, hd2Eq⟩, ⟨d3, hd3S, hd3Eq⟩⟩ :=
        H.exact_tri b (z42 u) (z42 v) (z42 w)
          (fun e => huv (z42_inj hu42 hv42 e))
          (fun e => hvw (z42_inj hv42 hw42 e))
          (fun e => huw (z42_inj hu42 hw42 e)) b1 b2 b3
      have toFb : ∀ {p q d : Nat}, p < 42 → q < 42 → d ∈ signed42 (Fs b) →
          z42 q - z42 p = z42 d → fold42 q p ∈ sp.Fb := by
        intro p q d hp hq hdS hdEq
        have ⟨_, hd42, hdF⟩ := (mem_signed42_iff (H.validF b)).mp hdS
        have hs : sub42 q p = d := z42_inj (sub42_lt hq hp) hd42 ((z42_sub hq hp).trans hdEq)
        have hf : fold42 q p = fold42 d 0 := by rw [← hs, fold42_sub42_zero hq hp]
        exact (hFb_iff _).mpr (hf ▸ hdF)
      exact ⟨toFb hu42 hv42 hd1S hd1Eq, toFb hu42 hw42 hd3S hd3Eq, toFb hv42 hw42 hd2S hd2Eq⟩
    have hres := degDfs_sound sp sFb sFa [] RCand RCand false Q hsp' hQsub
      (by simpa using hQnd) hQ_pair hQ_tri
    -- Helper: any r0 ∈ Fin 42 with z42 r0 ∈ Rz belongs to RCand!
    have mem_RCand : ∀ {r0 : Nat}, r0 < 42 → z42 r0 ∈ Rz → r0 ∈ RCand := by
      intro r0 hr42 hrR
      have hrY := mem_filter.mp (mem_sdiff.mp hrR).1
      have hrNotS := (mem_sdiff.mp hrR).2
      have hr0 : 0 < r0 := by
        by_contra h0'; have : r0 = 0 := by omega
        subst this; exact hrY.2.1 (by decide)
      have hnotFa : r0 ∉ sFa := fun h => hrNotS (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r0, h, rfl⟩))
      have hcol_r0 : h (z42 (fold42 r0 0)) = a := by
        have := hcol_fold (by omega : 0 < 42) hr42 (by omega)
        have h0' : z42 0 = 0 := by decide
        rw [h0', sub_zero] at this
        exact this.symm.trans hrY.2.2
      have hnotFb : fold42 r0 0 ∉ sp.Fb := fun h =>
        hab (hcol_r0.symm.trans (H.req b _ ((hFb_iff _).mp h)))
      have hnotFoth : fold42 r0 0 ∉ sp.Fother := fun h => by
        obtain ⟨c, hca, _, hdc⟩ := hFother _ h
        exact hca ((H.req c _ hdc).symm.trans hcol_r0)
      simp only [RCand, List.mem_filter, List.mem_range', Bool.and_eq_true, Bool.not_eq_true',
        elem_false]
      exact ⟨⟨r0 - 1, by omega, by omega⟩, ⟨hnotFa, hnotFb⟩, hnotFoth⟩
    -- Now split on Rz.card (0, 1, or ≥ 2)!
    by_cases hR0 : Rz.card = 0
    · have := hres.1; simp at this; omega
    · by_cases hR1 : Rz.card = 1
      · obtain ⟨r, hr⟩ := card_eq_one.mp hR1
        have hrR : r ∈ Rz := hr ▸ mem_singleton_self r
        have hrY := mem_filter.mp (mem_sdiff.mp hrR).1
        -- Case: does Q have a non-Fa edge?
        by_cases hhasB : ∃ u ∈ Q, ∃ v ∈ Q, u ≠ v ∧ fold42 v u ∉ sp.Fa
        · obtain ⟨u0, hu0, v0, hv0, huv0, hnf0⟩ := hhasB
          have hu042 := ((mem_signed42_iff hFa_valid).mp ((hQmem u0).mp hu0).1).2.1
          have hv042 := ((mem_signed42_iff hFa_valid).mp ((hQmem v0).mp hv0).1).2.1
          have hb_uv := hQ_notFa_is_b u0 hu0 v0 hv0 huv0 hnf0
          have hb_ur := h_not_a _ (mem_inter.mp ((hQmem u0).mp hu0).2).1 r (mem_sdiff.mp hrR).1
            (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2)) (Or.inr hrR)
          have hb_vr := h_not_a _ (mem_inter.mp ((hQmem v0).mp hv0).2).1 r (mem_sdiff.mp hrR).1
            (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem v0).mp hv0).2).2)) (Or.inr hrR)
          obtain ⟨_, _, ⟨d3, hd3S, hd3Eq⟩⟩ :=
            H.exact_tri b (z42 u0) (z42 v0) r
              (fun e => huv0 (z42_inj hu042 hv042 e))
              (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem v0).mp hv0).2).2))
              (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2))
              hb_uv hb_vr hb_ur
          have hd342 := ((mem_signed42_iff (H.validF b)).mp hd3S).2.1
          let r0 := add42 u0 d3
          have hr042 : r0 < 42 := add42_lt hu042 hd342
          have hr0_eq : z42 r0 = r := by rw [z42_add hu042 hd342, ← hd3Eq]; abel
          have hr0C : r0 ∈ RCand := mem_RCand hr042 (hr0_eq.symm ▸ hrR)
          have h1 := hres.2.1 r0 hr0C (Or.inr ⟨u0, hu0, v0, by simpa using hv0, huv0, hnf0⟩)
          have hjoin : ∀ u ∈ Q, ∀ v ∈ Q ++ [], u ≠ v → fold42 v u ∉ sp.Fa →
              fold42 v u ∈ sp.Fb ∧ sub42 r0 u ∈ sFb ∧ sub42 r0 v ∈ sFb := by
            intro u hu v hv huv hnf
            simp only [List.append_nil] at hv
            have hu42 := ((mem_signed42_iff hFa_valid).mp ((hQmem u).mp hu).1).2.1
            have hv42 := ((mem_signed42_iff hFa_valid).mp ((hQmem v).mp hv).1).2.1
            have h1' := hQ_notFa_is_b u hu v hv huv hnf
            have h2' := h_not_a _ (mem_inter.mp ((hQmem v).mp hv).2).1 r (mem_sdiff.mp hrR).1
              (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem v).mp hv).2).2)) (Or.inr hrR)
            have h3' := h_not_a _ (mem_inter.mp ((hQmem u).mp hu).2).1 r (mem_sdiff.mp hrR).1
              (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem u).mp hu).2).2)) (Or.inr hrR)
            obtain ⟨⟨e1, he1S, he1Eq⟩, ⟨e2, he2S, he2Eq⟩, ⟨e3, he3S, he3Eq⟩⟩ :=
              H.exact_tri b (z42 u) (z42 v) r
                (fun e => huv (z42_inj hu42 hv42 e))
                (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem v).mp hv).2).2))
                (fun e => (mem_sdiff.mp hrR).2 (e ▸ (mem_inter.mp ((hQmem u).mp hu).2).2)) h1' h2' h3'
            have he142 := ((mem_signed42_iff (H.validF b)).mp he1S).2.1
            have he242 := ((mem_signed42_iff (H.validF b)).mp he2S).2.1
            have he342 := ((mem_signed42_iff (H.validF b)).mp he3S).2.1
            have hs1 : sub42 v u = e1 := z42_inj (sub42_lt hv42 hu42) he142 ((z42_sub hv42 hu42).trans he1Eq)
            have hs2 : sub42 r0 v = e2 := z42_inj (sub42_lt hr042 hv42) he242 ((z42_sub hr042 hv42).trans (hr0_eq.symm ▸ he2Eq))
            have hs3 : sub42 r0 u = e3 := z42_inj (sub42_lt hr042 hu42) he342 ((z42_sub hr042 hu42).trans (hr0_eq.symm ▸ he3Eq))
            refine ⟨?_, hs3 ▸ (hsFb_iff e3).mpr he3S, hs2 ▸ (hsFb_iff e2).mpr he2S⟩
            have hf1 : fold42 v u = fold42 e1 0 := by rw [← hs1, fold42_sub42_zero hv42 hu42]
            exact (hFb_iff _).mpr (hf1 ▸ ((mem_signed42_iff (H.validF b)).mp he1S).2.2)
          have hle := h1 hjoin
          simp at hle; omega
        · -- Q has NO b-edges -> Qz ∪ {0} is an a-clique! So Qz.card ≤ 2 -> Y.card ≤ 3 ≤ sp.bound!
          have hQa : IsClique h {a} (insert 0 Qz) := by
            intro x hx y hy hxy
            simp only [mem_insert] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · exact absurd rfl hxy
            · have hyF := mem_filter.mp (mem_inter.mp hy).1
              simpa using hyF.2.2
            · have hxF := mem_filter.mp (mem_inter.mp hx).1
              have hne : -x ≠ 0 := neg_ne_zero.mpr hxF.2.1
              simpa [H.symm _ hxF.2.1] using hxF.2.2
            · have hxS := (mem_inter.mp hx).2; rw [List.mem_toFinset, List.mem_map] at hxS
              have hyS := (mem_inter.mp hy).2; rw [List.mem_toFinset, List.mem_map] at hyS
              obtain ⟨u, huS, rfl⟩ := hxS; obtain ⟨v, hvS, rfl⟩ := hyS
              have huQ : u ∈ Q := (hQmem u).mpr ⟨huS, hx⟩
              have hvQ : v ∈ Q := (hQmem v).mpr ⟨hvS, hy⟩
              have huv : u ≠ v := fun e => hxy (by rw [e])
              have hfa : fold42 v u ∈ sp.Fa := by
                by_contra hnf; exact hhasB ⟨u, huQ, v, hvQ, huv, hnf⟩
              have hu42 := ((mem_signed42_iff hFa_valid).mp huS).2.1
              have hv42 := ((mem_signed42_iff hFa_valid).mp hvS).2.1
              rw [mem_singleton, hcol_fold hu42 hv42 huv]
              exact H.req a _ ((hFa_iff _).mp hfa)
          have h0notQ : (0 : ZMod 546) ∉ Qz := fun h => (mem_filter.mp (mem_inter.mp h).1).2.1 rfl
          have hle3 := hmonoA _ hQa
          rw [card_insert_of_notMem h0notQ] at hle3
          omega
      · -- Case Rz.card ≥ 2
        by_cases hQ0 : Qz.card = 0
        · omega
        · have hQne : Q ≠ [] := by intro e; rw [e] at hQlen; simp at hQlen; omega
          obtain ⟨r1, hr1, r2, hr2, h12⟩ : ∃ r1 ∈ Rz, ∃ r2 ∈ Rz, r1 ≠ r2 := by
            obtain ⟨r1, hr1⟩ := card_pos.mp (by omega : 0 < Rz.card)
            obtain ⟨r2, hr2⟩ := card_pos.mp (by rw [card_erase_of_mem hr1]; omega : 0 < (Rz.erase r1).card)
            exact ⟨r1, hr1, r2, (mem_erase.mp hr2).2, (mem_erase.mp hr2).1.symm⟩
          -- Every r ∈ Rz lies in RCand and satisfies sub42 r u ∈ sFb for ALL u ∈ Q!
          have hR_in_cand : ∀ r ∈ Rz, ∃ r0 ∈ RCand, r = z42 r0 ∧ ∀ u ∈ Q, sub42 r0 u ∈ sFb := by
            intro r hr
            obtain ⟨r', hr', hrr'⟩ : ∃ r' ∈ Rz, r ≠ r' := by
              by_cases e : r = r1
              · exact ⟨r2, hr2, e ▸ h12⟩
              · exact ⟨r1, hr1, e⟩
            obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil Q hQne
            have hu042 := ((mem_signed42_iff hFa_valid).mp ((hQmem u0).mp hu0).1).2.1
            have hb_ur := h_not_a _ (mem_inter.mp ((hQmem u0).mp hu0).2).1 r (mem_sdiff.mp hr).1
              (fun e => (mem_sdiff.mp hr).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2)) (Or.inr hr)
            have hb_rr' := h_not_a r (mem_sdiff.mp hr).1 r' (mem_sdiff.mp hr').1 hrr' (Or.inl hr)
            have hb_ur' := h_not_a _ (mem_inter.mp ((hQmem u0).mp hu0).2).1 r' (mem_sdiff.mp hr').1
              (fun e => (mem_sdiff.mp hr').2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2)) (Or.inr hr')
            obtain ⟨⟨d1, hd1S, hd1Eq⟩, _, _⟩ :=
              H.exact_tri b (z42 u0) r r'
                (fun e => (mem_sdiff.mp hr).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2))
                hrr'
                (fun e => (mem_sdiff.mp hr').2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2))
                hb_ur hb_rr' hb_ur'
            have hd142 := ((mem_signed42_iff (H.validF b)).mp hd1S).2.1
            let r0 := add42 u0 d1
            have hr042 : r0 < 42 := add42_lt hu042 hd142
            have hr0_eq : z42 r0 = r := by rw [z42_add hu042 hd142, ← hd1Eq]; abel
            refine ⟨r0, mem_RCand hr042 (hr0_eq.symm ▸ hr), hr0_eq.symm, ?_⟩
            intro u hu
            have hu42 := ((mem_signed42_iff hFa_valid).mp ((hQmem u).mp hu).1).2.1
            have hb1 := h_not_a _ (mem_inter.mp ((hQmem u).mp hu).2).1 r (mem_sdiff.mp hr).1
              (fun e => (mem_sdiff.mp hr).2 (e ▸ (mem_inter.mp ((hQmem u).mp hu).2).2)) (Or.inr hr)
            have hb2 := h_not_a _ (mem_inter.mp ((hQmem u).mp hu).2).1 r' (mem_sdiff.mp hr').1
              (fun e => (mem_sdiff.mp hr').2 (e ▸ (mem_inter.mp ((hQmem u).mp hu).2).2)) (Or.inr hr')
            obtain ⟨⟨e1, he1S, he1Eq⟩, _, _⟩ :=
              H.exact_tri b (z42 u) r r'
                (fun e => (mem_sdiff.mp hr).2 (e ▸ (mem_inter.mp ((hQmem u).mp hu).2).2))
                hrr'
                (fun e => (mem_sdiff.mp hr').2 (e ▸ (mem_inter.mp ((hQmem u).mp hu).2).2))
                hb1 hb_rr' hb2
            have he142 := ((mem_signed42_iff (H.validF b)).mp he1S).2.1
            have hs : sub42 r0 u = e1 := z42_inj (sub42_lt hr042 hu42) he142 ((z42_sub hr042 hu42).trans (hr0_eq.symm ▸ he1Eq))
            exact hs ▸ (hsFb_iff e1).mpr he1S
          let cand := RCand.filter fun r0 => Q.all fun u => sFb.elem (sub42 r0 u)
          have hcand_lt : ∀ x ∈ cand, x < 42 := by
            intro x hx
            have hxR := (List.mem_filter.mp hx).1
            have hxr := (List.mem_filter.mp hxR).1
            rw [List.mem_range'] at hxr; omega
          have hR_cl_sFb : ∀ p1 ∈ Rz, ∀ p2 ∈ Rz, p1 ≠ p2 → ∃ d ∈ sFb, p2 - p1 = z42 d := by
            intro p1 hp1 p2 hp2 hp12
            obtain ⟨u0, hu0⟩ := List.exists_mem_of_ne_nil Q hQne
            have hb1 := h_not_a _ (mem_inter.mp ((hQmem u0).mp hu0).2).1 p1 (mem_sdiff.mp hp1).1
              (fun e => (mem_sdiff.mp hp1).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2)) (Or.inr hp1)
            have hb2 := h_not_a p1 (mem_sdiff.mp hp1).1 p2 (mem_sdiff.mp hp2).1 hp12 (Or.inl hp1)
            have hb3 := h_not_a _ (mem_inter.mp ((hQmem u0).mp hu0).2).1 p2 (mem_sdiff.mp hp2).1
              (fun e => (mem_sdiff.mp hp2).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2)) (Or.inr hp2)
            obtain ⟨_, ⟨d, hdS, hdEq⟩, _⟩ :=
              H.exact_tri b (z42 u0) p1 p2
                (fun e => (mem_sdiff.mp hp1).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2))
                hp12
                (fun e => (mem_sdiff.mp hp2).2 (e ▸ (mem_inter.mp ((hQmem u0).mp hu0).2).2))
                hb1 hb2 hb3
            exact ⟨d, (hsFb_iff d).mpr hdS, hdEq⟩
          have hR_le_max : Rz.card ≤ maxBClique42 sFb cand := by
            apply maxBClique42_sound hcand_lt _ hR_cl_sFb
              (fun d hd => ((mem_signed42_iff hFb_valid).mp hd).2.1) hRz_le3
            intro r hr
            obtain ⟨r0, hr0C, hr0Eq, hr0Q⟩ := hR_in_cand r hr
            refine ⟨r0, ?_, hr0Eq⟩
            simp only [cand, List.mem_filter, List.all_eq_true, elem_true]
            exact ⟨hr0C, hr0Q⟩
          have h2 := hres.2.2 cand (fun r0 hr0 => by
            simp only [cand, List.mem_filter, List.all_eq_true, elem_true] at hr0
            exact hr0) (by simpa using hQne)
          simp at h2
          omega

/-! ### Section 2.3: Triangle-Component Theorem & Closed-Invariant Theorem (`connBundle`) -/

private def TriConnected (h : ZMod 546 → Fin 5) (a b : Fin 5) (S : Finset (ZMod 546)) : Prop :=
  ∀ W : Finset (ZMod 546), W ⊆ S → W.Nonempty → W ≠ S →
    ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      ((h (y - x) = a ∧ h (z - y) = a ∧ h (z - x) = a) ∨
       (h (y - x) = b ∧ h (z - y) = b ∧ h (z - x) = b)) ∧
      (x ∈ W ∨ y ∈ W ∨ z ∈ W) ∧ (x ∉ W ∨ y ∉ W ∨ z ∉ W)

/-- Any `{a,b}`-clique of size `≥ r + 1` (`r ≥ 6`, `mono ≤ 3`) contains either a
triangle-connected subset of size `≥ r + 1`, or (only when `r = 6`, `m_a = m_b = 3`)
a triangle-connected 6-subset split into an `a`-triangle and a `b`-triangle. -/
private theorem triangle_component_dichotomy {h Fs} (_H : CyclicSpec h Fs) {a b : Fin 5} (hab : a ≠ b)
    {ma mb r : Nat} (hma : ma ≤ 3) (hmb : mb ≤ 3) (hr6 : 6 ≤ r)
    (hBma : ∀ Y, IsClique h {a} Y → Y.card ≤ ma)
    (hBmb : ∀ Y, IsClique h {b} Y → Y.card ≤ mb)
    {X : Finset (ZMod 546)} (hX : IsClique h {a, b} X) (hbig : r + 1 ≤ X.card) :
    (∃ Z ⊆ X, TriConnected h a b Z ∧ r + 1 ≤ Z.card) ∨
    (r = 6 ∧ ma = 3 ∧ mb = 3 ∧
      ∃ Z ⊆ X, TriConnected h a b Z ∧ Z.card = 6 ∧
        ∃ T1 T2 : Finset (ZMod 546), T1 ⊆ Z ∧ T2 ⊆ Z ∧ Disjoint T1 T2 ∧
          T1.card = 3 ∧ T2.card = 3 ∧ IsClique h {a} T1 ∧ IsClique h {b} T2) := by
  classical
  -- Step 1: X has a monochromatic triangle (since R(3,3) = 6 ≤ 7 ≤ X.card)!
  have hhasTri : ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      ((h (v - u) = a ∧ h (w - v) = a ∧ h (w - u) = a) ∨
       (h (v - u) = b ∧ h (w - v) = b ∧ h (w - u) = b)) := by
    by_contra hno
    push Not at hno
    -- If X has no monochromatic triangle, then X.card ≤ 5!
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < X.card)
    have hsum := clique_deg_sum hX hx
    rw [sum_pair hab] at hsum
    have hda : (X.filter fun y => y ≠ x ∧ h (y - x) = a).card ≤ 2 := by
      let Na := X.filter fun y => y ≠ x ∧ h (y - x) = a
      have hcl : IsClique h {b} Na := by
        intro u hu v hv huv
        have huF := mem_filter.mp hu; have hvF := mem_filter.mp hv
        have hc := hX u huF.1 v hvF.1 huv
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with ha' | hb'
        · exfalso; exact (hno x hx u huF.1 v hvF.1 huF.2.1.symm huv hvF.2.1.symm).1 huF.2.2 ha' hvF.2.2
        · exact mem_singleton.mpr hb'
      by_contra hgt
      change ¬ Na.card ≤ 2 at hgt
      obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ :
          ∃ u ∈ Na, ∃ v ∈ Na, ∃ w ∈ Na, u ≠ v ∧ v ≠ w ∧ u ≠ w := by
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < Na.card)
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < (Na.erase u).card)
        obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hv, card_erase_of_mem hu]; omega : 0 < ((Na.erase u).erase v).card)
        exact ⟨u, hu, v, (mem_erase.mp hv).2, w, (mem_erase.mp (mem_erase.mp hw).2).2,
          (mem_erase.mp hv).1.symm, (mem_erase.mp hw).1.symm, (mem_erase.mp (mem_erase.mp hw).2).1.symm⟩
      exact (hno u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 huv hvw huw).2
        (mem_singleton.mp (hcl u hu v hv huv)) (mem_singleton.mp (hcl v hv w hw hvw)) (mem_singleton.mp (hcl u hu w hw huw))
    have hdb : (X.filter fun y => y ≠ x ∧ h (y - x) = b).card ≤ 2 := by
      let Nb := X.filter fun y => y ≠ x ∧ h (y - x) = b
      have hcl : IsClique h {a} Nb := by
        intro u hu v hv huv
        have huF := mem_filter.mp hu; have hvF := mem_filter.mp hv
        have hc := hX u huF.1 v hvF.1 huv
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with ha' | hb'
        · exact mem_singleton.mpr ha'
        · exfalso; exact (hno x hx u huF.1 v hvF.1 huF.2.1.symm huv hvF.2.1.symm).2 huF.2.2 hb' hvF.2.2
      by_contra hgt
      change ¬ Nb.card ≤ 2 at hgt
      obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw⟩ :
          ∃ u ∈ Nb, ∃ v ∈ Nb, ∃ w ∈ Nb, u ≠ v ∧ v ≠ w ∧ u ≠ w := by
        obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < Nb.card)
        obtain ⟨v, hv⟩ := card_pos.mp (by rw [card_erase_of_mem hu]; omega : 0 < (Nb.erase u).card)
        obtain ⟨w, hw⟩ := card_pos.mp (by rw [card_erase_of_mem hv, card_erase_of_mem hu]; omega : 0 < ((Nb.erase u).erase v).card)
        exact ⟨u, hu, v, (mem_erase.mp hv).2, w, (mem_erase.mp (mem_erase.mp hw).2).2,
          (mem_erase.mp hv).1.symm, (mem_erase.mp hw).1.symm, (mem_erase.mp (mem_erase.mp hw).2).1.symm⟩
      exact (hno u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 huv hvw huw).1
        (mem_singleton.mp (hcl u hu v hv huv)) (mem_singleton.mp (hcl v hv w hw hvw)) (mem_singleton.mp (hcl u hu w hw huw))
    omega
  -- Step 2: Pick a MAXIMAL triangle-connected subset Z ⊆ X containing a monochromatic triangle!
  let cands := X.powerset.filter fun Z =>
    TriConnected h a b Z ∧
    ∃ u ∈ Z, ∃ v ∈ Z, ∃ w ∈ Z, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      ((h (v - u) = a ∧ h (w - v) = a ∧ h (w - u) = a) ∨
       (h (v - u) = b ∧ h (w - v) = b ∧ h (w - u) = b))
  have hcands_ne : cands.Nonempty := by
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw, htri⟩ := hhasTri
    refine ⟨{u, v, w}, mem_filter.mpr ⟨mem_powerset.mpr (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption), ?_, u, by simp, v, by simp, w, by simp, huv, hvw, huw, htri⟩⟩
    intro W hW hWne hWneq
    refine ⟨u, by simp, v, by simp, w, by simp, huv, hvw, huw, htri, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := hWne; have := hW ht; simp at this; rcases this with rfl|rfl|rfl <;> tauto
    · by_contra hall; push Not at hall
      apply hWneq; apply subset_antisymm hW
      intro t ht; simp at ht; rcases ht with rfl|rfl|rfl <;> tauto
  obtain ⟨Z, hZc, hZmax⟩ := exists_max_image cands Finset.card hcands_ne
  have hZsub : Z ⊆ X := mem_powerset.mp (mem_filter.mp hZc).1
  have hZconn : TriConnected h a b Z := (mem_filter.mp hZc).2.1
  have hZtri := (mem_filter.mp hZc).2.2
  -- Maximality says: NO monochromatic {a,b}-triangle in X intersects BOTH Z and X \ Z!
  have hnoCross : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → y ≠ z → x ≠ z →
      ((h (y - x) = a ∧ h (z - y) = a ∧ h (z - x) = a) ∨
       (h (y - x) = b ∧ h (z - y) = b ∧ h (z - x) = b)) →
      (x ∈ Z ∨ y ∈ Z ∨ z ∈ Z) → x ∈ Z ∧ y ∈ Z ∧ z ∈ Z := by
    intro x hx y hy z hz hxy hyz hxz htri hin
    by_contra hnot
    let Z' := Z ∪ {x, y, z}
    have hZ'sub : Z' ⊆ X := union_subset hZsub (by intro t ht; simp at ht; rcases ht with rfl|rfl|rfl <;> assumption)
    have hZ'conn : TriConnected h a b Z' := by
      intro W hW hWne hWneq
      by_cases hWZ : (W ∩ Z).Nonempty
      · by_cases hZinW : Z ⊆ W
        · refine ⟨x, by simp [Z'], y, by simp [Z'], z, by simp [Z'], hxy, hyz, hxz, htri, ?_, ?_⟩
          · rcases hin with h | h | h
            · exact Or.inl (hZinW h)
            · exact Or.inr (Or.inl (hZinW h))
            · exact Or.inr (Or.inr (hZinW h))
          · by_contra hall; push Not at hall
            apply hWneq; apply subset_antisymm hW
            intro t ht; simp only [Z', mem_union, mem_insert, mem_singleton] at ht
            rcases ht with h | rfl | rfl | rfl
            · exact hZinW h
            · exact hall.1
            · exact hall.2.1
            · exact hall.2.2
        · have hne : W ∩ Z ≠ Z := fun e => hZinW (e ▸ inter_subset_left)
          obtain ⟨p, hp, q, hq, s, hs, hpq, hqs, hps, ht, h1, h2⟩ := hZconn (W ∩ Z) inter_subset_right hWZ hne
          refine ⟨p, mem_union_left _ hp, q, mem_union_left _ hq, s, mem_union_left _ hs, hpq, hqs, hps, ht, ?_, ?_⟩
          · rcases h1 with h|h|h <;> simp [(mem_inter.mp h).1]
          · rcases h2 with h|h|h
            · left; intro hw; exact h (mem_inter.mpr ⟨hw, hp⟩)
            · right; left; intro hw; exact h (mem_inter.mpr ⟨hw, hq⟩)
            · right; right; intro hw; exact h (mem_inter.mpr ⟨hw, hs⟩)
      · -- W ∩ Z = ∅, so W ⊆ {x, y, z}!
        refine ⟨x, by simp [Z'], y, by simp [Z'], z, by simp [Z'], hxy, hyz, hxz, htri, ?_, ?_⟩
        · obtain ⟨t, ht⟩ := hWne
          have ht' := hW ht
          simp only [Z', mem_union, mem_insert, mem_singleton] at ht'
          rcases ht' with hZ' | rfl | rfl | rfl
          · exact (hWZ ⟨t, mem_inter.mpr ⟨ht, hZ'⟩⟩).elim
          · exact Or.inl ht
          · exact Or.inr (Or.inl ht)
          · exact Or.inr (Or.inr ht)
        · rcases hin with h | h | h
          · left; intro hw; exact hWZ ⟨x, mem_inter.mpr ⟨hw, h⟩⟩
          · right; left; intro hw; exact hWZ ⟨y, mem_inter.mpr ⟨hw, h⟩⟩
          · right; right; intro hw; exact hWZ ⟨z, mem_inter.mpr ⟨hw, h⟩⟩
    have hZ'tri : ∃ u ∈ Z', ∃ v ∈ Z', ∃ w ∈ Z', u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
        ((h (v - u) = a ∧ h (w - v) = a ∧ h (w - u) = a) ∨
         (h (v - u) = b ∧ h (w - v) = b ∧ h (w - u) = b)) :=
      ⟨x, by simp [Z'], y, by simp [Z'], z, by simp [Z'], hxy, hyz, hxz, htri⟩
    have hZ'c : Z' ∈ cands := mem_filter.mpr ⟨mem_powerset.mpr hZ'sub, hZ'conn, hZ'tri⟩
    have hle := hZmax Z' hZ'c
    have hgt : Z.card < Z'.card := by
      apply card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨subset_union_left, fun e => hnot ⟨?_, ?_, ?_⟩⟩
      · rw [e]; simp [Z']
      · rw [e]; simp [Z']
      · rw [e]; simp [Z']
    omega
  -- Step 3: Split on |X \ Z|!
  by_cases hZbig : r + 1 ≤ Z.card
  · exact Or.inl ⟨Z, hZsub, hZconn, hZbig⟩
  let Out := X \ Z
  have hXsplit : X.card = Z.card + Out.card := by
    have := card_sdiff_add_card_eq_card hZsub
    change Out.card + Z.card = X.card at this
    omega
  have hOut_ne : Out.Nonempty := card_pos.mp (by omega)
  -- Helper: any p ∈ Out partitions Z into a-nbrs (b-clique!) and b-nbrs (a-clique!)
  have out_part : ∀ p ∈ Out,
      IsClique h {b} (Z.filter fun z => h (z - p) = a) ∧
      IsClique h {a} (Z.filter fun z => h (z - p) = b) := by
    intro p hp
    have hpX := (mem_sdiff.mp hp).1; have hpZ := (mem_sdiff.mp hp).2
    constructor
    · intro u hu v hv huv
      have huF := mem_filter.mp hu; have hvF := mem_filter.mp hv
      have hc := hX u (hZsub huF.1) v (hZsub hvF.1) huv
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with ha' | hb'
      · exfalso
        have hpu : p ≠ u := fun e => hpZ (e ▸ huF.1)
        have hpv : p ≠ v := fun e => hpZ (e ▸ hvF.1)
        exact hpZ (hnoCross p hpX u (hZsub huF.1) v (hZsub hvF.1) hpu huv hpv (Or.inl ⟨huF.2, ha', hvF.2⟩) (Or.inr (Or.inl huF.1))).1
      · exact mem_singleton.mpr hb'
    · intro u hu v hv huv
      have huF := mem_filter.mp hu; have hvF := mem_filter.mp hv
      have hc := hX u (hZsub huF.1) v (hZsub hvF.1) huv
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with ha' | hb'
      · exact mem_singleton.mpr ha'
      · exfalso
        have hpu : p ≠ u := fun e => hpZ (e ▸ huF.1)
        have hpv : p ≠ v := fun e => hpZ (e ▸ hvF.1)
        exact hpZ (hnoCross p hpX u (hZsub huF.1) v (hZsub hvF.1) hpu huv hpv (Or.inr ⟨huF.2, hb', hvF.2⟩) (Or.inr (Or.inl huF.1))).1
  -- Case |Out| = 1:
  by_cases hOut1 : Out.card = 1
  · obtain ⟨p, hpEq⟩ := card_eq_one.mp hOut1
    have hp : p ∈ Out := hpEq ▸ mem_singleton_self p
    have hpX := (mem_sdiff.mp hp).1; have hpZ := (mem_sdiff.mp hp).2
    let Za := Z.filter fun z => h (z - p) = a
    let Zb := Z.filter fun z => h (z - p) = b
    have hdisj : Disjoint Za Zb := Finset.disjoint_left.mpr fun z h1 h2 =>
      hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hunion : Za ∪ Zb = Z := by
      ext z; simp only [Za, Zb, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hz
        have hpz : p ≠ z := fun e => hpZ (e ▸ hz)
        have hc := hX p hpX z (hZsub hz) hpz
        simp only [mem_insert, mem_singleton] at hc
        rcases hc with ha' | hb'
        · exact Or.inl ⟨hz, ha'⟩
        · exact Or.inr ⟨hz, hb'⟩
    have hZcard : Z.card = Za.card + Zb.card := by rw [← hunion, card_union_of_disjoint hdisj]
    have ⟨hZa_cl, hZb_cl⟩ := out_part p hp
    have hZa_le : Za.card ≤ mb := hBmb Za hZa_cl
    have hZb_le : Zb.card ≤ ma := hBma Zb hZb_cl
    -- X.card = Z.card + 1 ≤ ma + mb + 1 ≤ 7, and r + 1 ≤ X.card!
    right
    refine ⟨by omega, by omega, by omega, Z, hZsub, hZconn, by omega, Zb, Za,
      filter_subset _ _, filter_subset _ _, hdisj.symm, by omega, by omega, hZb_cl, hZa_cl⟩
  · -- Case |Out| ≥ 2: prove X.card ≤ 6, contradicting r + 1 ≥ 7!
    exfalso
    -- WLOG Z contains an a-triangle or b-triangle; handle symmetrically!
    have handle_color : ∀ (c1 c2 : Fin 5) (m1 m2 : Nat), c1 ≠ c2 → m1 ≤ 3 → m2 ≤ 3 →
        (∀ Y, IsClique h {c1} Y → Y.card ≤ m1) →
        (∀ Y, IsClique h {c2} Y → Y.card ≤ m2) →
        (∀ x ∈ X, ∀ y ∈ X, x ≠ y → h (y - x) = c1 ∨ h (y - x) = c2) →
        (∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, x ≠ y → y ≠ z → x ≠ z →
          ((h (y - x) = c1 ∧ h (z - y) = c1 ∧ h (z - x) = c1) ∨
           (h (y - x) = c2 ∧ h (z - y) = c2 ∧ h (z - x) = c2)) →
          (x ∈ Z ∨ y ∈ Z ∨ z ∈ Z) → x ∈ Z ∧ y ∈ Z ∧ z ∈ Z) →
        (∃ u ∈ Z, ∃ v ∈ Z, ∃ w ∈ Z, u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
          h (v - u) = c1 ∧ h (w - v) = c1 ∧ h (w - u) = c1) → False := by
      intro c1 c2 m1 m2 hc12 hm1 hm2 hBm1 hBm2 hX2 hnc ⟨u, hu, v, hv, w, hw, huv, hvw, huw, h1, h2, h3⟩
      -- Every p ∈ Out sends at most 1 c1-edge to {u,v,w} -> at least 2 c2-edges!
      have two_c2 : ∀ p ∈ Out, (h (u - p) = c2 ∧ h (v - p) = c2) ∨
          (h (u - p) = c2 ∧ h (w - p) = c2) ∨ (h (v - p) = c2 ∧ h (w - p) = c2) := by
        intro p hp
        have hpX := (mem_sdiff.mp hp).1; have hpZ := (mem_sdiff.mp hp).2
        have hpu : p ≠ u := fun e => hpZ (e ▸ hu)
        have hpv : p ≠ v := fun e => hpZ (e ▸ hv)
        have hpw : p ≠ w := fun e => hpZ (e ▸ hw)
        have cu := hX2 p hpX u (hZsub hu) hpu
        have cv := hX2 p hpX v (hZsub hv) hpv
        have cw := hX2 p hpX w (hZsub hw) hpw
        rcases cu with cu | cu <;> rcases cv with cv | cv <;> rcases cw with cw | cw
        · exact (hpZ (hnc p hpX u (hZsub hu) v (hZsub hv) hpu huv hpv (Or.inl ⟨cu, h1, cv⟩) (Or.inr (Or.inl hu))).1).elim
        · exact (hpZ (hnc p hpX u (hZsub hu) v (hZsub hv) hpu huv hpv (Or.inl ⟨cu, h1, cv⟩) (Or.inr (Or.inl hu))).1).elim
        · exact (hpZ (hnc p hpX u (hZsub hu) w (hZsub hw) hpu huw hpw (Or.inl ⟨cu, h3, cw⟩) (Or.inr (Or.inl hu))).1).elim
        · exact Or.inr (Or.inr ⟨cv, cw⟩)
        · exact (hpZ (hnc p hpX v (hZsub hv) w (hZsub hw) hpv hvw hpw (Or.inl ⟨cv, h2, cw⟩) (Or.inr (Or.inl hv))).1).elim
        · exact Or.inr (Or.inl ⟨cu, cw⟩)
        · exact Or.inl ⟨cu, cv⟩
        · exact Or.inl ⟨cu, cv⟩
      -- Therefore any two distinct p, q ∈ Out share a c2-neighbor in {u, v, w}, so edge (p, q) MUST be c1!
      have hOut_cl : IsClique h {c1} Out := by
        intro p hp q hq hpq
        have hpX := (mem_sdiff.mp hp).1; have hpZ := (mem_sdiff.mp hp).2
        have hqX := (mem_sdiff.mp hq).1; have hqZ := (mem_sdiff.mp hq).2
        rcases hX2 p hpX q hqX hpq with hc1 | hc2
        · exact mem_singleton.mpr hc1
        · exfalso
          have kill : ∀ t ∈ Z, h (t - p) = c2 → h (t - q) = c2 → False := by
            intro t ht hpt hqt
            have hpt' : p ≠ t := fun e => hpZ (e ▸ ht)
            have hqt' : q ≠ t := fun e => hqZ (e ▸ ht)
            exact hpZ (hnc p hpX q hqX t (hZsub ht) hpq hqt' hpt' (Or.inr ⟨hc2, hqt, hpt⟩) (Or.inr (Or.inr ht))).1
          rcases two_c2 p hp with ⟨p1, p2⟩ | ⟨p1, p3⟩ | ⟨p2, p3⟩ <;>
          rcases two_c2 q hq with ⟨q1, q2⟩ | ⟨q1, q3⟩ | ⟨q2, q3⟩
          · exact kill u hu p1 q1
          · exact kill u hu p1 q1
          · exact kill v hv p2 q2
          · exact kill u hu p1 q1
          · exact kill u hu p1 q1
          · exact kill w hw p3 q3
          · exact kill v hv p2 q2
          · exact kill w hw p3 q3
          · exact kill v hv p2 q2
      have hOut_le : Out.card ≤ m1 := hBm1 Out hOut_cl
      -- Case Out.card = 3: Out is a c1-triangle -> Z is ALSO a c1-clique (≤ 3) -> X.card ≤ 6!
      by_cases hOut3 : Out.card = 3
      · obtain ⟨p1, hp1, p2, hp2, p3, hp3, h12, h23, h13⟩ :
            ∃ p1 ∈ Out, ∃ p2 ∈ Out, ∃ p3 ∈ Out, p1 ≠ p2 ∧ p2 ≠ p3 ∧ p1 ≠ p3 := by
          obtain ⟨p1, hp1⟩ := card_pos.mp (by omega : 0 < Out.card)
          obtain ⟨p2, hp2⟩ := card_pos.mp (by rw [card_erase_of_mem hp1]; omega : 0 < (Out.erase p1).card)
          obtain ⟨p3, hp3⟩ := card_pos.mp (by rw [card_erase_of_mem hp2, card_erase_of_mem hp1]; omega : 0 < ((Out.erase p1).erase p2).card)
          exact ⟨p1, hp1, p2, (mem_erase.mp hp2).2, p3, (mem_erase.mp (mem_erase.mp hp3).2).2,
            (mem_erase.mp hp2).1.symm, (mem_erase.mp hp3).1.symm, (mem_erase.mp (mem_erase.mp hp3).2).1.symm⟩
        have e12 : h (p2 - p1) = c1 := mem_singleton.mp (hOut_cl p1 hp1 p2 hp2 h12)
        have e23 : h (p3 - p2) = c1 := mem_singleton.mp (hOut_cl p2 hp2 p3 hp3 h23)
        have e13 : h (p3 - p1) = c1 := mem_singleton.mp (hOut_cl p1 hp1 p3 hp3 h13)
        have z_two_c2 : ∀ z ∈ Z, (h (p1 - z) = c2 ∧ h (p2 - z) = c2) ∨
            (h (p1 - z) = c2 ∧ h (p3 - z) = c2) ∨ (h (p2 - z) = c2 ∧ h (p3 - z) = c2) := by
          intro z hz
          have hz1 : z ≠ p1 := fun e => (mem_sdiff.mp hp1).2 (e ▸ hz)
          have hz2 : z ≠ p2 := fun e => (mem_sdiff.mp hp2).2 (e ▸ hz)
          have hz3 : z ≠ p3 := fun e => (mem_sdiff.mp hp3).2 (e ▸ hz)
          have c_1 := hX2 z (hZsub hz) p1 (mem_sdiff.mp hp1).1 hz1
          have c_2 := hX2 z (hZsub hz) p2 (mem_sdiff.mp hp2).1 hz2
          have c_3 := hX2 z (hZsub hz) p3 (mem_sdiff.mp hp3).1 hz3
          rcases c_1 with c_1 | c_1 <;> rcases c_2 with c_2 | c_2 <;> rcases c_3 with c_3 | c_3
          · exact ((mem_sdiff.mp hp1).2 (hnc z (hZsub hz) p1 (mem_sdiff.mp hp1).1 p2 (mem_sdiff.mp hp2).1 hz1 h12 hz2 (Or.inl ⟨c_1, e12, c_2⟩) (Or.inl hz)).2.1).elim
          · exact ((mem_sdiff.mp hp1).2 (hnc z (hZsub hz) p1 (mem_sdiff.mp hp1).1 p2 (mem_sdiff.mp hp2).1 hz1 h12 hz2 (Or.inl ⟨c_1, e12, c_2⟩) (Or.inl hz)).2.1).elim
          · exact ((mem_sdiff.mp hp1).2 (hnc z (hZsub hz) p1 (mem_sdiff.mp hp1).1 p3 (mem_sdiff.mp hp3).1 hz1 h13 hz3 (Or.inl ⟨c_1, e13, c_3⟩) (Or.inl hz)).2.1).elim
          · exact Or.inr (Or.inr ⟨c_2, c_3⟩)
          · exact ((mem_sdiff.mp hp2).2 (hnc z (hZsub hz) p2 (mem_sdiff.mp hp2).1 p3 (mem_sdiff.mp hp3).1 hz2 h23 hz3 (Or.inl ⟨c_2, e23, c_3⟩) (Or.inl hz)).2.1).elim
          · exact Or.inr (Or.inl ⟨c_1, c_3⟩)
          · exact Or.inl ⟨c_1, c_2⟩
          · exact Or.inl ⟨c_1, c_2⟩
        have hZ_cl : IsClique h {c1} Z := by
          intro x hx y hy hxy
          rcases hX2 x (hZsub hx) y (hZsub hy) hxy with hc1 | hc2
          · exact mem_singleton.mpr hc1
          · exfalso
            have kill : ∀ p ∈ Out, h (p - x) = c2 → h (p - y) = c2 → False := by
              intro p hp hpx hpy
              have hxp : x ≠ p := fun e => (mem_sdiff.mp hp).2 (e ▸ hx)
              have hyp : y ≠ p := fun e => (mem_sdiff.mp hp).2 (e ▸ hy)
              exact (mem_sdiff.mp hp).2 (hnc x (hZsub hx) y (hZsub hy) p (mem_sdiff.mp hp).1 hxy hyp hxp (Or.inr ⟨hc2, hpy, hpx⟩) (Or.inl hx)).2.2
            rcases z_two_c2 x hx with ⟨x1, x2⟩ | ⟨x1, x3⟩ | ⟨x2, x3⟩ <;>
            rcases z_two_c2 y hy with ⟨y1, y2⟩ | ⟨y1, y3⟩ | ⟨y2, y3⟩
            · exact kill p1 hp1 x1 y1
            · exact kill p1 hp1 x1 y1
            · exact kill p2 hp2 x2 y2
            · exact kill p1 hp1 x1 y1
            · exact kill p1 hp1 x1 y1
            · exact kill p3 hp3 x3 y3
            · exact kill p2 hp2 x2 y2
            · exact kill p3 hp3 x3 y3
            · exact kill p2 hp2 x2 y2
        have hZ_le := hBm1 Z hZ_cl
        omega
      · -- Case Out.card = 2: {p, q} with edge c1!
        have hOut2 : Out.card = 2 := by omega
        obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < Out.card)
        obtain ⟨q, hq⟩ := card_pos.mp (by rw [card_erase_of_mem hp]; omega : 0 < (Out.erase p).card)
        have hpq : p ≠ q := (mem_erase.mp hq).1.symm
        have hqO : q ∈ Out := (mem_erase.mp hq).2
        have hpX := (mem_sdiff.mp hp).1; have hpZ := (mem_sdiff.mp hp).2
        have hqX := (mem_sdiff.mp hqO).1; have hqZ := (mem_sdiff.mp hqO).2
        have epq : h (q - p) = c1 := mem_singleton.mp (hOut_cl p hp q hqO hpq)
        -- Split Z into Z1 = {z ∈ Z | h (z - p) = c2} (c1-clique -> ≤ 3) and Z2 = {z ∈ Z | h (z - p) = c1} (size ≤ 1)!
        let Z1 := Z.filter fun z => h (z - p) = c2
        let Z2 := Z.filter fun z => h (z - p) = c1
        have hZ1_cl : IsClique h {c1} Z1 := by
          intro x hx y hy hxy
          have hxF := mem_filter.mp hx; have hyF := mem_filter.mp hy
          rcases hX2 x (hZsub hxF.1) y (hZsub hyF.1) hxy with hc1 | hc2
          · exact mem_singleton.mpr hc1
          · exfalso
            have hpx : p ≠ x := fun e => hpZ (e ▸ hxF.1)
            have hpy : p ≠ y := fun e => hpZ (e ▸ hyF.1)
            exact hpZ (hnc p hpX x (hZsub hxF.1) y (hZsub hyF.1) hpx hxy hpy (Or.inr ⟨hxF.2, hc2, hyF.2⟩) (Or.inr (Or.inl hxF.1))).1
        have hZ2_le1 : Z2.card ≤ 1 := by
          by_contra hgt
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < Z2.card)
          obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_erase_of_mem hx]; omega : 0 < (Z2.erase x).card)
          have hxy : x ≠ y := (mem_erase.mp hy).1.symm
          have hxF := mem_filter.mp hx; have hyF := mem_filter.mp (mem_erase.mp hy).2
          have hpx : p ≠ x := fun e => hpZ (e ▸ hxF.1)
          have hpy : p ≠ y := fun e => hpZ (e ▸ hyF.1)
          have hqx : q ≠ x := fun e => hqZ (e ▸ hxF.1)
          have hqy : q ≠ y := fun e => hqZ (e ▸ hyF.1)
          -- Neither x nor y can have c1-edge to q (else {p, q, x} is a c1-triangle!)
          have eqx : h (x - q) = c2 := by
            rcases hX2 q hqX x (hZsub hxF.1) hqx with hc1 | hc2
            · exact (hpZ (hnc p hpX q hqX x (hZsub hxF.1) hpq hqx hpx (Or.inl ⟨epq, hc1, hxF.2⟩) (Or.inr (Or.inr hxF.1))).1).elim
            · exact hc2
          have eqy : h (y - q) = c2 := by
            rcases hX2 q hqX y (hZsub hyF.1) hqy with hc1 | hc2
            · exact (hpZ (hnc p hpX q hqX y (hZsub hyF.1) hpq hqy hpy (Or.inl ⟨epq, hc1, hyF.2⟩) (Or.inr (Or.inr hyF.1))).1).elim
            · exact hc2
          rcases hX2 x (hZsub hxF.1) y (hZsub hyF.1) hxy with hc1 | hc2
          · exact hpZ (hnc p hpX x (hZsub hxF.1) y (hZsub hyF.1) hpx hxy hpy (Or.inl ⟨hxF.2, hc1, hyF.2⟩) (Or.inr (Or.inl hxF.1))).1
          · exact hqZ (hnc q hqX x (hZsub hxF.1) y (hZsub hyF.1) hqx hxy hqy (Or.inr ⟨eqx, hc2, eqy⟩) (Or.inr (Or.inl hxF.1))).1
        have hdisj : Disjoint Z1 Z2 := Finset.disjoint_left.mpr fun z h1 h2 =>
          hc12 ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h1).2)
        have hunion : Z1 ∪ Z2 = Z := by
          ext z; simp only [Z1, Z2, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro hz
            have hpz : p ≠ z := fun e => hpZ (e ▸ hz)
            rcases hX2 p hpX z (hZsub hz) hpz with hc1 | hc2
            · exact Or.inr ⟨hz, hc1⟩
            · exact Or.inl ⟨hz, hc2⟩
        have hZcard : Z.card = Z1.card + Z2.card := by rw [← hunion, card_union_of_disjoint hdisj]
        have hZ1_le := hBm1 Z1 hZ1_cl
        omega
    obtain ⟨u, hu, v, hv, w, hw, huv, hvw, huw, htri⟩ := hZtri
    rcases htri with htriA | htriB
    · exact handle_color a b ma mb hab hma hmb hBma hBmb
        (fun x hx y hy hxy => by simpa using hX x hx y hy hxy) hnoCross
        ⟨u, hu, v, hv, w, hw, huv, hvw, huw, htriA⟩
    · exact handle_color b a mb ma hab.symm hmb hma hBmb hBma
        (fun x hx y hy hxy => by have := hX x hx y hy hxy; simp at this; tauto)
        (fun x hx y hy z hz hxy hyz hxz ht hin => hnoCross x hx y hy z hz hxy hyz hxz ht.symm hin)
        ⟨u, hu, v, hv, w, hw, huv, hvw, huw, htriB⟩

/-- Extract per-transition conclusion from `checkConnSteps = true`. -/
private theorem connGoL_sound (b1 : Nat → Bool) (b2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute)) (getC : Nat → List Nat) (cLen : Nat)
    (w : List Nat) (t : Nat) :
    ∀ (ls : List (Nat × Nat)) (cw cw' : List StepWit),
      connGoL b1 b2 b3r getC cLen w t ls cw = some cw' →
      ∀ x y, (x, y) ∈ ls →
        ∃ cw0 cw1, checkOneStep b1 b2 b3r getC cLen w (add42 t x) (add42 t y) cw0 = some cw1 := by
  intro ls
  induction ls with
  | nil => intro _ _ _ _ _ h; simp at h
  | cons xy rest ih =>
    rcases xy with ⟨x0, y0⟩
    intro cw cw' hgo x y hm
    simp only [connGoL] at hgo
    cases h1 : checkOneStep b1 b2 b3r getC cLen w (add42 t x0) (add42 t y0) cw with
    | none => simp [h1] at hgo
    | some cw1 =>
      simp only [h1] at hgo
      simp only [List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact ⟨cw, cw1, h1⟩
      · exact ih cw1 cw' hgo x y hm

private theorem connGoT_sound (b1 : Nat → Bool) (b2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute)) (getC : Nat → List Nat) (cLen : Nat)
    (links : List (Nat × Nat)) (w : List Nat) :
    ∀ (ts : List Nat) (cw cw' : List StepWit),
      connGoT b1 b2 b3r getC cLen links w ts cw = some cw' →
      ∀ t ∈ ts, ∀ x y, (x, y) ∈ links →
        ∃ cw0 cw1, checkOneStep b1 b2 b3r getC cLen w (add42 t x) (add42 t y) cw0 = some cw1 := by
  intro ts
  induction ts with
  | nil => intro _ _ _ _ h; simp at h
  | cons t0 rest ih =>
    intro cw cw' hgo t ht x y hxy
    simp only [connGoT] at hgo
    cases h1 : connGoL b1 b2 b3r getC cLen w t0 links cw with
    | none => simp [h1] at hgo
    | some cw1 =>
      simp only [h1] at hgo
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact connGoL_sound b1 b2 b3r getC cLen w t links cw cw1 h1 x y hxy
      · exact ih cw1 cw' hgo t ht x y hxy

private theorem connGoC_sound (b1 : Nat → Bool) (b2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute)) (getC : Nat → List Nat) (cLen : Nat)
    (links : List (Nat × Nat)) :
    ∀ (Cs : List (List Nat)) (cw : List StepWit),
      connGoC b1 b2 b3r getC cLen links Cs cw = true →
      ∀ w ∈ Cs, ∀ t ∈ w, ∀ x y, (x, y) ∈ links →
        ∃ cw0 cw1, checkOneStep b1 b2 b3r getC cLen w (add42 t x) (add42 t y) cw0 = some cw1 := by
  intro Cs
  induction Cs with
  | nil => intro _ _ _ h; simp at h
  | cons w0 rest ih =>
    intro cw hgo w hw t ht x y hxy
    simp only [connGoC] at hgo
    cases h1 : connGoT b1 b2 b3r getC cLen links w0 w0 cw with
    | none => simp [h1] at hgo
    | some cw1 =>
      simp only [h1] at hgo
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact connGoT_sound b1 b2 b3r getC cLen links w w cw cw1 h1 t ht x y hxy
      · exact ih cw1 hgo w hw t ht x y hxy

private theorem isNodup_iff_nodup : ∀ l : List Nat, isNodup l = true ↔ l.Nodup
  | [] => by simp [isNodup]
  | x :: xs => by
    simp only [isNodup, Bool.and_eq_true, Bool.not_eq_true', elem_false,
      List.nodup_cons, isNodup_iff_nodup xs]

private def opp6Splits : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (0,1,2,3,4,5), (0,1,3,2,4,5), (0,1,4,2,3,5), (0,1,5,2,3,4),
  (0,2,3,1,4,5), (0,2,4,1,3,5), (0,2,5,1,3,4), (0,3,4,1,2,5),
  (0,3,5,1,2,4), (0,4,5,1,2,3),
  (3,4,5,0,1,2), (2,4,5,0,1,3), (2,3,5,0,1,4), (2,3,4,0,1,5),
  (1,4,5,0,2,3), (1,3,5,0,2,4), (1,3,4,0,2,5), (1,2,5,0,3,4),
  (1,2,4,0,3,5), (1,2,3,0,4,5)]

private theorem opp6Splits_cover_bool :
    ((List.range 6).all fun a0 => (List.range 6).all fun a1 => (List.range 6).all fun a2 =>
      (List.range 6).all fun b0 => (List.range 6).all fun b1 => (List.range 6).all fun b2 =>
        if a0 != a1 && a0 != a2 && a1 != a2 && b0 != b1 && b0 != b2 && b1 != b2 &&
           a0 != b0 && a0 != b1 && a0 != b2 && a1 != b0 && a1 != b1 && a1 != b2 &&
           a2 != b0 && a2 != b1 && a2 != b2 then
          opp6Splits.any (fun (x0, x1, x2, y0, y1, y2) =>
            (List.range 6).all fun k =>
              ((k == x0 || k == x1 || k == x2) == (k == a0 || k == a1 || k == a2)) &&
              ((k == y0 || k == y1 || k == y2) == (k == b0 || k == b1 || k == b2)))
        else true) = true := by
  decide +kernel

private theorem opp6Splits_cover
    (a0 a1 a2 b0 b1 b2 : Fin 6)
    (h1 : a0 ≠ a1) (h2 : a0 ≠ a2) (h3 : a1 ≠ a2)
    (h4 : b0 ≠ b1) (h5 : b0 ≠ b2) (h6 : b1 ≠ b2)
    (h7 : a0 ≠ b0) (h8 : a0 ≠ b1) (h9 : a0 ≠ b2)
    (h10 : a1 ≠ b0) (h11 : a1 ≠ b1) (h12 : a1 ≠ b2)
    (h13 : a2 ≠ b0) (h14 : a2 ≠ b1) (h15 : a2 ≠ b2) :
    opp6Splits.any (fun (x0, x1, x2, y0, y1, y2) =>
      (List.range 6).all fun k =>
        ((k == x0 || k == x1 || k == x2) == (k == a0.val || k == a1.val || k == a2.val)) &&
        ((k == y0 || k == y1 || k == y2) == (k == b0.val || k == b1.val || k == b2.val))) = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp opp6Splits_cover_bool
      a0.val (List.mem_range.mpr a0.isLt)) a1.val (List.mem_range.mpr a1.isLt))
      a2.val (List.mem_range.mpr a2.isLt)) b0.val (List.mem_range.mpr b0.isLt))
      b1.val (List.mem_range.mpr b1.isLt)) b2.val (List.mem_range.mpr b2.isLt)
  have hcond : (a0.val != a1.val && a0.val != a2.val && a1.val != a2.val &&
      b0.val != b1.val && b0.val != b2.val && b1.val != b2.val &&
      a0.val != b0.val && a0.val != b1.val && a0.val != b2.val &&
      a1.val != b0.val && a1.val != b1.val && a1.val != b2.val &&
      a2.val != b0.val && a2.val != b1.val && a2.val != b2.val) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Fin.val_ne_of_ne h1, Fin.val_ne_of_ne h2⟩, Fin.val_ne_of_ne h3⟩,
      Fin.val_ne_of_ne h4⟩, Fin.val_ne_of_ne h5⟩, Fin.val_ne_of_ne h6⟩,
      Fin.val_ne_of_ne h7⟩, Fin.val_ne_of_ne h8⟩, Fin.val_ne_of_ne h9⟩,
      Fin.val_ne_of_ne h10⟩, Fin.val_ne_of_ne h11⟩, Fin.val_ne_of_ne h12⟩,
      Fin.val_ne_of_ne h13⟩, Fin.val_ne_of_ne h14⟩, Fin.val_ne_of_ne h15⟩
  simpa only [hcond, ↓reduceIte] using h

private theorem opp6Splits_dist :
    ∀ s ∈ opp6Splits,
      s.1 ≠ s.2.1 ∧ s.1 ≠ s.2.2.1 ∧ s.2.1 ≠ s.2.2.1 ∧
      s.2.2.2.1 ≠ s.2.2.2.2.1 ∧ s.2.2.2.1 ≠ s.2.2.2.2.2 ∧ s.2.2.2.2.1 ≠ s.2.2.2.2.2 := by
  decide

private theorem opp6Splits_lt6 :
    ∀ s ∈ opp6Splits,
      s.1 < 6 ∧ s.2.1 < 6 ∧ s.2.2.1 < 6 ∧
      s.2.2.2.1 < 6 ∧ s.2.2.2.2.1 < 6 ∧ s.2.2.2.2.2 < 6 := by
  decide

private theorem partPairMethods_lt :
    (partPairMethods.all fun l => l.all fun (x, y, _) => x < y) = true := by
  decide +kernel

private theorem bit_sub_iff (x : Fin 31) (u v : Fin 5) (hu : (x.val / 2 ^ u.val) % 2 = 1) :
    ((x.val - 2 ^ u.val) / 2 ^ v.val) % 2 = 1 ↔ v ≠ u ∧ (x.val / 2 ^ v.val) % 2 = 1 := by
  revert x u v hu; decide

private def stepWitCheck (bd : ConnBundle) (w' : List Nat) : List StepWit → Option (List StepWit)
  | [] => none
  | StepWit.b2 u1 v1' u2 v2' :: rest =>
    if u1 != v1' && u2 != v2' && w'.elem u1 && w'.elem v1' && w'.elem u2 && w'.elem v2' &&
       bd.b2 (fold42 u1 v1') (fold42 u2 v2') then some rest else none
  | StepWit.b3 u1 v1' u2 v2' u3 v3' :: rest =>
    if u1 != v1' && u2 != v2' && u3 != v3' && w'.elem u1 && w'.elem v1' && w'.elem u2 && w'.elem v2' &&
       w'.elem u3 && w'.elem v3' &&
       isBad3Of bd.b3r (fold42 u1 v1') (fold42 u2 v2') (fold42 u3 v3') then some rest else none
  | StepWit.ok ci h' neg' :: rest =>
    if decide (ci < bd.C.length) && decide (h' < 42) && (w'.length == (bd.getC ci).length) &&
       w'.all (fun p => (bd.getC ci).elem (shiftPt p h' neg')) then some rest else none

private theorem checkOneStep_eq_stepWitCheck (bd : ConnBundle) (w : List Nat) (v1 v2 : Nat) (cw0 : List StepWit)
    (hb : (w.elem v1 && w.elem v2) = false)
    (hnb : hasBad1New bd.b1 (if w.elem v1 then [v2] else if w.elem v2 then [v1] else [v1, v2])
      (if w.elem v1 then v2 :: w else if w.elem v2 then v1 :: w else v1 :: v2 :: w) = false) :
    checkOneStep bd.b1 bd.b2 bd.b3r bd.getC bd.C.length w v1 v2 cw0 =
      stepWitCheck bd (if w.elem v1 then v2 :: w else if w.elem v2 then v1 :: w else v1 :: v2 :: w) cw0 := by
  unfold checkOneStep
  simp only [hb, hnb, Bool.false_eq_true, ↓reduceIte]
  cases cw0 with
  | nil => rfl
  | cons wit rest => cases wit <;> rfl

/-- Closed-Invariant Certificate Theorem: `checkConnBundle b = true` rules out any
valid triangle-connected `{a,b}`-clique exceeding `b.info.r` (or opposite-triangle 6-set at `r = 6`). -/
private theorem connBundle_bound {h Fs} (H : CyclicSpec h Fs) {a b : Fin 5} (hab : a ≠ b)
    {bd : ConnBundle} (hchk : checkConnBundle bd = true)
    (hFa : sameSet bd.info.Fa (Fs a) = true) (hFb : sameSet bd.info.Fb (Fs b) = true)
    (hFother : ∀ d ∈ bd.info.Fother, ∃ c : Fin 5, c ≠ a ∧ c ≠ b ∧ d ∈ Fs c)
    (hr6 : 6 ≤ bd.info.r)
    (hmonoA : ∀ Y, IsClique h {a} Y → Y.card ≤ (if Fs a = [] then 2 else 3))
    (hmonoB : ∀ Y, IsClique h {b} Y → Y.card ≤ (if Fs b = [] then 2 else 3))
    {X : Finset (ZMod 546)} (hX : IsClique h {a, b} X) : X.card ≤ bd.info.r := by
  classical
  by_contra hgt
  have hbig : bd.info.r + 1 ≤ X.card := by omega
  have hFa_iff : ∀ d, d ∈ bd.info.Fa ↔ d ∈ Fs a := by
    intro d; simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hFa
    exact ⟨hFa.1 d, hFa.2 d⟩
  have hFb_iff : ∀ d, d ∈ bd.info.Fb ↔ d ∈ Fs b := by
    intro d; simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hFb
    exact ⟨hFb.1 d, hFb.2 d⟩
  have hFa_valid : ∀ d ∈ bd.info.Fa, 1 ≤ d ∧ d ≤ 21 := fun d hd => H.validF a d ((hFa_iff d).mp hd)
  have hFb_valid : ∀ d ∈ bd.info.Fb, 1 ≤ d ∧ d ≤ 21 := fun d hd => H.validF b d ((hFb_iff d).mp hd)
  -- Unpack checkConnBundle!
  simp only [checkConnBundle, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hhead, hb1_ok⟩, hb2_ok⟩, hgetC_ok⟩, hsteps⟩ := hchk
  simp only [checkConnHead, Bool.and_eq_true] at hhead
  obtain ⟨⟨⟨⟨⟨h0C, hCall⟩, hlinks_ok⟩, hb1r_ok⟩, hb2r_ok⟩, hb3r_ok⟩ := hhead
  have h0C' : [0] ∈ bd.C := elem_true.mp h0C
  -- Use triangle_component_dichotomy!
  have hdich := triangle_component_dichotomy H hab
    (ma := if Fs a = [] then 2 else 3) (mb := if Fs b = [] then 2 else 3)
    (by split_ifs <;> omega) (by split_ifs <;> omega) hr6 hmonoA hmonoB hX hbig
  -- In EITHER branch, we have a triangle-connected Z ⊆ X that cannot match any w ∈ bd.C!
  have no_bad_Z : ∀ Z ⊆ X, TriConnected h a b Z → Z.Nonempty →
      (bd.info.r + 1 ≤ Z.card ∨
       (bd.info.r = 6 ∧ bd.info.Fa ≠ [] ∧ bd.info.Fb ≠ [] ∧ Z.card = 6 ∧
         ∃ T1 T2 : Finset (ZMod 546), T1 ⊆ Z ∧ T2 ⊆ Z ∧ Disjoint T1 T2 ∧
           T1.card = 3 ∧ T2.card = 3 ∧ IsClique h {a} T1 ∧ IsClique h {b} T2)) → False := by
    intro Z hZsub hZconn ⟨z0, hz0⟩ hZbad
    -- Translate Z by -z0 so 0 ∈ Z0!
    let Z0 := Z.image (· - z0)
    have hZ0cl : IsClique h {a, b} Z0 := isClique_translate (isClique_subset hX hZsub) z0
    have hZ0_0 : (0 : ZMod 546) ∈ Z0 := mem_image.mpr ⟨z0, hz0, sub_self z0⟩
    have hZ0card : Z0.card = Z.card := card_translate Z z0
    have hZ0conn : TriConnected h a b Z0 := by
      intro W hW hWne hWneq
      let W' := W.image (· + z0)
      have hW'sub : W' ⊆ Z := by
        intro x hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
        obtain ⟨y, hy, hyEq⟩ := mem_image.mp (hW hu)
        have : u + z0 = y := by rw [← hyEq]; abel
        rwa [this]
      have hW'ne : W'.Nonempty := hWne.image _
      have hW'neq : W' ≠ Z := by
        intro e; apply hWneq
        have hc : W.card = Z0.card := by rw [hZ0card, ← e, card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
        exact eq_of_subset_of_card_le hW (by omega)
      obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, htri, h1, h2⟩ := hZconn W' hW'sub hW'ne hW'neq
      refine ⟨x - z0, mem_image.mpr ⟨x, hx, rfl⟩, y - z0, mem_image.mpr ⟨y, hy, rfl⟩,
        z - z0, mem_image.mpr ⟨z, hz, rfl⟩,
        fun e => hxy (sub_left_inj.mp e), fun e => hyz (sub_left_inj.mp e), fun e => hxz (sub_left_inj.mp e),
        by simpa [sub_sub_sub_cancel_right] using htri, ?_, ?_⟩
      · rcases h1 with h|h|h
        · left; obtain ⟨u, hu, huEq⟩ := mem_image.mp h; have : u = x - z0 := eq_sub_of_add_eq huEq; rwa [← this]
        · right; left; obtain ⟨u, hu, huEq⟩ := mem_image.mp h; have : u = y - z0 := eq_sub_of_add_eq huEq; rwa [← this]
        · right; right; obtain ⟨u, hu, huEq⟩ := mem_image.mp h; have : u = z - z0 := eq_sub_of_add_eq huEq; rwa [← this]
      · rcases h2 with h|h|h
        · left; intro hw; exact h (mem_image.mpr ⟨x - z0, hw, by abel⟩)
        · right; left; intro hw; exact h (mem_image.mpr ⟨y - z0, hw, by abel⟩)
        · right; right; intro hw; exact h (mem_image.mpr ⟨z - z0, hw, by abel⟩)
    -- Every element of Z0 is in z42 '' {0..41} (because every monochromatic triangle has diff divisible by 13)!
    have hZ0_div13 : ∀ u ∈ Z0, u.val % 13 = 0 := by
      let W := Z0.filter fun u => u.val % 13 = 0
      have hWsub : W ⊆ Z0 := filter_subset _ _
      have h0W : (0 : ZMod 546) ∈ W := mem_filter.mpr ⟨hZ0_0, by decide⟩
      have hWeq : W = Z0 := by
        by_contra hne
        obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, htri, h1, h2⟩ := hZ0conn W hWsub ⟨0, h0W⟩ hne
        have hstep : ∀ p q : ZMod 546, (p - q).val % 13 = 0 → (q.val % 13 = 0 ↔ p.val % 13 = 0) := by
          intro p q hd
          have hv := zmod_sub_val q p
          rw [hv] at hd
          have hp := p.val_lt; have hq := q.val_lt
          omega
        have hdiffs : (y - x).val % 13 = 0 ∧ (z - y).val % 13 = 0 ∧ (z - x).val % 13 = 0 := by
          rcases htri with ⟨ha1, ha2, ha3⟩ | ⟨hb1, hb2, hb3⟩
          · obtain ⟨⟨d1, _, e1⟩, ⟨d2, _, e2⟩, ⟨d3, _, e3⟩⟩ := H.exact_tri a x y z hxy hyz hxz ha1 ha2 ha3
            exact ⟨e1 ▸ div13_of_z42 d1, e2 ▸ div13_of_z42 d2, e3 ▸ div13_of_z42 d3⟩
          · obtain ⟨⟨d1, _, e1⟩, ⟨d2, _, e2⟩, ⟨d3, _, e3⟩⟩ := H.exact_tri b x y z hxy hyz hxz hb1 hb2 hb3
            exact ⟨e1 ▸ div13_of_z42 d1, e2 ▸ div13_of_z42 d2, e3 ▸ div13_of_z42 d3⟩
        have hxy_iff := hstep y x hdiffs.1
        have hxz_iff := hstep z x hdiffs.2.2
        have hW_iff : ∀ u ∈ Z0, (u ∈ W ↔ u.val % 13 = 0) := fun u hu => by simp [W, hu]
        rw [hW_iff x hx, hW_iff y hy, hW_iff z hz] at h1 h2
        rcases h1 with h | h | h <;> rcases h2 with g | g | g
        · exact g h
        · exact g (hxy_iff.mp h)
        · exact g (hxz_iff.mp h)
        · exact g (hxy_iff.mpr h)
        · exact g h
        · exact g (hxz_iff.mp (hxy_iff.mpr h))
        · exact g (hxz_iff.mpr h)
        · exact g (hxy_iff.mp (hxz_iff.mpr h))
        · exact g h
      intro u hu
      have huW : u ∈ W := hWeq.symm ▸ hu
      exact (mem_filter.mp huW).2
    -- Pull Z0 back to S : Finset Nat (all < 42)!
    let S : Finset Nat := (Finset.range 42).filter fun p => z42 p ∈ Z0
    have hS_lt : ∀ p ∈ S, p < 42 := fun p hp => List.mem_range.mp (by simpa using (mem_filter.mp hp).1)
    have hS_img : S.image z42 = Z0 := by
      ext u
      simp only [mem_image, S, mem_filter, mem_range]
      constructor
      · rintro ⟨p, ⟨_, hpZ⟩, rfl⟩; exact hpZ
      · intro hu
        obtain ⟨p, hp42, rfl⟩ := exists_z42_of_div13 (hZ0_div13 u hu)
        exact ⟨p, ⟨hp42, hu⟩, rfl⟩
    have hScard : S.card = Z0.card := by
      rw [← hS_img, card_image_of_injOn (fun x hx y hy e => z42_inj (hS_lt x hx) (hS_lt y hy) e)]
    have h0S : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by decide), by simpa [show z42 0 = 0 by decide] using hZ0_0⟩
    -- Helper: any subset of S cannot violate b1, b2, or b3!
    have h_col_S : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → h (z42 (fold42 p q)) = a ∨ h (z42 (fold42 p q)) = b := by
      intro p hp q hq hpq
      have hp42 := hS_lt p hp; have hq42 := hS_lt q hq
      have hne : z42 q ≠ z42 p := fun e => hpq (z42_inj hq42 hp42 e).symm
      have hc := hZ0cl (z42 q) (mem_filter.mp hq).2 (z42 p) (mem_filter.mp hp).2 hne
      have hne_f : z42 (fold42 p q) ≠ 0 := by
        have := fold42_bounds hp42 hq42 hpq
        intro e; exact absurd ((z42_eq_zero_iff (by omega)).mp e) (by omega)
      have heq : h (z42 p - z42 q) = h (z42 (fold42 p q)) := by
        rcases z42_fold42 hp42 hq42 with e | e
        · rw [e]
        · rw [e, H.symm _ hne_f]
      rw [heq] at hc; simpa using hc
    have h_refute_eq : ∀ cA cB L t,
        checkRefute bd.info.Fa bd.info.Fb cA cB L t = checkRefute (Fs a) (Fs b) cA cB L t := by
      intro cA cB L t
      induction t generalizing cA cB with
      | doneA d d1 d2 => simp [checkRefute, hFa_iff]
      | doneB d d1 d2 => simp [checkRefute, hFb_iff]
      | forceA d d1 d2 r ih => simp [checkRefute, hFb_iff, ih]
      | forceB d d1 d2 r ih => simp [checkRefute, hFa_iff, ih]
      | split d r1 r2 ih1 ih2 => simp [checkRefute, ih1, ih2]
    have h_no_b1 : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → bd.b1 (fold42 p q) = false := by
      intro p hp q hq hpq
      by_contra htr
      have htr' : bd.b1 (fold42 p q) = true := Bool.eq_true_of_not_eq_false htr
      have hd_rng := fold42_bounds (hS_lt p hp) (hS_lt q hq) hpq
      have hcol := h_col_S p hp q hq hpq
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', elem_true,
        List.any_eq_true, beq_iff_eq] at hb1_ok
      have hb1 := hb1_ok (fold42 p q) (List.mem_range'.mpr ⟨fold42 p q - 1, by omega, by omega⟩)
      rcases hb1 with (hfa | hfo) | ⟨⟨d', rf⟩, hmem, heq⟩
      · rw [htr'] at hfa; exact Bool.noConfusion hfa
      · obtain ⟨c, hca, hcb, hdc⟩ := hFother _ hfo
        rw [H.req c _ hdc] at hcol
        exact hcol.elim hca hcb
      · simp only [List.all_eq_true] at hb1r_ok
        have hrf := hb1r_ok (d', rf) hmem
        dsimp only at heq hrf
        rw [h_refute_eq] at hrf
        exact refute_sound H [d'] (fun x hx => by
          simp at hx; subst x; rw [heq]; exact ⟨hd_rng.1, hd_rng.2, hcol⟩)
          rf bd.info.Fa bd.info.Fb
          (fun d hd => ⟨(hFa_valid d hd).1, (hFa_valid d hd).2, H.req a d ((hFa_iff d).mp hd)⟩)
          (fun d hd => ⟨(hFb_valid d hd).1, (hFb_valid d hd).2, H.req b d ((hFb_iff d).mp hd)⟩)
          hrf
    have h_no_b2 : ∀ p1 ∈ S, ∀ q1 ∈ S, ∀ p2 ∈ S, ∀ q2 ∈ S, p1 ≠ q1 → p2 ≠ q2 →
        bd.b2 (fold42 p1 q1) (fold42 p2 q2) = false := by
      intro p1 hp1 q1 hq1 p2 hp2 q2 hq2 h1 h2
      by_contra htr
      have htr' : bd.b2 (fold42 p1 q1) (fold42 p2 q2) = true := Bool.eq_true_of_not_eq_false htr
      have r1 := fold42_bounds (hS_lt p1 hp1) (hS_lt q1 hq1) h1
      have r2 := fold42_bounds (hS_lt p2 hp2) (hS_lt q2 hq2) h2
      have c1 := h_col_S p1 hp1 q1 hq1 h1
      have c2 := h_col_S p2 hp2 q2 hq2 h2
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at hb2_ok
      have hb2 := hb2_ok (fold42 p1 q1) (List.mem_range'.mpr ⟨fold42 p1 q1 - 1, by omega, by omega⟩)
        (fold42 p2 q2) (List.mem_range'.mpr ⟨fold42 p2 q2 - 1, by omega, by omega⟩)
      rcases hb2 with hfa | ⟨⟨x, y, rf⟩, hmem, heq⟩
      · rw [htr'] at hfa; exact Bool.noConfusion hfa
      · simp only [List.all_eq_true] at hb2r_ok
        have hrf := hb2r_ok (x, y, rf) hmem
        rw [h_refute_eq] at hrf
        exact refute_sound H [x, y] (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with rfl | rfl
          · exact ⟨r1.1, r1.2, c1⟩
          · exact ⟨r2.1, r2.2, c2⟩
          · exact ⟨r2.1, r2.2, c2⟩
          · exact ⟨r1.1, r1.2, c1⟩)
          rf bd.info.Fa bd.info.Fb
          (fun d hd => ⟨(hFa_valid d hd).1, (hFa_valid d hd).2, H.req a d ((hFa_iff d).mp hd)⟩)
          (fun d hd => ⟨(hFb_valid d hd).1, (hFb_valid d hd).2, H.req b d ((hFb_iff d).mp hd)⟩) hrf
    have h_no_b3 : ∀ p1 ∈ S, ∀ q1 ∈ S, ∀ p2 ∈ S, ∀ q2 ∈ S, ∀ p3 ∈ S, ∀ q3 ∈ S,
        p1 ≠ q1 → p2 ≠ q2 → p3 ≠ q3 →
        isBad3Of bd.b3r (fold42 p1 q1) (fold42 p2 q2) (fold42 p3 q3) = false := by
      intro p1 hp1 q1 hq1 p2 hp2 q2 hq2 p3 hp3 q3 hq3 h1 h2 h3
      by_contra htr
      have htr' : isBad3Of bd.b3r (fold42 p1 q1) (fold42 p2 q2) (fold42 p3 q3) = true :=
        Bool.eq_true_of_not_eq_false htr
      simp only [isBad3Of, List.any_eq_true, beq_iff_eq] at htr'
      obtain ⟨⟨x, y, z, rf⟩, hmem, hsort⟩ := htr'
      have r1 := fold42_bounds (hS_lt p1 hp1) (hS_lt q1 hq1) h1
      have r2 := fold42_bounds (hS_lt p2 hp2) (hS_lt q2 hq2) h2
      have r3 := fold42_bounds (hS_lt p3 hp3) (hS_lt q3 hq3) h3
      have c1 := h_col_S p1 hp1 q1 hq1 h1
      have c2 := h_col_S p2 hp2 q2 hq2 h2
      have c3 := h_col_S p3 hp3 q3 hq3 h3
      have hxyz_in : ∀ d, d ∈ [x, y, z] → d = fold42 p1 q1 ∨ d = fold42 p2 q2 ∨ d = fold42 p3 q3 := by
        intro d hd
        simp only [sort3] at hsort
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        split_ifs at hsort <;> simp only [Prod.mk.injEq] at hsort <;> grind
      simp only [List.all_eq_true] at hb3r_ok
      have hrf := hb3r_ok (x, y, z, rf) hmem
      rw [h_refute_eq] at hrf
      exact refute_sound H [x, y, z] (fun d hd => by
        rcases hxyz_in d hd with rfl | rfl | rfl
        · exact ⟨r1.1, r1.2, c1⟩
        · exact ⟨r2.1, r2.2, c2⟩
        · exact ⟨r3.1, r3.2, c3⟩)
        rf bd.info.Fa bd.info.Fb
        (fun d hd => ⟨(hFa_valid d hd).1, (hFa_valid d hd).2, H.req a d ((hFa_iff d).mp hd)⟩)
        (fun d hd => ⟨(hFb_valid d hd).1, (hFb_valid d hd).2, H.req b d ((hFb_iff d).mp hd)⟩) hrf
    -- Now pick MAXIMAL nonempty W ⊆ S such that ∃ w ∈ bd.C, ∃ hh < 42, ∃ neg, W.image (shiftPt · hh neg) = w.toFinset!
    let GoodW := S.powerset.filter fun W =>
      W.Nonempty ∧ ∃ w ∈ bd.C, ∃ hh < 42, ∃ neg : Bool,
        W.image (fun p => shiftPt p hh neg) = w.toFinset
    have hGood_ne : GoodW.Nonempty := by
      refine ⟨{0}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr h0S), singleton_nonempty 0,
        [0], h0C', 0, by decide, false, ?_⟩⟩
      ext x; simp [shiftPt, sub42]
    obtain ⟨W, hWG, hWmax⟩ := exists_max_image GoodW Finset.card hGood_ne
    have hWsub : W ⊆ S := mem_powerset.mp (mem_filter.mp hWG).1
    have hWne : W.Nonempty := (mem_filter.mp hWG).2.1
    obtain ⟨w, hwC, hh, hhh, neg, hWimg⟩ := (mem_filter.mp hWG).2.2
    -- Check properties of w ∈ bd.C!
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCall
    have hw_prop := hCall w hwC
    have hw_nd : w.Nodup := (isNodup_iff_nodup w).mp hw_prop.1.1.1
    have hw_lt : ∀ p ∈ w, p < 42 := hw_prop.1.1.2
    have hw_len : w.length ≤ bd.info.r := hw_prop.1.2
    have hWcard : W.card = w.length := by
      have hinj : Set.InjOn (fun p => shiftPt p hh neg) (W : Set Nat) :=
        fun p hp q hq e => shiftPt_inj hhh neg (hS_lt p (hWsub hp)) (hS_lt q (hWsub hq)) e
      rw [← List.toFinset_card_of_nodup hw_nd, ← hWimg, card_image_of_injOn hinj]
    -- Prove W ≠ S!
    have hWneq : W ≠ S := by
      intro hWS
      subst hWS
      rcases hZbad with hbigZ | ⟨hr_eq, hFa_ne, hFb_ne, hZ6, T1, T2, hT1, hT2, hdisj, hc1, hc2, hcl1, hcl2⟩
      · omega
      · -- W = S has card 6 and contains two disjoint opposite triangles -> hasOpp6 bd.info.Fa bd.info.Fb w = true!
        have hw6 : w.length = 6 := by omega
        have hnoOpp : hasOpp6 bd.info.Fa bd.info.Fb w = false := by
          have hopp := hw_prop.2
          have hfa_e : bd.info.Fa.isEmpty = false := List.isEmpty_eq_false_iff.mpr hFa_ne
          have hfb_e : bd.info.Fb.isEmpty = false := List.isEmpty_eq_false_iff.mpr hFb_ne
          simp [hr_eq, hfa_e, hfb_e] at hopp
          exact hopp
        -- Pull T1, T2 through (· - z0) then z42⁻¹ then shiftPt · hh neg into Fin 6 indices of w!
        match hw_eq : w with
        | [v0, v1, v2, v3, v4, v5] =>
          -- Map each vertex of T1 ∪ T2 to an index in Fin 6 via w!
          have hpts_in : ∀ u ∈ Z, ∃ i : Fin 6, ∃ p ∈ S, z42 p = u - z0 ∧ shiftPt p hh neg = [v0, v1, v2, v3, v4, v5][i.val]! := by
            intro u hu
            have huZ0 : u - z0 ∈ Z0 := mem_image.mpr ⟨u, hu, rfl⟩
            have huS : u - z0 ∈ S.image z42 := hS_img.symm ▸ huZ0
            obtain ⟨p, hpS, hpEq⟩ := mem_image.mp huS
            have hpwF : shiftPt p hh neg ∈ ([v0, v1, v2, v3, v4, v5] : List Nat).toFinset :=
              hWimg ▸ mem_image.mpr ⟨p, hpS, rfl⟩
            have hpw : shiftPt p hh neg ∈ [v0, v1, v2, v3, v4, v5] := List.mem_toFinset.mp hpwF
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpw
            rcases hpw with e | e | e | e | e | e
            · exact ⟨⟨0, by decide⟩, p, hpS, hpEq, e⟩
            · exact ⟨⟨1, by decide⟩, p, hpS, hpEq, e⟩
            · exact ⟨⟨2, by decide⟩, p, hpS, hpEq, e⟩
            · exact ⟨⟨3, by decide⟩, p, hpS, hpEq, e⟩
            · exact ⟨⟨4, by decide⟩, p, hpS, hpEq, e⟩
            · exact ⟨⟨5, by decide⟩, p, hpS, hpEq, e⟩
          -- Extract the 3 distinct elements of T1 and 3 distinct elements of T2!
          obtain ⟨u1, hu1, u2, hu2, u3, hu3, h12, h13, h23⟩ :
              ∃ u1 ∈ T1, ∃ u2 ∈ T1, ∃ u3 ∈ T1, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 := by
            obtain ⟨u1, hu1⟩ := card_pos.mp (by omega : 0 < T1.card)
            obtain ⟨u2, hu2⟩ := card_pos.mp (by rw [card_erase_of_mem hu1]; omega : 0 < (T1.erase u1).card)
            obtain ⟨u3, hu3⟩ := card_pos.mp (by rw [card_erase_of_mem hu2, card_erase_of_mem hu1]; omega : 0 < ((T1.erase u1).erase u2).card)
            exact ⟨u1, hu1, u2, (mem_erase.mp hu2).2, u3, (mem_erase.mp (mem_erase.mp hu3).2).2,
              (mem_erase.mp hu2).1.symm, (mem_erase.mp (mem_erase.mp hu3).2).1.symm, (mem_erase.mp hu3).1.symm⟩
          obtain ⟨y1, hy1, y2, hy2, y3, hy3, g12, g13, g23⟩ :
              ∃ y1 ∈ T2, ∃ y2 ∈ T2, ∃ y3 ∈ T2, y1 ≠ y2 ∧ y1 ≠ y3 ∧ y2 ≠ y3 := by
            obtain ⟨y1, hy1⟩ := card_pos.mp (by omega : 0 < T2.card)
            obtain ⟨y2, hy2⟩ := card_pos.mp (by rw [card_erase_of_mem hy1]; omega : 0 < (T2.erase y1).card)
            obtain ⟨y3, hy3⟩ := card_pos.mp (by rw [card_erase_of_mem hy2, card_erase_of_mem hy1]; omega : 0 < ((T2.erase y1).erase y2).card)
            exact ⟨y1, hy1, y2, (mem_erase.mp hy2).2, y3, (mem_erase.mp (mem_erase.mp hy3).2).2,
              (mem_erase.mp hy2).1.symm, (mem_erase.mp (mem_erase.mp hy3).2).1.symm, (mem_erase.mp hy3).1.symm⟩
          obtain ⟨i1, p1, hp1, ep1, si1⟩ := hpts_in u1 (hT1 hu1)
          obtain ⟨i2, p2, hp2, ep2, si2⟩ := hpts_in u2 (hT1 hu2)
          obtain ⟨i3, p3, hp3, ep3, si3⟩ := hpts_in u3 (hT1 hu3)
          obtain ⟨j1, q1, hq1, eq1, sj1⟩ := hpts_in y1 (hT2 hy1)
          obtain ⟨j2, q2, hq2, eq2, sj2⟩ := hpts_in y2 (hT2 hy2)
          obtain ⟨j3, q3, hq3, eq3, sj3⟩ := hpts_in y3 (hT2 hy3)
          -- All 6 indices i1,i2,i3,j1,j2,j3 are pairwise distinct!
          have idx_ne : ∀ {x y : ZMod 546} {px py : Nat} {ix iy : Fin 6},
              px ∈ S → py ∈ S → z42 px = x - z0 → z42 py = y - z0 →
              shiftPt px hh neg = [v0, v1, v2, v3, v4, v5][ix.val]! → shiftPt py hh neg = [v0, v1, v2, v3, v4, v5][iy.val]! → x ≠ y → ix ≠ iy := by
            intro x y px py ix iy hpx hpy epx epy six siy hxy heq
            apply hxy
            have h1 : shiftPt px hh neg = shiftPt py hh neg := by rw [six, siy, heq]
            have h2 : px = py := shiftPt_inj hhh neg (hS_lt px hpx) (hS_lt py hpy) h1
            have h3 : x - z0 = y - z0 := by rw [← epx, ← epy, h2]
            exact sub_left_inj.mp h3
          -- Edge differences in T1 are in bd.info.Fa, and in T2 are in bd.info.Fb!
          have in_Fa : ∀ {x y z : ZMod 546} {px py : Nat} {ix iy : Fin 6},
              x ∈ T1 → y ∈ T1 → z ∈ T1 → x ≠ y → y ≠ z → x ≠ z →
              px ∈ S → py ∈ S → z42 px = x - z0 → z42 py = y - z0 →
              shiftPt px hh neg = [v0, v1, v2, v3, v4, v5][ix.val]! → shiftPt py hh neg = [v0, v1, v2, v3, v4, v5][iy.val]! →
              fold42 ([v0, v1, v2, v3, v4, v5][ix.val]!) ([v0, v1, v2, v3, v4, v5][iy.val]!) ∈ bd.info.Fa := by
            intro x y z px py ix iy hxT hyT hzT hxy hyz hxz hpx hpy epx epy six siy
            obtain ⟨⟨d, hdS, hdEq⟩, _, _⟩ := H.exact_tri a x y z hxy hyz hxz
              (mem_singleton.mp (hcl1 x hxT y hyT hxy))
              (mem_singleton.mp (hcl1 y hyT z hzT hyz))
              (mem_singleton.mp (hcl1 x hxT z hzT hxz))
            have ⟨_, hd42, hdF⟩ := (mem_signed42_iff (H.validF a)).mp hdS
            have hs : sub42 py px = d := by
              apply z42_inj (sub42_lt (hS_lt py hpy) (hS_lt px hpx)) hd42
              rw [z42_sub (hS_lt py hpy) (hS_lt px hpx), epy, epx, sub_sub_sub_cancel_right]; exact hdEq
            rw [← six, ← siy, fold42_shiftPt (hS_lt px hpx) (hS_lt py hpy) hhh neg, fold42_symm]
            have hf : fold42 py px = fold42 d 0 := by rw [← hs, fold42_sub42_zero (hS_lt py hpy) (hS_lt px hpx)]
            exact (hFa_iff _).mpr (hf ▸ hdF)
          have in_Fb : ∀ {x y z : ZMod 546} {px py : Nat} {ix iy : Fin 6},
              x ∈ T2 → y ∈ T2 → z ∈ T2 → x ≠ y → y ≠ z → x ≠ z →
              px ∈ S → py ∈ S → z42 px = x - z0 → z42 py = y - z0 →
              shiftPt px hh neg = [v0, v1, v2, v3, v4, v5][ix.val]! → shiftPt py hh neg = [v0, v1, v2, v3, v4, v5][iy.val]! →
              fold42 ([v0, v1, v2, v3, v4, v5][ix.val]!) ([v0, v1, v2, v3, v4, v5][iy.val]!) ∈ bd.info.Fb := by
            intro x y z px py ix iy hxT hyT hzT hxy hyz hxz hpx hpy epx epy six siy
            obtain ⟨⟨d, hdS, hdEq⟩, _, _⟩ := H.exact_tri b x y z hxy hyz hxz
              (mem_singleton.mp (hcl2 x hxT y hyT hxy))
              (mem_singleton.mp (hcl2 y hyT z hzT hyz))
              (mem_singleton.mp (hcl2 x hxT z hzT hxz))
            have ⟨_, hd42, hdF⟩ := (mem_signed42_iff (H.validF b)).mp hdS
            have hs : sub42 py px = d := by
              apply z42_inj (sub42_lt (hS_lt py hpy) (hS_lt px hpx)) hd42
              rw [z42_sub (hS_lt py hpy) (hS_lt px hpx), epy, epx, sub_sub_sub_cancel_right]; exact hdEq
            rw [← six, ← siy, fold42_shiftPt (hS_lt px hpx) (hS_lt py hpy) hhh neg, fold42_symm]
            have hf : fold42 py px = fold42 d 0 := by rw [← hs, fold42_sub42_zero (hS_lt py hpy) (hS_lt px hpx)]
            exact (hFb_iff _).mpr (hf ▸ hdF)
          have fa12 := in_Fa hu1 hu2 hu3 h12 h23 h13 hp1 hp2 ep1 ep2 si1 si2
          have fa13 := in_Fa hu1 hu3 hu2 h13 h23.symm h12 hp1 hp3 ep1 ep3 si1 si3
          have fa23 := in_Fa hu2 hu3 hu1 h23 h13.symm h12.symm hp2 hp3 ep2 ep3 si2 si3
          have fb12 := in_Fb hy1 hy2 hy3 g12 g23 g13 hq1 hq2 eq1 eq2 sj1 sj2
          have fb13 := in_Fb hy1 hy3 hy2 g13 g23.symm g12 hq1 hq3 eq1 eq3 sj1 sj3
          have fb23 := in_Fb hy2 hy3 hy1 g23 g13.symm g12.symm hq2 hq3 eq2 eq3 sj2 sj3
          have hdisj_u : ∀ x ∈ T1, ∀ y ∈ T2, x ≠ y := fun x hx y hy e =>
            Finset.disjoint_left.mp hdisj hx (e ▸ hy)
          have hdi12 := idx_ne hp1 hp2 ep1 ep2 si1 si2 h12
          have hdi13 := idx_ne hp1 hp3 ep1 ep3 si1 si3 h13
          have hdi23 := idx_ne hp2 hp3 ep2 ep3 si2 si3 h23
          have hdj12 := idx_ne hq1 hq2 eq1 eq2 sj1 sj2 g12
          have hdj13 := idx_ne hq1 hq3 eq1 eq3 sj1 sj3 g13
          have hdj23 := idx_ne hq2 hq3 eq2 eq3 sj2 sj3 g23
          have hd11 := idx_ne hp1 hq1 ep1 eq1 si1 sj1 (hdisj_u _ hu1 _ hy1)
          have hd12 := idx_ne hp1 hq2 ep1 eq2 si1 sj2 (hdisj_u _ hu1 _ hy2)
          have hd13 := idx_ne hp1 hq3 ep1 eq3 si1 sj3 (hdisj_u _ hu1 _ hy3)
          have hd21 := idx_ne hp2 hq1 ep2 eq1 si2 sj1 (hdisj_u _ hu2 _ hy1)
          have hd22 := idx_ne hp2 hq2 ep2 eq2 si2 sj2 (hdisj_u _ hu2 _ hy2)
          have hd23 := idx_ne hp2 hq3 ep2 eq3 si2 sj3 (hdisj_u _ hu2 _ hy3)
          have hd31 := idx_ne hp3 hq1 ep3 eq1 si3 sj1 (hdisj_u _ hu3 _ hy1)
          have hd32 := idx_ne hp3 hq2 ep3 eq2 si3 sj2 (hdisj_u _ hu3 _ hy2)
          have hd33 := idx_ne hp3 hq3 ep3 eq3 si3 sj3 (hdisj_u _ hu3 _ hy3)
          have hcov := opp6Splits_cover i1 i2 i3 j1 j2 j3 hdi12 hdi13 hdi23 hdj12 hdj13 hdj23
            hd11 hd12 hd13 hd21 hd22 hd23 hd31 hd32 hd33
          simp only [List.any_eq_true, List.all_eq_true, Bool.and_eq_true] at hcov
          obtain ⟨⟨x0, x1, x2, y0, y1, y2⟩, hsm, hABeq⟩ := hcov
          obtain ⟨hx0l, hx1l, hx2l, hy0l, hy1l, hy2l⟩ := opp6Splits_lt6 _ hsm
          have hA_in : ∀ u, u < 6 → (u = x0 ∨ u = x1 ∨ u = x2) → (u = i1.val ∨ u = i2.val ∨ u = i3.val) := by
            intro u hu6 hu
            have h1 := (hABeq u (List.mem_range.mpr hu6)).1
            have hL : (u == x0 || u == x1 || u == x2) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]
              rcases hu with rfl | rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr rfl
            rw [beq_iff_eq, hL] at h1
            have hR := h1.symm
            simp only [Bool.or_eq_true, beq_iff_eq] at hR
            rcases hR with (h | h) | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hB_in : ∀ u, u < 6 → (u = y0 ∨ u = y1 ∨ u = y2) → (u = j1.val ∨ u = j2.val ∨ u = j3.val) := by
            intro u hu6 hu
            have h1 := (hABeq u (List.mem_range.mpr hu6)).2
            have hL : (u == y0 || u == y1 || u == y2) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq]
              rcases hu with rfl | rfl | rfl
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · exact Or.inr rfl
            rw [beq_iff_eq, hL] at h1
            have hR := h1.symm
            simp only [Bool.or_eq_true, beq_iff_eq] at hR
            rcases hR with (h | h) | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          have hw_arr : ∀ k : Fin 6, #[v0, v1, v2, v3, v4, v5][k.val]! = [v0, v1, v2, v3, v4, v5][k.val]! := fun k => by
            fin_cases k <;> rfl
          have hpairA : ∀ u v : Nat, u < 6 → v < 6 → (u = x0 ∨ u = x1 ∨ u = x2) → (v = x0 ∨ v = x1 ∨ v = x2) → u ≠ v →
              bd.info.Fa.elem (fold42 (#[v0, v1, v2, v3, v4, v5][u]!) (#[v0, v1, v2, v3, v4, v5][v]!)) = true := by
            intro u v hu6 hv6 hu hv huv
            rw [elem_true]
            rcases hA_in u hu6 hu with rfl | rfl | rfl <;> rcases hA_in v hv6 hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · rw [hw_arr i1, hw_arr i2]; exact fa12
            · rw [hw_arr i1, hw_arr i3]; exact fa13
            · rw [hw_arr i2, hw_arr i1, fold42_symm]; exact fa12
            · exact absurd rfl huv
            · rw [hw_arr i2, hw_arr i3]; exact fa23
            · rw [hw_arr i3, hw_arr i1, fold42_symm]; exact fa13
            · rw [hw_arr i3, hw_arr i2, fold42_symm]; exact fa23
            · exact absurd rfl huv
          have hpairB : ∀ u v : Nat, u < 6 → v < 6 → (u = y0 ∨ u = y1 ∨ u = y2) → (v = y0 ∨ v = y1 ∨ v = y2) → u ≠ v →
              bd.info.Fb.elem (fold42 (#[v0, v1, v2, v3, v4, v5][u]!) (#[v0, v1, v2, v3, v4, v5][v]!)) = true := by
            intro u v hu6 hv6 hu hv huv
            rw [elem_true]
            rcases hB_in u hu6 hu with rfl | rfl | rfl <;> rcases hB_in v hv6 hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · rw [hw_arr j1, hw_arr j2]; exact fb12
            · rw [hw_arr j1, hw_arr j3]; exact fb13
            · rw [hw_arr j2, hw_arr j1, fold42_symm]; exact fb12
            · exact absurd rfl huv
            · rw [hw_arr j2, hw_arr j3]; exact fb23
            · rw [hw_arr j3, hw_arr j1, fold42_symm]; exact fb13
            · rw [hw_arr j3, hw_arr j2, fold42_symm]; exact fb23
            · exact absurd rfl huv
          obtain ⟨hx01, hx02, hx12, hy01, hy02, hy12⟩ := opp6Splits_dist _ hsm
          have htrue : hasOpp6 bd.info.Fa bd.info.Fb [v0, v1, v2, v3, v4, v5] = true := by
            unfold hasOpp6
            simp only [List.any_eq_true, Bool.and_eq_true]
            exact ⟨(x0, x1, x2, y0, y1, y2), hsm,
              ⟨⟨⟨⟨⟨hpairA x0 x1 hx0l hx1l (Or.inl rfl) (Or.inr (Or.inl rfl)) hx01,
                  hpairA x0 x2 hx0l hx2l (Or.inl rfl) (Or.inr (Or.inr rfl)) hx02⟩,
                hpairA x1 x2 hx1l hx2l (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hx12⟩,
                hpairB y0 y1 hy0l hy1l (Or.inl rfl) (Or.inr (Or.inl rfl)) hy01⟩,
                hpairB y0 y2 hy0l hy2l (Or.inl rfl) (Or.inr (Or.inr rfl)) hy02⟩,
                hpairB y1 y2 hy1l hy2l (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hy12⟩⟩
          rw [htrue] at hnoOpp
          exact Bool.noConfusion hnoOpp
        | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
          simp at hw6
    -- Since W ⊊ S and Z0 = S.image z42 is triangle-connected, find a crossing triangle {p0, p1, p2} ⊆ S!
    let Wz := W.image z42
    have hWzsub : Wz ⊆ Z0 := hS_img ▸ image_subset_image hWsub
    have hWzne : Wz.Nonempty := hWne.image _
    have hWzneq : Wz ≠ Z0 := by
      intro e; apply hWneq
      have hc : W.card = S.card := by
        have h1 : Wz.card = W.card :=
          card_image_of_injOn (fun x hx y hy hxy => z42_inj (hS_lt x (hWsub hx)) (hS_lt y (hWsub hy)) hxy)
        rw [← h1, e, ← hScard]
      exact eq_of_subset_of_card_le hWsub (by omega)
    obtain ⟨ux, hux, uy, huy, uz, huz, hxy, hyz, hxz, htri, hin, hout⟩ := hZ0conn Wz hWzsub hWzne hWzneq
    obtain ⟨px, hpxS, rfl⟩ := mem_image.mp (hS_img.symm ▸ hux)
    obtain ⟨py, hpyS, rfl⟩ := mem_image.mp (hS_img.symm ▸ huy)
    obtain ⟨pz, hpzS, rfl⟩ := mem_image.mp (hS_img.symm ▸ huz)
    -- Reorder {px, py, pz} so the first element `p0` is in W and at least one of `p1, p2` is NOT in W!
    have hinW : px ∈ W ∨ py ∈ W ∨ pz ∈ W := by
      have mem_Wz : ∀ p ∈ S, z42 p ∈ Wz → p ∈ W := by
        intro p hp hmem; obtain ⟨q, hqW, hqe⟩ := mem_image.mp hmem
        have := z42_inj (hS_lt q (hWsub hqW)) (hS_lt p hp) hqe; rwa [← this]
      rcases hin with h | h | h
      · exact Or.inl (mem_Wz px hpxS h)
      · exact Or.inr (Or.inl (mem_Wz py hpyS h))
      · exact Or.inr (Or.inr (mem_Wz pz hpzS h))
    have houtW : px ∉ W ∨ py ∉ W ∨ pz ∉ W := by
      rcases hout with h | h | h
      · exact Or.inl fun hm => h (mem_image.mpr ⟨px, hm, rfl⟩)
      · exact Or.inr (Or.inl fun hm => h (mem_image.mpr ⟨py, hm, rfl⟩))
      · exact Or.inr (Or.inr fun hm => h (mem_image.mpr ⟨pz, hm, rfl⟩))
    -- Extract p0 ∈ W, p1, p2 ∈ S forming a monochromatic {a, b}-triangle with p1 ∉ W ∨ p2 ∉ W!
    have hex_step : ∃ p0 ∈ W, ∃ p1 ∈ S, ∃ p2 ∈ S, p0 ≠ p1 ∧ p1 ≠ p2 ∧ p0 ≠ p2 ∧
        (p1 ∉ W ∨ p2 ∉ W) ∧
        ((h (z42 p1 - z42 p0) = a ∧ h (z42 p2 - z42 p1) = a ∧ h (z42 p2 - z42 p0) = a) ∨
         (h (z42 p1 - z42 p0) = b ∧ h (z42 p2 - z42 p1) = b ∧ h (z42 p2 - z42 p0) = b)) := by
      have sym3 : ∀ {c : Fin 5} {u v : ZMod 546}, u ≠ v → h (v - u) = c → h (u - v) = c := by
        intro c u v huv hc
        have hne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
        have heq : u - v = -(v - u) := by abel
        rw [heq, H.symm _ hne]; exact hc
      have hne_xy : px ≠ py := fun e => hxy (by rw [e])
      have hne_yz : py ≠ pz := fun e => hyz (by rw [e])
      have hne_xz : px ≠ pz := fun e => hxz (by rw [e])
      rcases hinW with hxW | hyW | hzW
      · refine ⟨px, hxW, py, hpyS, pz, hpzS, hne_xy, hne_yz, hne_xz, ?_, htri⟩
        rcases houtW with h | h | h
        · exact (h hxW).elim
        · exact Or.inl h
        · exact Or.inr h
      · refine ⟨py, hyW, px, hpxS, pz, hpzS, hne_xy.symm, hne_xz, hne_yz, ?_, ?_⟩
        · rcases houtW with h | h | h
          · exact Or.inl h
          · exact (h hyW).elim
          · exact Or.inr h
        · rcases htri with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inl ⟨sym3 hxy c1, c3, c2⟩
          · exact Or.inr ⟨sym3 hxy c1, c3, c2⟩
      · refine ⟨pz, hzW, px, hpxS, py, hpyS, hne_xz.symm, hne_xy, hne_yz.symm, ?_, ?_⟩
        · rcases houtW with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (h hzW).elim
        · rcases htri with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
          · exact Or.inl ⟨sym3 hxz c3, c1, sym3 hyz c2⟩
          · exact Or.inr ⟨sym3 hxz c3, c1, sym3 hyz c2⟩
    obtain ⟨p0, hp0W, p1, hp1S, p2, hp2S, hp01, hp12, hp02, hout12, htriP⟩ := hex_step
    -- Transport p0, p1, p2 via shiftPt · hh neg to t, v1, v2!
    let t := shiftPt p0 hh neg
    let s1 := shiftPt p1 hh neg
    let s2 := shiftPt p2 hh neg
    have hp042 := hS_lt p0 (hWsub hp0W)
    have hp142 := hS_lt p1 hp1S
    have hp242 := hS_lt p2 hp2S
    have ht42 := shiftPt_lt hp042 hhh neg
    have hs142 := shiftPt_lt hp142 hhh neg
    have hs242 := shiftPt_lt hp242 hhh neg
    have htw : t ∈ w := List.mem_toFinset.mp (hWimg ▸ mem_image.mpr ⟨p0, hp0W, rfl⟩)
    -- Show the two displacements d1 = sub42 s1 t and d2 = sub42 s2 t belong to signed42 Fa (or Fb) and form a link!
    have hs_ne1 : t ≠ s1 := fun e => hp01 (shiftPt_inj hhh neg hp042 hp142 e)
    have hs_ne2 : t ≠ s2 := fun e => hp02 (shiftPt_inj hhh neg hp042 hp242 e)
    have hs_ne12 : s1 ≠ s2 := fun e => hp12 (shiftPt_inj hhh neg hp142 hp242 e)
    let d1 := sub42 s1 t
    let d2 := sub42 s2 t
    have hd142 := sub42_lt hs142 ht42
    have hd242 := sub42_lt hs242 ht42
    have hd12_ne : d1 ≠ d2 := by
      intro e; apply hs_ne12
      apply z42_inj hs142 hs242
      have := congrArg z42 e
      rw [z42_sub hs142 ht42, z42_sub hs242 ht42] at this
      exact sub_left_inj.mp this
    -- Prove (min d1 d2, max d1 d2) ∈ bd.links!
    let lx := min d1 d2
    let ly := max d1 d2
    have hlxy_in : (lx, ly) ∈ bd.links := by
      have hdiff_mem : ∀ (c : Fin 5) (Fc : List Nat), (∀ d, d ∈ Fc ↔ d ∈ Fs c) →
          h (z42 p1 - z42 p0) = c → h (z42 p2 - z42 p1) = c → h (z42 p2 - z42 p0) = c →
          d1 ∈ signed42 Fc ∧ d2 ∈ signed42 Fc ∧ sub42 ly lx ∈ signed42 Fc := by
        intro c Fc hFc hc1 hc2 hc3
        have hFc_v : ∀ d ∈ Fc, 1 ≤ d ∧ d ≤ 21 := fun d hd => H.validF c d ((hFc d).mp hd)
        obtain ⟨⟨e1, he1, eq1⟩, ⟨e2, he2, eq2⟩, ⟨e3, he3, eq3⟩⟩ :=
          H.exact_tri c (z42 p0) (z42 p1) (z42 p2)
            (fun e => hp01 (z42_inj hp042 hp142 e))
            (fun e => hp12 (z42_inj hp142 hp242 e))
            (fun e => hp02 (z42_inj hp042 hp242 e)) hc1 hc2 hc3
        have to_sFc : ∀ {u v e : Nat}, u < 42 → v < 42 → e ∈ signed42 (Fs c) →
            z42 v - z42 u = z42 e →
            sub42 (shiftPt v hh neg) (shiftPt u hh neg) ∈ signed42 Fc := by
          intro u v e hu hv heS heEq
          have ⟨he0, he42, heF⟩ := (mem_signed42_iff (H.validF c)).mp heS
          have hsu := shiftPt_lt hu hhh neg; have hsv := shiftPt_lt hv hhh neg
          have hsub_ne : sub42 (shiftPt v hh neg) (shiftPt u hh neg) ≠ 0 := by
            intro h0
            have huv : shiftPt v hh neg = shiftPt u hh neg := by
              have := congrArg z42 h0
              rw [z42_sub hsv hsu, show z42 0 = 0 by decide] at this
              exact z42_inj hsv hsu (sub_eq_zero.mp this)
            have : v = u := shiftPt_inj hhh neg hv hu huv
            subst this; rw [sub_self] at heEq
            exact absurd ((z42_eq_zero_iff he42).mp heEq.symm) (by omega)
          rw [mem_signed42_iff hFc_v]
          refine ⟨by omega, sub42_lt hsv hsu, ?_⟩
          have hf1 : fold42 (sub42 (shiftPt v hh neg) (shiftPt u hh neg)) 0 =
              fold42 (shiftPt v hh neg) (shiftPt u hh neg) :=
            fold42_sub42_zero hsv hsu
          rw [hf1, fold42_shiftPt hv hu hhh neg]
          have hs : sub42 v u = e := z42_inj (sub42_lt hv hu) he42 ((z42_sub hv hu).trans heEq)
          have hf2 : fold42 v u = fold42 e 0 := by rw [← hs, fold42_sub42_zero hv hu]
          exact (hFc _).mpr (hf2 ▸ heF)
        have hd1m := to_sFc hp042 hp142 he1 eq1
        have hd2m := to_sFc hp042 hp242 he3 eq3
        have hd12m : sub42 s2 s1 ∈ signed42 Fc := to_sFc hp142 hp242 he2 eq2
        have hd21m : sub42 s1 s2 ∈ signed42 Fc := by
          have ⟨_, h42, hf⟩ := (mem_signed42_iff hFc_v).mp hd12m
          rw [mem_signed42_iff hFc_v]
          have hne : sub42 s1 s2 ≠ 0 := by
            intro h0; apply hs_ne12
            have := congrArg z42 h0
            rw [z42_sub hs142 hs242, show z42 0 = 0 by decide] at this
            exact z42_inj hs142 hs242 (sub_eq_zero.mp this)
          refine ⟨by omega, sub42_lt hs142 hs242, ?_⟩
          have heq_f : fold42 (sub42 s1 s2) 0 = fold42 (sub42 s2 s1) 0 := by
            rw [fold42_sub42_zero hs142 hs242, fold42_sub42_zero hs242 hs142, fold42_symm]
          rwa [heq_f]
        have hsub_lylx : sub42 ly lx = sub42 s2 s1 ∨ sub42 ly lx = sub42 s1 s2 := by
          unfold lx ly
          by_cases hlt : d1 ≤ d2
          · left
            rw [min_eq_left hlt, max_eq_right hlt]
            apply z42_inj (sub42_lt hd242 hd142) (sub42_lt hs242 hs142)
            rw [z42_sub hd242 hd142, z42_sub hs242 hs142, z42_sub hs242 ht42, z42_sub hs142 ht42]; abel
          · right
            rw [min_eq_right (by omega), max_eq_left (by omega)]
            apply z42_inj (sub42_lt hd142 hd242) (sub42_lt hs142 hs242)
            rw [z42_sub hd142 hd242, z42_sub hs142 hs242, z42_sub hs142 ht42, z42_sub hs242 ht42]; abel
        exact ⟨hd1m, hd2m, hsub_lylx.elim (fun e => e ▸ hd12m) (fun e => e ▸ hd21m)⟩
      simp only [Bool.and_eq_true, List.all_eq_true, elem_true] at hlinks_ok
      have hlx_lt_ly : lx < ly := by unfold lx ly; omega
      rcases htriP with ⟨ha1, ha2, ha3⟩ | ⟨hb1, hb2, hb3⟩
      · obtain ⟨m1, m2, m12⟩ := hdiff_mem a bd.info.Fa hFa_iff ha1 ha2 ha3
        have mlx : lx ∈ signed42 bd.info.Fa := by
          rcases le_total d1 d2 with h | h <;> simp [lx, h, m1, m2]
        have mly : ly ∈ signed42 bd.info.Fa := by
          rcases le_total d1 d2 with h | h <;> simp [ly, h, m1, m2]
        have hlk := hlinks_ok.1.2 lx mlx ly mly
        simp only [hlx_lt_ly, m12, decide_true, and_self, ↓reduceIte, elem_true] at hlk
        exact hlk
      · obtain ⟨m1, m2, m12⟩ := hdiff_mem b bd.info.Fb hFb_iff hb1 hb2 hb3
        have mlx : lx ∈ signed42 bd.info.Fb := by
          rcases le_total d1 d2 with h | h <;> simp [lx, h, m1, m2]
        have mly : ly ∈ signed42 bd.info.Fb := by
          rcases le_total d1 d2 with h | h <;> simp [ly, h, m1, m2]
        have hlk := hlinks_ok.2 lx mlx ly mly
        simp only [hlx_lt_ly, m12, decide_true, and_self, ↓reduceIte, elem_true] at hlk
        exact hlk
    -- Apply connGoC_sound to (w, t, lx, ly)!
    obtain ⟨cw0, cw1, hone⟩ := connGoC_sound bd.b1 bd.b2 bd.b3r bd.getC bd.C.length bd.links
      bd.C bd.wits hsteps w hwC t htw lx ly hlxy_in
    -- Notice {add42 t lx, add42 t ly} = {s1, s2}!
    have hadd_d1 : add42 t d1 = s1 := by
      apply z42_inj (add42_lt ht42 hd142) hs142
      rw [z42_add ht42 hd142, z42_sub hs142 ht42]; abel
    have hadd_d2 : add42 t d2 = s2 := by
      apply z42_inj (add42_lt ht42 hd242) hs242
      rw [z42_add ht42 hd242, z42_sub hs242 ht42]; abel
    let v1 := add42 t lx
    let v2 := add42 t ly
    have hv12 : (v1 = s1 ∧ v2 = s2) ∨ (v1 = s2 ∧ v2 = s1) := by
      unfold v1 v2 lx ly
      by_cases hle : d1 ≤ d2
      · left; rw [min_eq_left hle, max_eq_right hle]; exact ⟨hadd_d1, hadd_d2⟩
      · right; rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨hadd_d2, hadd_d1⟩
    -- Define W' = W ∪ {p1, p2} ⊆ S (strictly larger than W!)
    let W' := W ∪ {p1, p2}
    have hW'sub : W' ⊆ S := union_subset hWsub (by intro x hx; simp at hx; rcases hx with rfl|rfl <;> assumption)
    have hW'gt : W.card < W'.card := by
      apply card_lt_card; rw [Finset.ssubset_iff_subset_ne]
      refine ⟨subset_union_left, fun e => ?_⟩
      rcases hout12 with h | h
      · exact h (e ▸ by simp [W'])
      · exact h (e ▸ by simp [W'])
    -- Check h1 && h2 = false (since at least one of s1, s2 is NOT in w!)
    have hnot_both : ¬ (w.elem v1 = true ∧ w.elem v2 = true) := by
      rintro ⟨e1, e2⟩
      have m1 : v1 ∈ w := elem_true.mp e1
      have m2 : v2 ∈ w := elem_true.mp e2
      have in_W : ∀ p ∈ S, shiftPt p hh neg ∈ w → p ∈ W := by
        intro p hp hmw
        have hm := hWimg.symm ▸ List.mem_toFinset.mpr hmw
        obtain ⟨q, hqW, hqe⟩ := mem_image.mp hm
        have := shiftPt_inj hhh neg (hS_lt q (hWsub hqW)) (hS_lt p hp) hqe
        rwa [← this]
      rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · rw [hv1] at m1; rw [hv2] at m2
        rcases hout12 with h | h
        · exact h (in_W p1 hp1S m1)
        · exact h (in_W p2 hp2S m2)
      · rw [hv1] at m1; rw [hv2] at m2
        rcases hout12 with h | h
        · exact h (in_W p1 hp1S m2)
        · exact h (in_W p2 hp2S m1)
    -- Unfold checkOneStep!
    change checkOneStep bd.b1 bd.b2 bd.b3r bd.getC bd.C.length w v1 v2 cw0 = some cw1 at hone
    have hb_false : (w.elem v1 && w.elem v2) = false := by
      cases h1 : w.elem v1 with
      | false => rfl
      | true =>
        cases h2 : w.elem v2 with
        | false => rfl
        | true => exact (hnot_both ⟨h1, h2⟩).elim
    let newVs := if w.elem v1 then [v2] else if w.elem v2 then [v1] else [v1, v2]
    let w' := if w.elem v1 then v2 :: w else if w.elem v2 then v1 :: w else v1 :: v2 :: w
    -- Every element of w' is shiftPt p hh neg for a unique p ∈ W', and W'.image (shiftPt · hh neg) = w'.toFinset!
    have hW'img : W'.image (fun p => shiftPt p hh neg) = w'.toFinset := by
      ext u
      have hu_iff : u ∈ W'.image (fun p => shiftPt p hh neg) ↔ u ∈ w ∨ u = v1 ∨ u = v2 := by
        simp only [W', image_union, mem_union, hWimg, List.mem_toFinset, image_insert, image_singleton,
          mem_insert, mem_singleton]
        change (u ∈ w ∨ u = s1 ∨ u = s2) ↔ u ∈ w ∨ u = v1 ∨ u = v2
        rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
        · rw [hv1, hv2]
        · rw [hv1, hv2]; exact ⟨fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
            fun h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
      rw [hu_iff, List.mem_toFinset]
      dsimp only [w']
      by_cases e1 : w.elem v1 = true
      · have m1 : v1 ∈ w := elem_true.mp e1
        simp only [e1, ↓reduceIte, List.mem_cons]
        exact ⟨fun h => by rcases h with h|rfl|rfl; exact Or.inr h; exact Or.inr m1; exact Or.inl rfl,
          fun h => by rcases h with rfl|h; exact Or.inr (Or.inr rfl); exact Or.inl h⟩
      · by_cases e2 : w.elem v2 = true
        · have m2 : v2 ∈ w := elem_true.mp e2
          simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          exact ⟨fun h => by rcases h with h|rfl|rfl; exact Or.inr h; exact Or.inl rfl; exact Or.inr m2,
            fun h => by rcases h with rfl|h; exact Or.inr (Or.inl rfl); exact Or.inl h⟩
        · simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          exact ⟨fun h => by rcases h with h|rfl|rfl; exact Or.inr (Or.inr h); exact Or.inl rfl; exact Or.inr (Or.inl rfl),
            fun h => by rcases h with rfl|rfl|h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exact Or.inl h⟩
    have hw'_nd : w'.Nodup := by
      have hv12_ne : v1 ≠ v2 := by rcases hv12 with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩; rw [hv1, hv2]; exact hs_ne12; rw [hv1, hv2]; exact hs_ne12.symm
      dsimp only [w']
      by_cases e1 : w.elem v1 = true
      · have ne2 : v2 ∉ w := fun m => hnot_both ⟨e1, elem_true.mpr m⟩
        simp only [e1, ↓reduceIte, List.nodup_cons]
        exact ⟨ne2, hw_nd⟩
      · by_cases e2 : w.elem v2 = true
        · have ne1 : v1 ∉ w := fun m => e1 (elem_true.mpr m)
          simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
          exact ⟨ne1, hw_nd⟩
        · have ne1 : v1 ∉ w := fun m => e1 (elem_true.mpr m)
          have ne2 : v2 ∉ w := fun m => e2 (elem_true.mpr m)
          simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_cons, not_or]
          exact ⟨⟨hv12_ne, ne1⟩, ne2, hw_nd⟩
    have hw'_pull : ∀ u ∈ w', ∃ p ∈ S, shiftPt p hh neg = u := by
      intro u hu
      have hm := hW'img.symm ▸ List.mem_toFinset.mpr hu
      obtain ⟨p, hpW', rfl⟩ := mem_image.mp hm
      exact ⟨p, hW'sub hpW', rfl⟩
    -- Prove hasBad1New = false!
    have hnb1 : hasBad1New bd.b1 newVs w' = false := by
      by_contra htr
      have htr' : hasBad1New bd.b1 newVs w' = true := Bool.eq_true_of_not_eq_false htr
      simp only [hasBad1New, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at htr'
      obtain ⟨u, huN, v, hvW', huv, hb1u⟩ := htr'
      have huW' : u ∈ w' := by
        dsimp only [newVs, w'] at huN ⊢
        by_cases e1 : w.elem v1 = true
        · simp only [e1, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at huN ⊢
          exact Or.inl huN
        · by_cases e2 : w.elem v2 = true
          · simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at huN ⊢
            exact Or.inl huN
          · simp only [e1, e2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at huN ⊢
            rcases huN with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
      obtain ⟨pu, hpuS, rfl⟩ := hw'_pull u huW'
      obtain ⟨pv, hpvS, rfl⟩ := hw'_pull v hvW'
      have hpuv : pu ≠ pv := fun e => huv (by rw [e])
      rw [fold42_shiftPt (hS_lt pu hpuS) (hS_lt pv hpvS) hhh neg] at hb1u
      rw [h_no_b1 pu hpuS pv hpvS hpuv] at hb1u
      exact Bool.noConfusion hb1u
    rw [checkOneStep_eq_stepWitCheck bd w v1 v2 cw0 hb_false hnb1] at hone
    change stepWitCheck bd w' cw0 = some cw1 at hone
    -- Match on cw0!
    cases cw0 with
    | nil => simp [stepWitCheck] at hone
    | cons wit rest =>
      cases wit with
      | b2 u1 v1' u2 v2' =>
        simp only [stepWitCheck] at hone
        split_ifs at hone with hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, elem_true] at hcond
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, m1⟩, m2⟩, m3⟩, m4⟩, hb2⟩ := hcond
        obtain ⟨pu1, hpu1, rfl⟩ := hw'_pull u1 m1
        obtain ⟨pv1, hpv1, rfl⟩ := hw'_pull v1' m2
        obtain ⟨pu2, hpu2, rfl⟩ := hw'_pull u2 m3
        obtain ⟨pv2, hpv2, rfl⟩ := hw'_pull v2' m4
        rw [fold42_shiftPt (hS_lt pu1 hpu1) (hS_lt pv1 hpv1) hhh neg,
            fold42_shiftPt (hS_lt pu2 hpu2) (hS_lt pv2 hpv2) hhh neg] at hb2
        rw [h_no_b2 pu1 hpu1 pv1 hpv1 pu2 hpu2 pv2 hpv2 (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))] at hb2
        exact Bool.noConfusion hb2
      | b3 u1 v1' u2 v2' u3 v3' =>
        simp only [stepWitCheck] at hone
        split_ifs at hone with hcond
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, elem_true] at hcond
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩, m6⟩, hb3⟩ := hcond
        obtain ⟨pu1, hpu1, rfl⟩ := hw'_pull u1 m1
        obtain ⟨pv1, hpv1, rfl⟩ := hw'_pull v1' m2
        obtain ⟨pu2, hpu2, rfl⟩ := hw'_pull u2 m3
        obtain ⟨pv2, hpv2, rfl⟩ := hw'_pull v2' m4
        obtain ⟨pu3, hpu3, rfl⟩ := hw'_pull u3 m5
        obtain ⟨pv3, hpv3, rfl⟩ := hw'_pull v3' m6
        rw [fold42_shiftPt (hS_lt pu1 hpu1) (hS_lt pv1 hpv1) hhh neg,
            fold42_shiftPt (hS_lt pu2 hpu2) (hS_lt pv2 hpv2) hhh neg,
            fold42_shiftPt (hS_lt pu3 hpu3) (hS_lt pv3 hpv3) hhh neg] at hb3
        rw [h_no_b3 pu1 hpu1 pv1 hpv1 pu2 hpu2 pv2 hpv2 pu3 hpu3 pv3 hpv3
          (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e])) (fun e => h3 (by rw [e]))] at hb3
        exact Bool.noConfusion hb3
      | ok ci h' neg' =>
        simp only [stepWitCheck] at hone
        split_ifs at hone with hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
          elem_true] at hcond
        obtain ⟨⟨⟨hci, hh'⟩, hlen_eq⟩, hall_in⟩ := hcond
        let tgt := bd.getC ci
        have htgt_in_C : tgt ∈ bd.C := by
          simp only [List.all_eq_true, beq_iff_eq] at hgetC_ok
          have hget := hgetC_ok ci (List.mem_range.mpr hci)
          have hsome : bd.C[ci]? = some tgt := hget
          exact List.mem_of_getElem? hsome
        have htgt_nd : tgt.Nodup := (isNodup_iff_nodup tgt).mp (hCall tgt htgt_in_C).1.1.1
        -- Compose the two affine maps shiftPt · hh neg and shiftPt · h' neg'!
        obtain ⟨h3, hh3, neg3, hcomp⟩ := shiftPt_comp hhh hh' neg neg'
        have hW'img3 : W'.image (fun p => shiftPt p h3 neg3) = tgt.toFinset := by
          apply eq_of_subset_of_card_le
          · intro y hy
            obtain ⟨p, hpW', rfl⟩ := mem_image.mp hy
            rw [← hcomp p (hS_lt p (hW'sub hpW'))]
            have hpw' : shiftPt p hh neg ∈ w' := List.mem_toFinset.mp (hW'img ▸ mem_image.mpr ⟨p, hpW', rfl⟩)
            exact List.mem_toFinset.mpr (hall_in _ hpw')
          · have hc1 : (W'.image (fun p => shiftPt p h3 neg3)).card = W'.card :=
              card_image_of_injOn (fun p hp q hq e => shiftPt_inj hh3 neg3 (hS_lt p (hW'sub hp)) (hS_lt q (hW'sub hq)) e)
            have hc2 : W'.card = w'.length := by
              have hinj : Set.InjOn (fun p => shiftPt p hh neg) (W' : Set Nat) :=
                fun p hp q hq e => shiftPt_inj hhh neg (hS_lt p (hW'sub hp)) (hS_lt q (hW'sub hq)) e
              rw [← List.toFinset_card_of_nodup hw'_nd, ← hW'img, card_image_of_injOn hinj]
            rw [hc1, hc2, List.toFinset_card_of_nodup htgt_nd, hlen_eq]
        have hW'G : W' ∈ GoodW := mem_filter.mpr ⟨mem_powerset.mpr hW'sub,
          hWne.mono subset_union_left, tgt, htgt_in_C, h3, hh3, neg3, hW'img3⟩
        have hle_max := hWmax W' hW'G
        omega
  rcases hdich with ⟨Z, hZsub, hZconn, hZbig⟩ | ⟨hr_eq, hma, hmb, Z, hZsub, hZconn, hZ6, T1, T2, hT1, hT2, hdisj, hc1, hc2, hcl1, hcl2⟩
  · exact no_bad_Z Z hZsub hZconn (card_pos.mp (by omega)) (Or.inl hZbig)
  · have hFa_ne : bd.info.Fa ≠ [] := by
      intro e; have h1 : Fs a = [] := by
        cases h' : Fs a with
        | nil => rfl
        | cons x _ => have := (hFa_iff x).mpr (by simp [h']); rw [e] at this; simp at this
      simp [h1] at hma
    have hFb_ne : bd.info.Fb ≠ [] := by
      intro e; have h1 : Fs b = [] := by
        cases h' : Fs b with
        | nil => rfl
        | cons x _ => have := (hFb_iff x).mpr (by simp [h']); rw [e] at this; simp at this
      simp [h1] at hmb
    exact no_bad_Z Z hZsub hZconn (card_pos.mp (by omega))
      (Or.inr ⟨hr_eq, hFa_ne, hFb_ne, hZ6, T1, T2, hT1, hT2, hdisj, hc1, hc2, hcl1, hcl2⟩)

/-! ### Section 2.4: Full 34-Partition DP Contradiction -/

private theorem card_even_of_neg_inv {S : Finset (ZMod 546)}
    (h0 : (0 : ZMod 546) ∉ S) (h273 : (273 : ZMod 546) ∉ S)
    (hneg : ∀ x ∈ S, -x ∈ S) : S.card % 2 = 0 := by
  classical
  let Slo := S.filter fun x => x.val < 273
  let Shi := S.filter fun x => 273 < x.val
  have hdisj : Disjoint Slo Shi := Finset.disjoint_left.mpr fun x h1 h2 => by
    have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega
  have hunion : Slo ∪ Shi = S := by
    ext x; simp only [Slo, Shi, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hv0 : x.val ≠ 0 := fun e =>
        h0 ((ZMod.val_injective 546 (e.trans (by decide : (0 : Nat) = (0 : ZMod 546).val))) ▸ hx)
      have hv273 : x.val ≠ 273 := fun e =>
        h273 ((ZMod.val_injective 546 (e.trans (by decide : (273 : Nat) = (273 : ZMod 546).val))) ▸ hx)
      by_cases hlt : x.val < 273
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, by omega⟩
  have himg : Slo.image (fun x => -x) = Shi := by
    ext y
    simp only [mem_image, Slo, Shi, mem_filter]
    constructor
    · rintro ⟨x, ⟨hxS, hxlt⟩, rfl⟩
      have hx0 : x ≠ 0 := fun e => h0 (e ▸ hxS)
      have hnv : (-x).val = 546 - x.val := by rw [ZMod.neg_val]; simp [hx0]
      exact ⟨hneg x hxS, by omega⟩
    · rintro ⟨hyS, hylt⟩
      have hy0 : y ≠ 0 := fun e => h0 (e ▸ hyS)
      have hnv : (-y).val = 546 - y.val := by rw [ZMod.neg_val]; simp [hy0]
      have hylt546 := y.val_lt
      exact ⟨-y, ⟨hneg y hyS, by omega⟩, neg_neg y⟩
  have hcard_eq : Slo.card = Shi.card := by
    rw [← himg, card_image_of_injective _ neg_injective]
  have htot : S.card = Slo.card + Shi.card := by rw [← hunion, card_union_of_disjoint hdisj]
  omega

private def maskFinset (m : Nat) : Finset (Fin 5) :=
  (univ : Finset (Fin 5)).filter fun i => (m / (2 ^ i.val)) % 2 = 1

private theorem computePartBGo_zero (Fs covs : List (List Nat)) (pms : List (Nat × Nat × PairMethod))
    (m : Nat) (acc : Array Nat) : computePartBGo Fs covs pms 0 m acc = acc := rfl

private theorem computePartBGo_succ (Fs covs : List (List Nat)) (pms : List (Nat × Nat × PairMethod))
    (rem m : Nat) (acc : Array Nat) :
    computePartBGo Fs covs pms (rem + 1) m acc =
      computePartBGo Fs covs pms rem (m + 1) (acc.push (computePartBStep Fs covs pms m acc)) := rfl

private theorem computePartBGo_spec (Fs covs : List (List Nat)) (pms : List (Nat × Nat × PairMethod)) :
    ∀ rem m (acc : Array Nat), acc.size = m →
      (computePartBGo Fs covs pms rem m acc).size = m + rem ∧
      (∀ k < m, (computePartBGo Fs covs pms rem m acc)[k]! = acc[k]!) ∧
      (∀ k, m ≤ k → k < m + rem →
        (computePartBGo Fs covs pms rem m acc)[k]! =
          computePartBStep Fs covs pms k ((computePartBGo Fs covs pms (k - m) m acc))) := by
  intro rem
  induction rem with
  | zero =>
    intro m acc hsz
    refine ⟨by rw [computePartBGo_zero]; omega, fun k _ => by rw [computePartBGo_zero], fun k h1 h2 => by omega⟩
  | succ rem ih =>
    intro m acc hsz
    let acc1 := acc.push (computePartBStep Fs covs pms m acc)
    have hsz1 : acc1.size = m + 1 := by simp [acc1, hsz]
    obtain ⟨h1, h2, h3⟩ := ih (m + 1) acc1 hsz1
    refine ⟨by rw [computePartBGo_succ]; change (computePartBGo Fs covs pms rem (m + 1) acc1).size = _; omega, ?_, ?_⟩
    · intro k hk
      rw [computePartBGo_succ]
      change (computePartBGo Fs covs pms rem (m + 1) acc1)[k]! = acc[k]!
      rw [h2 k (by omega)]
      exact array_getElem!_push_lt acc _ (hsz ▸ hk)
    · intro k hk1 hk2
      rw [computePartBGo_succ]
      change (computePartBGo Fs covs pms rem (m + 1) acc1)[k]! = _
      by_cases hkm : k = m
      · subst hkm
        rw [h2 k (by omega), Nat.sub_self, computePartBGo_zero]
        dsimp only [acc1]
        rw [← hsz]
        exact array_getElem!_push_eq acc _
      · have hgt : m + 1 ≤ k := by omega
        have hstep := h3 k hgt (by omega)
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        rw [hsub, computePartBGo_succ]
        exact hstep

private theorem list_sum_filter_map (l : List Nat) (p : Nat → Bool) (f : Nat → Nat) :
    ((l.filter p).map f).sum = (l.map fun i => if p i = true then f i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a <;> simp [hp, ih]

/-- Every one of the 34 colour partitions in `partF` yields a contradiction. -/
theorem cyclicSpec_contradiction (p : Fin 34) {h : ZMod 546 → Fin 5}
    (H : CyclicSpec h (fun i => (partF[p.val]!)[i.val]!)) : False := by
  classical
  have hbasic := List.all_eq_true.mp cert_parts_basic p.val (List.mem_range.mpr p.isLt)
  have heval := List.all_eq_true.mp cert_all_parts34 p.val (List.mem_range.mpr p.isLt)
  -- Unpack partF[p], partCover[p], partPairMethods[p]
  obtain ⟨Fs, hFs⟩ : ∃ Fs, partF[p.val]? = some Fs := by
    cases h' : partF[p.val]? with
    | none => rw [h'] at hbasic; exact Bool.noConfusion hbasic
    | some Fs => exact ⟨Fs, rfl⟩
  obtain ⟨covs, hcovs⟩ : ∃ covs, partCover[p.val]? = some covs := by
    cases h' : partCover[p.val]? with
    | none => rw [hFs, h'] at hbasic; exact Bool.noConfusion hbasic
    | some covs => exact ⟨covs, rfl⟩
  obtain ⟨pms, hpms⟩ : ∃ pms, partPairMethods[p.val]? = some pms := by
    cases h' : partPairMethods[p.val]? with
    | none => unfold evalPart34 at heval; rw [hFs, hcovs, h'] at heval; exact Bool.noConfusion heval
    | some pms => exact ⟨pms, rfl⟩
  have hFs_eq : partF[p.val]! = Fs := list_getElem!_of_some hFs
  rw [hFs_eq] at H
  simp only [hFs, hcovs] at hbasic
  simp only [evalPart34, hFs, hcovs, hpms, Bool.and_eq_true] at heval
  obtain ⟨hpmOk, hmaxLt⟩ := heval
  simp only [Bool.and_eq_true, beq_iff_eq] at hbasic
  obtain ⟨⟨hFlen, hClen⟩, hbasicAll⟩ := hbasic
  have hmono_i : ∀ i : Fin 5, checkMono3 (Fs[i.val]!) = true := by
    intro i
    have hi := List.all_eq_true.mp hbasicAll i.val (List.mem_range.mpr i.isLt)
    have hFsi : Fs[i.val]? = some (Fs[i.val]!) := list_getElem?_eq_some_getElem! (by omega)
    have hCi : covs[i.val]? = some (covs[i.val]!) := list_getElem?_eq_some_getElem! (by omega)
    simp only [hFsi, hCi, Bool.and_eq_true] at hi
    exact hi.1.1.2
  have hcov_i : ∀ i : Fin 5, checkCover (Fs[i.val]!) (covs[i.val]!) = true := by
    intro i
    have hi := List.all_eq_true.mp hbasicAll i.val (List.mem_range.mpr i.isLt)
    have hFsi : Fs[i.val]? = some (Fs[i.val]!) := list_getElem?_eq_some_getElem! (by omega)
    have hCi : covs[i.val]? = some (covs[i.val]!) := list_getElem?_eq_some_getElem! (by omega)
    simp only [hFsi, hCi, Bool.and_eq_true] at hi
    exact hi.1.2
  have hB1 : ∀ i : Fin 5, ∀ Y, IsClique h {i} Y → Y.card ≤ (if (Fs[i.val]!).isEmpty then 2 else 3) := by
    intro i Y hY
    by_cases he : (Fs[i.val]!).isEmpty = true
    · simp only [he, ↓reduceIte]
      exact B_mono_empty H (List.isEmpty_iff.mp he) hY
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      exact B_mono_three H (hmono_i i) hY
  have hB1_3 : ∀ i : Fin 5, ∀ Y, IsClique h {i} Y → Y.card ≤ 3 := fun i Y hY =>
    (hB1 i Y hY).trans (by split_ifs <;> omega)
  let B := computePartB Fs covs pms
  have hBspec := computePartBGo_spec Fs covs pms 31 0 #[] rfl
  -- Prove by strong induction on m < 31 that every (maskFinset m)-clique X has X.card ≤ B[m]!
  have hB_sound : ∀ m < 31, ∀ X : Finset (ZMod 546), IsClique h (maskFinset m) X → X.card ≤ B[m]! := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm31 X hX
      have hBm : B[m]! = computePartBStep Fs covs pms m (computePartBGo Fs covs pms m 0 #[]) := by
        simpa [B, computePartB] using hBspec.2.2 m (Nat.zero_le m) hm31
      have hprev_eq : ∀ k < m, (computePartBGo Fs covs pms m 0 #[])[k]! = B[k]! := by
        intro k hk
        have hs1 := computePartBGo_spec Fs covs pms m 0 #[] rfl
        have hs2 := computePartBGo_spec Fs covs pms (31 - m) m (computePartBGo Fs covs pms m 0 #[]) (by simpa using hs1.1)
        have hgo_split : ∀ a b st acc, computePartBGo Fs covs pms (a + b) st acc =
            computePartBGo Fs covs pms b (st + a) (computePartBGo Fs covs pms a st acc) := by
          intro a; induction a with
          | zero => intro b st acc; rw [Nat.zero_add, Nat.add_zero, computePartBGo_zero]
          | succ a iha =>
            intro b st acc
            rw [Nat.succ_add, computePartBGo_succ, computePartBGo_succ, iha]
            have heq : st + 1 + a = st + (a + 1) := by omega
            rw [heq]
        have hBeq : B = computePartBGo Fs covs pms (31 - m) m (computePartBGo Fs covs pms m 0 #[]) := by
          unfold B computePartB
          have : 31 = m + (31 - m) := by omega
          conv_lhs => rw [this]
          simpa using hgo_split m (31 - m) 0 #[]
        rw [hBeq, hs2.2.1 k hk]
      rw [hBm]
      unfold computePartBStep
      dsimp +zetaDelta only
      set bits := (List.range 5).filter fun i => (m / (2 ^ i)) % 2 == 1 with hbits_def
      have hbits_sorted : bits.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
      have hbits_mem : ∀ i : Fin 5, i.val ∈ bits ↔ i ∈ maskFinset m := by
        intro i; simp [bits, maskFinset, i.isLt]
      have hbits_lt : ∀ x ∈ bits, x < 5 := fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1
      -- Case split on bits!
      match hbe : bits with
      | [] =>
        have hempty : maskFinset m = ∅ := by
          ext i; simp only [notMem_empty, iff_false]
          intro hi; have := (hbits_mem i).mpr hi; simp at this
        rw [hempty] at hX; exact B_empty hX
      | [a] =>
        have ha5 : a < 5 := hbits_lt a (by simp)
        let fa : Fin 5 := ⟨a, ha5⟩
        have hset : maskFinset m = {fa} := by
          ext i; rw [← hbits_mem i]; simp [fa, Fin.ext_iff]
        rw [hset] at hX
        simpa [List.isEmpty_iff] using hB1 fa X hX
      | [a, b] =>
        have ha5 : a < 5 := hbits_lt a (by simp)
        have hb5 : b < 5 := hbits_lt b (by simp)
        have hab_lt : a < b := by simpa using hbits_sorted
        let fa : Fin 5 := ⟨a, ha5⟩
        let fb : Fin 5 := ⟨b, hb5⟩
        have hfab : fa ≠ fb := fun e => absurd (congrArg Fin.val e) (by dsimp [fa, fb]; omega)
        have hset : maskFinset m = {fa, fb} := by
          ext i; rw [← hbits_mem i]; simp [fa, fb, Fin.ext_iff]
        rw [hset] at hX
        -- Retrieve the exact PairMethod verified by hpmOk!
        have hpm_ab := List.all_eq_true.mp (List.all_eq_true.mp hpmOk a (List.mem_range.mpr ha5)) b (List.mem_range.mpr hb5)
        simp only [hab_lt, ↓reduceIte] at hpm_ab
        cases hfind : pms.find? (fun (x, y, _) => x == a && y == b) with
        | none => simp [hfind] at hpm_ab
        | some entry =>
          rcases entry with ⟨ex, ey, pm⟩
          have hfind_sym : pms.find? (fun (x, y, _) => (x == a && y == b) || (x == b && y == a)) = some (ex, ey, pm) := by
            -- Note all entries in pms have x < y, and if find? found (ex, ey, pm) with x==a && y==b, wait:
            -- Could an earlier entry have x==b && y==a? NO, because every entry in pms has x < y and a < b!
            -- Even simpler: prove directly from `hfind` or check `find?` on the exact concrete pms!
            -- Wait: let's prove `∀ l, (∀ t ∈ l, t.1 < t.2.1) → a < b → find? (x==a&&y==b) l = find? ((x==a&&y==b)||(x==b&&y==a)) l`!
            have hall_lt : ∀ t ∈ pms, t.1 < t.2.1 := by
              -- Direct check from partPairMethods[p] (actually wait: we only know pms = partPairMethods[p]!)
              -- Even simpler: let's prove it via a 1-line `decide` over all 34 entries of `partPairMethods`!
              have hl := List.all_eq_true.mp partPairMethods_lt pms (List.mem_of_getElem? hpms)
              intro t ht; exact of_decide_eq_true (List.all_eq_true.mp hl t ht)
            have hpred : ∀ t ∈ pms, ((t.1 == a && t.2.1 == b) || (t.1 == b && t.2.1 == a)) = (t.1 == a && t.2.1 == b) := by
              intro t ht
              have hlt := hall_lt t ht
              by_cases hba : t.1 = b ∧ t.2.1 = a
              · omega
              have hbf : (t.1 == b && t.2.1 == a) = false := by
                cases h1 : t.1 == b with
                | false => rfl
                | true =>
                  cases h2 : t.2.1 == a with
                  | false => rfl
                  | true => exact (hba ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩).elim
              simp [hbf]
            suffices ∀ l : List (Nat × Nat × PairMethod),
                (∀ t ∈ l, ((t.1 == a && t.2.1 == b) || (t.1 == b && t.2.1 == a)) = (t.1 == a && t.2.1 == b)) →
                l.find? (fun (x, y, _) => (x == a && y == b) || (x == b && y == a)) =
                l.find? (fun (x, y, _) => x == a && y == b) by
              rw [this pms hpred]; exact hfind
            intro l hl
            induction l with
            | nil => rfl
            | cons t ts iht =>
              simp only [List.find?_cons]
              rw [hl t (by simp), iht (fun u hu => hl u (by simp [hu]))]
          simp only [hfind_sym]
          simp only [hfind] at hpm_ab
          have hFother_sub : ∀ d ∈ dedup (((List.range 5).filterMap fun k => if (k != a) = true ∧ (k != b) = true then Fs[k]? else none).flatten),
              ∃ c : Fin 5, c ≠ fa ∧ c ≠ fb ∧ d ∈ Fs[c.val]! := by
            intro d hd
            have hdedup_sub : ∀ l : List Nat, ∀ x ∈ dedup l, x ∈ l := by
              intro l; induction l with
              | nil => intro x hx; simp [dedup] at hx
              | cons y ys ihl =>
                intro x hx; simp only [dedup] at hx
                split_ifs at hx
                · exact List.mem_cons_of_mem y (ihl x hx)
                · simp only [List.mem_cons] at hx; rcases hx with rfl | hx
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem y (ihl x hx)
            have hflat := hdedup_sub _ d hd
            rw [List.mem_flatten] at hflat
            obtain ⟨L, hLm, hdL⟩ := hflat
            rw [List.mem_filterMap] at hLm
            obtain ⟨k, hk5, hkSome⟩ := hLm
            have hk_lt : k < 5 := List.mem_range.mp hk5
            by_cases hkne : (k != a) = true ∧ (k != b) = true
            · simp only [hkne, and_self, ↓reduceIte] at hkSome
              simp only [bne_iff_ne, ne_eq] at hkne
              have hLk : L = Fs[k]! := (list_getElem!_of_some hkSome).symm
              refine ⟨⟨k, hk_lt⟩, fun e => hkne.1 (congrArg Fin.val e), fun e => hkne.2 (congrArg Fin.val e), hLk ▸ hdL⟩
            · simp only [hkne, ↓reduceIte] at hkSome
              cases hkSome
          -- Match on PairMethod pm!
          cases pm with
          | clean =>
            simp only [pairCapOf, Bool.and_eq_true] at hpm_ab ⊢
            exact B_clean2 H hfab (List.isEmpty_iff.mp hpm_ab.1) (List.isEmpty_iff.mp hpm_ab.2) hX
          | triv cap =>
            simp only [pairCapOf, beq_iff_eq] at hpm_ab ⊢
            rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
            · simp
            · rw [clique_deg_sum hX hx, sum_pair hfab, hpm_ab]
              have hda := cover_nbr_card_le H (hcov_i fa) hX (x := x) (m := if (Fs[b]!).isEmpty then 2 else 3) (fun Y hY => by
                have heq : ({fa, fb} : Finset (Fin 5)).erase fa = {fb} := by ext u; simp; grind
                rw [heq] at hY; exact hB1 fb Y hY)
              have hdb := cover_nbr_card_le H (hcov_i fb) hX (x := x) (m := if (Fs[a]!).isEmpty then 2 else 3) (fun Y hY => by
                have heq : ({fa, fb} : Finset (Fin 5)).erase fb = {fa} := by ext u; simp; grind
                rw [heq] at hY; exact hB1 fa Y hY)
              dsimp only [fa, fb] at hda hdb ⊢
              omega
          | deg cap dA dB iA iB =>
            simp only [pairCapOf, Bool.and_eq_true, beq_iff_eq] at hpm_ab ⊢
            obtain ⟨⟨hcapEq, hiA⟩, hiB⟩ := hpm_ab
            rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
            · simp
            · let X0 := X.image (· - x)
              have hX0 : IsClique h {fa, fb} X0 := isClique_translate hX x
              have h0X0 : (0 : ZMod 546) ∈ X0 := mem_image.mpr ⟨x, hx, sub_self x⟩
              have hX0card : X0.card = X.card := card_translate X x
              rw [← hX0card, clique_deg_sum hX0 h0X0, sum_pair hfab, hcapEq]
              have hdegA : (X0.filter fun y => y ≠ 0 ∧ h (y - 0) = fa).card ≤ dA := by
                simp only [sub_zero]
                cases iA with
                | none =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hiA
                  have hcovA : checkCover (Fs[a]!) [] = true := by
                    simp [checkCover, List.isEmpty_iff.mp hiA.1, signed42, isNodup]
                  have h1 := (cover_nbr_card_le H hcovA hX0 (x := 0) (m := if (Fs[b]!).isEmpty then 2 else 3) (fun Y hY => by
                    have heq : ({fa, fb} : Finset (Fin 5)).erase fa = {fb} := by ext u; simp; grind
                    rw [heq] at hY; exact hB1 fb Y hY)).1
                  simp only [sub_zero, List.map_nil, List.toFinset_nil, inter_empty, card_empty, add_zero] at h1
                  omega
                | some k =>
                  cases hk : degSpecs[k]? with
                  | none => simp [hk] at hiA
                  | some sp =>
                    simp only [hk, Bool.and_eq_true, beq_iff_eq] at hiA
                    have hsp_ok : checkDegSpec sp = true :=
                      List.all_eq_true.mp cert_degSpecs sp (List.mem_of_getElem? hk)
                    have hFo : ∀ d ∈ sp.Fother, ∃ c : Fin 5, c ≠ fa ∧ c ≠ fb ∧ d ∈ Fs[c.val]! := by
                      intro d hd
                      have hss := hiA.1.2
                      simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hss
                      exact hFother_sub d (hss.1 d hd)
                    rw [← hiA.2]
                    exact B_degSpec H hfab hsp_ok hiA.1.1.1 hiA.1.1.2 hFo (hB1_3 fa) (hB1_3 fb) hX0 h0X0
              have hdegB : (X0.filter fun y => y ≠ 0 ∧ h (y - 0) = fb).card ≤ dB := by
                simp only [sub_zero]
                have hX0' : IsClique h {fb, fa} X0 := by
                  have : ({fb, fa} : Finset (Fin 5)) = {fa, fb} := pair_comm fb fa
                  rwa [this]
                cases iB with
                | none =>
                  simp only [Bool.and_eq_true, beq_iff_eq] at hiB
                  have hcovB : checkCover (Fs[b]!) [] = true := by
                    simp [checkCover, List.isEmpty_iff.mp hiB.1, signed42, isNodup]
                  have h1 := (cover_nbr_card_le H hcovB hX0' (x := 0) (m := if (Fs[a]!).isEmpty then 2 else 3) (fun Y hY => by
                    have heq : ({fb, fa} : Finset (Fin 5)).erase fb = {fa} := by ext u; simp; grind
                    rw [heq] at hY; exact hB1 fa Y hY)).1
                  simp only [sub_zero, List.map_nil, List.toFinset_nil, inter_empty, card_empty, add_zero] at h1
                  omega
                | some k =>
                  cases hk : degSpecs[k]? with
                  | none => simp [hk] at hiB
                  | some sp =>
                    simp only [hk, Bool.and_eq_true, beq_iff_eq] at hiB
                    have hsp_ok : checkDegSpec sp = true :=
                      List.all_eq_true.mp cert_degSpecs sp (List.mem_of_getElem? hk)
                    have hFo : ∀ d ∈ sp.Fother, ∃ c : Fin 5, c ≠ fb ∧ c ≠ fa ∧ d ∈ Fs[c.val]! := by
                      intro d hd
                      have hss := hiB.1.2
                      simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hss
                      obtain ⟨c, hca, hcb, hdc⟩ := hFother_sub d (hss.1 d hd)
                      exact ⟨c, hcb, hca, hdc⟩
                    rw [← hiB.2]
                    exact B_degSpec H hfab.symm hsp_ok hiB.1.1.1 hiB.1.1.2 hFo (hB1_3 fb) (hB1_3 fa) hX0' h0X0
              omega
          | conn cap ci sw =>
            simp only [pairCapOf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpm_ab ⊢
            obtain ⟨⟨⟨⟨hsa, hsb⟩, hso⟩, hrc⟩, hc6⟩ := hpm_ab
            have hbd_ok : checkConnBundle (connBundle ci) = true := cert_all_connBundles ci
            have hFo : ∀ d ∈ (connBundle ci).info.Fother, ∃ c : Fin 5, c ≠ fa ∧ c ≠ fb ∧ d ∈ Fs[c.val]! := by
              intro d hd
              simp only [sameSet, Bool.and_eq_true, List.all_eq_true, elem_true] at hso
              exact hFother_sub d (hso.1 d hd)
            rw [← hrc]
            cases sw
            · simp only [Bool.false_eq_true, ↓reduceIte] at hsa hsb
              exact connBundle_bound H hfab hbd_ok hsa hsb hFo (by omega)
                (fun Y hY => by simpa [List.isEmpty_iff] using hB1 fa Y hY)
                (fun Y hY => by simpa [List.isEmpty_iff] using hB1 fb Y hY) hX
            · simp only [↓reduceIte] at hsa hsb
              have hX' : IsClique h {fb, fa} X := by rwa [pair_comm]
              exact connBundle_bound H hfab.symm hbd_ok hsa hsb
                (fun d hd => by obtain ⟨c, hca, hcb, hdc⟩ := hFo d hd; exact ⟨c, hcb, hca, hdc⟩)
                (by omega)
                (fun Y hY => by simpa [List.isEmpty_iff] using hB1 fb Y hY)
                (fun Y hY => by simpa [List.isEmpty_iff] using hB1 fa Y hY) hX'
      | a :: b :: c :: rest =>
        -- 3 or 4 colours: cover recursion + optional subgroup-closure cut!
        have hstep := clique_cover_step_cut H hcov_i (A := maskFinset m)
          (Bsub := fun i => B[m - 2 ^ i.val]!)
          (fun i hi Y hY => by
            have hbit : (m / (2 ^ i.val)) % 2 = 1 := (mem_filter.mp hi).2
            have hle_pow : 2 ^ i.val ≤ m := by
              by_contra hlt; have : m / 2 ^ i.val = 0 := Nat.div_eq_of_lt (by omega); omega
            have hlt_m : m - 2 ^ i.val < m := by have : 0 < 2 ^ i.val := Nat.two_pow_pos _; omega
            have heq_erase : (maskFinset m).erase i = maskFinset (m - 2 ^ i.val) := by
              ext j
              simp only [mem_erase, maskFinset, mem_filter, mem_univ, true_and]
              exact (bit_sub_iff ⟨m, hm31⟩ i j hbit).symm
            rw [heq_erase] at hY
            exact ih (m - 2 ^ i.val) hlt_m (by omega) Y hY) hX
        -- Match sum over maskFinset m with list sum over bits!
        have hsum_eq : ∑ i ∈ maskFinset m, (B[m - 2 ^ i.val]! + (covs[i.val]!).length) =
            ((a :: b :: c :: rest).map fun i => (computePartBGo Fs covs pms m 0 #[])[m - 2 ^ i]! + (covs[i]!).length).sum := by
          have hfin : ∑ i ∈ maskFinset m, (B[m - 2 ^ i.val]! + (covs[i.val]!).length) =
              ∑ i : Fin 5, if ((m / (2 ^ i.val)) % 2 == 1) = true then
                ((computePartBGo Fs covs pms m 0 #[])[m - 2 ^ i.val]! + (covs[i.val]!).length) else 0 := by
            rw [← sum_filter]
            have hf_eq : ((univ : Finset (Fin 5)).filter fun i => ((m / 2 ^ i.val) % 2 == 1) = true) = maskFinset m := by
              ext i; simp [maskFinset]
            rw [hf_eq]
            apply sum_congr rfl
            intro i hi
            have hbit : (m / (2 ^ i.val)) % 2 = 1 := (mem_filter.mp hi).2
            have hle_pow : 2 ^ i.val ≤ m := by
              by_contra hlt; have : m / 2 ^ i.val = 0 := Nat.div_eq_of_lt (by omega); omega
            have hlt_m : m - 2 ^ i.val < m := by have : 0 < 2 ^ i.val := Nat.two_pow_pos _; omega
            rw [hprev_eq (m - 2 ^ i.val) hlt_m]
          rw [hfin, hbits_def, list_sum_filter_map, Fin.sum_univ_five]
          have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
          rw [hr5]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
          omega
        split_ifs with hcut
        · rw [← hsum_eq]
          apply hstep.2
          simp only [List.any_eq_true, decide_eq_true_eq] at hcut
          obtain ⟨i, hi, d, hdC, hord⟩ := hcut
          have hi5 : i < 5 := hbits_lt i hi
          exact ⟨⟨i, hi5⟩, (hbits_mem ⟨i, hi5⟩).mp hi, d, hdC, hsum_eq ▸ hord⟩
        · rw [← hsum_eq]; exact hstep.1
  -- Top-level sum of 5 colour classes + negation parity -> 545 ≤ maxNonZero < 545!
  let D (i : Fin 5) : Finset (ZMod 546) := (univ : Finset (ZMod 546)).filter fun y => y ≠ 0 ∧ h y = i
  have hUcl : IsClique h univ (univ : Finset (ZMod 546)) := fun _ _ _ _ _ => mem_univ _
  have hDi_le : ∀ i : Fin 5, (D i).card ≤ B[31 - 2 ^ i.val]! + (covs[i.val]!).length := by
    intro i
    have hmask : (univ : Finset (Fin 5)).erase i = maskFinset (31 - 2 ^ i.val) := by
      ext j
      simp only [mem_erase, mem_univ, and_true, maskFinset, mem_filter, true_and]
      fin_cases i <;> fin_cases j <;> decide
    have hlt31 : 31 - 2 ^ i.val < 31 := by fin_cases i <;> decide
    have hci := cover_nbr_card_le H (hcov_i i) hUcl (x := 0) (m := B[31 - 2 ^ i.val]!)
      (fun Y hY => hB_sound _ hlt31 Y (hmask ▸ hY))
    have hDeq : D i = (univ : Finset (ZMod 546)).filter fun y => y ≠ 0 ∧ h (y - 0) = i := by
      ext y; simp [D]
    rw [hDeq]; omega
  have hD_even : ∀ i : Fin 5, h 273 ≠ i → (D i).card % 2 = 0 := by
    intro i h273
    apply card_even_of_neg_inv (by simp [D]) (by simp [D, h273])
    intro x hx; have hx' := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _, neg_ne_zero.mpr hx'.2.1, ?_⟩
    rw [H.symm _ hx'.2.1]; exact hx'.2.2
  have hsum545 : ∑ i : Fin 5, (D i).card = 545 := by
    have hpart : ((univ : Finset (ZMod 546)).erase 0).card = ∑ i : Fin 5, (D i).card := by
      rw [← card_biUnion]
      · apply congrArg Finset.card; ext y; simp [D]
      · intro c1 _ c2 _ hne
        exact Finset.disjoint_left.mpr fun y h1 h2 =>
          hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    have hcard : ((univ : Finset (ZMod 546)).erase 0).card = 545 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    omega
  -- Compare ∑ (D i).card with maxNonZero < 545!
  have hpar : ∀ i : Fin 5, (D i).card ≤ 2 * ((B[31 - 2 ^ i.val]! + (covs[i.val]!).length) / 2) +
      (if h 273 = i ∧ (B[31 - 2 ^ i.val]! + (covs[i.val]!).length) % 2 = 1 then 1 else 0) := by
    intro i
    have hle := hDi_le i
    by_cases h2 : h 273 = i
    · split_ifs with hc <;> omega
    · have hev := hD_even i h2
      split_ifs with hc
      · exact (h2 hc.1).elim
      · omega
  have hsum_le : ∑ i : Fin 5, (D i).card ≤
      (∑ i : Fin 5, 2 * ((B[31 - 2 ^ i.val]! + (covs[i.val]!).length) / 2)) +
      (if ((List.range 5).any fun i => (B[31 - 2 ^ i]! + (covs[i]!).length) % 2 == 1) then 1 else 0) := by
    have h1 := sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ => hpar i)
    rw [sum_add_distrib] at h1
    have h2 : ∑ i : Fin 5, (if h 273 = i ∧ (B[31 - 2 ^ i.val]! + (covs[i.val]!).length) % 2 = 1 then 1 else 0) ≤
        if ((List.range 5).any fun i => (B[31 - 2 ^ i]! + (covs[i]!).length) % 2 == 1) then 1 else 0 := by
      have hterm : ∑ i : Fin 5, (if h 273 = i ∧ (B[31 - 2 ^ i.val]! + (covs[i.val]!).length) % 2 = 1 then 1 else 0) =
          if (B[31 - 2 ^ (h 273).val]! + (covs[(h 273).val]!).length) % 2 = 1 then 1 else 0 := by
        rw [Finset.sum_eq_single (h 273)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h'; exact (h' (mem_univ _)).elim
      rw [hterm]
      split_ifs with hodd hany
      · exact le_refl 1
      · exfalso
        simp only [List.any_eq_true, beq_iff_eq] at hany
        exact hany ⟨(h 273).val, List.mem_range.mpr (h 273).isLt, hodd⟩
      · omega
      · exact le_refl 0
    omega
  have hsum_list : ∑ i : Fin 5, 2 * ((B[31 - 2 ^ i.val]! + (covs[i.val]!).length) / 2) =
      ((List.range 5).map fun i => 2 * ((B[31 - 2 ^ i]! + (covs[i]!).length) / 2)).sum := by
    have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
    rw [Fin.sum_univ_five, hr5]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]
    omega
  rw [hsum545, hsum_list] at hsum_le
  simp only [decide_eq_true_eq] at hmaxLt
  dsimp only [B] at hsum_le
  omega

/-! ## Section 3: 17 Support-Orientation Cases & `partB` Canonicalization -/

/-! ### Section 3.1: Finite Pre-Checks on `cases17`, `canon10`, `canon10_42`, `canonComps`, `canonParts` -/

private theorem cases17_meta_ok :
    cases17.all (fun sp =>
      decide (1 ≤ sp.e1 ∧ sp.e1 ≤ 272 ∧ 1 ≤ sp.e2 ∧ sp.e2 ≤ 272 ∧
        1 ≤ sp.e3 ∧ sp.e3 ≤ 272 ∧ sp.e1 ≠ 182 ∧ sp.e2 ≠ 182 ∧ sp.e3 ≠ 182) &&
      sp.pot.all (fun (a, b, c) =>
        decide (1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 273 ∧ (a + b = c ∨ a + b + c = 546))) &&
      sp.surv.all (fun (_, cidIdx, u, uInv) =>
        decide (cidIdx < 10 ∧ u < 546 ∧ uInv < 546))) = true := by
  decide +kernel

private theorem canon10_meta_ok :
    canon10.length == 10 &&
    canon10_42.length == 10 &&
    canonComps.length == 10 &&
    canonParts.length == 10 &&
    canon10_42.all (fun q42 =>
      q42.all fun (a, b, c) =>
        decide (1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 21 ∧ (a + b = c ∨ a + b + c = 42))) &&
    canonComps.all (fun comps =>
      decide (2 ≤ comps.length ∧ comps.length ≤ 4) &&
      comps.all fun comp => !(comp.isEmpty) && comp.all fun x => decide (1 ≤ x ∧ x ≤ 21)) &&
    canonParts.all (fun cparts =>
      cparts.all fun (_, pidx) => decide (pidx < 34)) := by
  decide +kernel

private theorem canon_asgn_mem_2 :
    ((List.range 5).all fun a0 => (List.range 5).all fun a1 =>
      if a0 == 0 && a1 ≤ 1 then (genCanonAsgns 2).elem [a0, a1] else true) = true := by
  decide +kernel

private theorem canon_asgn_mem_3 :
    ((List.range 5).all fun a0 => (List.range 5).all fun a1 => (List.range 5).all fun a2 =>
      if a0 == 0 && a1 ≤ 1 && a2 ≤ max a0 a1 + 1 then (genCanonAsgns 3).elem [a0, a1, a2] else true) = true := by
  decide +kernel

private theorem canon_asgn_mem_4 :
    ((List.range 5).all fun a0 => (List.range 5).all fun a1 =>
     (List.range 5).all fun a2 => (List.range 5).all fun a3 =>
      if a0 == 0 && a1 ≤ 1 && a2 ≤ max a0 a1 + 1 && a3 ≤ max (max a0 a1) a2 + 1 then
        (genCanonAsgns 4).elem [a0, a1, a2, a3]
      else true) = true := by
  decide +kernel

private theorem dedup_mem_iff {l : List Nat} {x : Nat} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split_ifs with h
    · rw [elem_true] at h
      simp only [List.mem_cons, ih]
      exact ⟨Or.inr, fun h' => h'.elim (fun e => by rw [← e] at h; exact ih.mp h) id⟩
    · simp only [List.mem_cons, ih]

private theorem idxOfTri_some_iff {t : Nat × Nat × Nat} :
    ∀ (l : List (Nat × Nat × Nat)) (i : Nat),
      idxOfTri t l = some i → i < l.length ∧ l[i]? = some t := by
  intro l
  induction l with
  | nil => intro i h; simp [idxOfTri] at h
  | cons x xs ih =>
    intro i h
    simp only [idxOfTri] at h
    split_ifs at h with hxt
    · simp only [beq_iff_eq] at hxt
      simp only [Option.some.injEq] at h
      subst i; subst hxt
      exact ⟨Nat.zero_lt_succ _, rfl⟩
    · cases h' : idxOfTri t xs with
      | none => simp [h'] at h
      | some j =>
        simp only [h', Option.map_some, Option.some.injEq] at h
        subst i
        have ⟨hj1, hj2⟩ := ih j h'
        exact ⟨Nat.succ_lt_succ hj1, hj2⟩

private theorem idxOfTri_exists_of_mem {t : Nat × Nat × Nat} :
    ∀ {l : List (Nat × Nat × Nat)}, t ∈ l → ∃ i, idxOfTri t l = some i := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    simp only [idxOfTri]
    by_cases hxt : (x == t) = true
    · exact ⟨0, by simp [hxt]⟩
    · have hxt' : x ≠ t := fun e => hxt (beq_iff_eq.mpr e)
      have hxs : t ∈ xs := by
        simp only [List.mem_cons] at h
        exact h.elim (fun e => (hxt' e.symm).elim) id
      obtain ⟨j, hj⟩ := ih hxs
      have hxtf : (x == t) = false := Bool.eq_false_iff.mpr hxt
      exact ⟨j + 1, by simp [hxtf, hj]⟩

/-! ### Section 3.2: `rep546`, `sort3`, `normTri546`, `scaleTri546`, and Bitmask Helpers -/

private theorem rep546_eq_rep {m : Nat} (hm : m < 546) : rep546 m = MixedPairCore.rep 546 m := by
  unfold rep546 MixedPairCore.rep
  dsimp only
  rw [Nat.mod_eq_of_lt hm]
  split_ifs <;> omega

private theorem rep546_mod (x : Nat) : rep546 (x % 546) = rep546 x := by
  unfold rep546; simp

private theorem rep546_le (x : Nat) : rep546 x ≤ 273 := by
  unfold rep546; dsimp only; have := Nat.mod_lt x (by decide : 0 < 546); split_ifs <;> omega

private theorem rep546_pos {x : Nat} (h : 0 < x % 546) : 1 ≤ rep546 x := by
  unfold rep546; dsimp only; have := Nat.mod_lt x (by decide : 0 < 546); split_ifs <;> omega

private theorem rep546_of_le {x : Nat} (hx : x ≤ 273) : rep546 x = x := by
  unfold rep546; dsimp only; rw [Nat.mod_eq_of_lt (by omega : x < 546)]; simp [hx]

private theorem rep546_neg (x : ZMod 546) : rep546 (-x).val = rep546 x.val := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hlt := x.val_lt
    have hv0 : 0 < x.val := by
      by_contra h0; apply hx; apply ZMod.val_injective; rw [ZMod.val_zero]; omega
    have hnv : (-x).val = 546 - x.val := by rw [ZMod.neg_val]; simp [hx]
    rw [hnv]
    unfold rep546; dsimp only
    rw [Nat.mod_eq_of_lt (by omega : 546 - x.val < 546), Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega

private theorem zmod_eq_or_neg_rep546 (x : ZMod 546) :
    x = (rep546 x.val : ZMod 546) ∨ x = -(rep546 x.val : ZMod 546) := by
  have hlt := x.val_lt
  unfold rep546; dsimp only
  rw [Nat.mod_eq_of_lt hlt]
  split_ifs with hle
  · left; exact (ZMod.natCast_zmod_val x).symm
  · right
    have h1 : ((546 - x.val : Nat) : ZMod 546) = -(x.val : ZMod 546) := by
      have : ((546 - x.val : Nat) : ZMod 546) + (x.val : ZMod 546) = 0 := by
        rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : x.val ≤ 546)]
        decide
      exact eq_neg_of_add_eq_zero_left this
    rw [h1, neg_neg, ZMod.natCast_zmod_val]

private theorem sort3_perm (a b c : Nat) :
    (let (x, y, z) := sort3 a b c
     x ≤ y ∧ y ≤ z ∧
     (∀ w, (w = x ∨ w = y ∨ w = z) ↔ (w = a ∨ w = b ∨ w = c)) ∧
     x + y + z = a + b + c) := by
  unfold sort3; dsimp only
  split_ifs <;> refine ⟨by omega, by omega, fun w => by omega, by omega⟩

private theorem sort3_eq_of_le {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) :
    sort3 a b c = (a, b, c) := by
  unfold sort3; simp [h1, h2]

private theorem sort3_symm_12 (a b c : Nat) : sort3 a b c = sort3 b a c := by
  unfold sort3
  by_cases h1 : a ≤ b <;> by_cases h2 : b ≤ c <;> by_cases h3 : a ≤ c <;> by_cases h4 : b ≤ a <;>
    simp [h1, h2, h3, h4] <;> omega

private theorem sort3_symm_23 (a b c : Nat) : sort3 a b c = sort3 a c b := by
  have h := sort3_perm a b c
  have h' := sort3_perm a c b
  rcases h1 : sort3 a b c with ⟨x1, y1, z1⟩
  rcases h2 : sort3 a c b with ⟨x2, y2, z2⟩
  rw [h1] at h; rw [h2] at h'; dsimp only at h h'
  obtain ⟨hx1, hy1, hm1, hs1⟩ := h
  obtain ⟨hx2, hy2, hm2, hs2⟩ := h'
  have hmem : ∀ w, (w = x1 ∨ w = y1 ∨ w = z1) ↔ (w = x2 ∨ w = y2 ∨ w = z2) := fun w =>
    ((hm1 w).trans ⟨fun p => by rcases p with p | p | p; exact Or.inl p; exact Or.inr (Or.inr p); exact Or.inr (Or.inl p),
      fun p => by rcases p with p | p | p; exact Or.inl p; exact Or.inr (Or.inr p); exact Or.inr (Or.inl p)⟩).trans (hm2 w).symm
  have hx : x1 = x2 := by
    have p1 := (hmem x1).mp (Or.inl rfl)
    have p2 := (hmem x2).mpr (Or.inl rfl)
    omega
  have hz : z1 = z2 := by
    have p1 := (hmem z1).mp (Or.inr (Or.inr rfl))
    have p2 := (hmem z2).mpr (Or.inr (Or.inr rfl))
    omega
  simp only [Prod.mk.injEq]
  exact ⟨hx, by omega, hz⟩

private theorem sort3_symm_13 (a b c : Nat) : sort3 a b c = sort3 c b a := by
  rw [sort3_symm_12, sort3_symm_23, sort3_symm_12]

private theorem sort3_perm_eq (f : Nat → Nat) (a b c : Nat) :
    (let (x, y, z) := sort3 a b c; sort3 (f x) (f y) (f z)) = sort3 (f a) (f b) (f c) := by
  rcases Nat.le_total a b with hab | hba
  · rcases Nat.le_total b c with hbc | hcb
    · rw [sort3_eq_of_le hab hbc]
    · rcases Nat.le_total a c with hac | hca
      · rw [sort3_symm_23 a b c, sort3_eq_of_le hac hcb]; exact sort3_symm_23 (f a) (f c) (f b)
      · rw [sort3_symm_23 a b c, sort3_symm_12 a c b, sort3_eq_of_le hca hab]
        dsimp only; rw [sort3_symm_12 (f c) (f a) (f b), sort3_symm_23 (f a) (f c) (f b)]
  · rcases Nat.le_total a c with hac | hca
    · rw [sort3_symm_12 a b c, sort3_eq_of_le hba hac]; exact sort3_symm_12 (f b) (f a) (f c)
    · rcases Nat.le_total b c with hbc | hcb
      · rw [sort3_symm_12 a b c, sort3_symm_23 b a c, sort3_eq_of_le hbc hca]
        dsimp only; rw [sort3_symm_23 (f b) (f c) (f a), sort3_symm_12 (f b) (f a) (f c)]
      · rw [sort3_symm_13 a b c, sort3_eq_of_le hcb hba]; exact sort3_symm_13 (f c) (f b) (f a)

private theorem sort3_mul13 (u1 u2 u3 : Nat) :
    sort3 (13 * u1) (13 * u2) (13 * u3) =
      (let (p1, p2, p3) := sort3 u1 u2 u3; (13 * p1, 13 * p2, 13 * p3)) := by
  have h13 : ∀ m n : Nat, 13 * m ≤ 13 * n ↔ m ≤ n := fun _ _ => by omega
  unfold sort3
  by_cases c1 : u1 ≤ u2 <;> by_cases c2 : u2 ≤ u3 <;> by_cases c3 : u1 ≤ u3 <;> by_cases c4 : u2 ≤ u1 <;>
    simp only [h13, c1, c2, c3, c4, ↓reduceIte]

private theorem rep546_mul_zmod (u : Nat) (x : ZMod 546) :
    rep546 (((u : ZMod 546) * x).val) = rep546 (u * rep546 x.val) := by
  have hmul_val : ((u : ZMod 546) * x).val = (u * x.val) % 546 := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rw [hmul_val, rep546_mod]
  rcases zmod_eq_or_neg_rep546 x with hx | hx
  · have hv : x.val = rep546 x.val := by
      have := congrArg ZMod.val hx
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := rep546_le x.val; omega)] at this
      exact this
    conv_lhs => rw [hv]
  · have h1 : rep546 ((u * (rep546 x.val)) % 546) = rep546 (((u : ZMod 546) * (rep546 x.val : ZMod 546)).val) := by
      rw [ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod]
    have heq : -((u : ZMod 546) * (rep546 x.val : ZMod 546)) = (u : ZMod 546) * x := by
      conv_rhs => rw [hx]
      ring
    rw [← rep546_mod (u * rep546 x.val), h1, ← rep546_neg, heq, hmul_val, rep546_mod]

private theorem scaleTri546_zmod (u : Nat) (x y z : ZMod 546) :
    scaleTri546 u (normTri546 x.val y.val z.val) =
      normTri546 (((u : ZMod 546) * x).val) (((u : ZMod 546) * y).val) (((u : ZMod 546) * z).val) := by
  unfold scaleTri546 normTri546
  rw [rep546_mul_zmod u x, rep546_mul_zmod u y, rep546_mul_zmod u z]
  exact sort3_perm_eq (fun r => rep546 (u * r)) (rep546 x.val) (rep546 y.val) (rep546 z.val)

private theorem bitmask_foldl_spec (P : Nat → Bool) :
    ∀ n : Nat,
      let m := (List.range n).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0
      m < 2 ^ n ∧ ∀ i < n, (m / 2 ^ i) % 2 = if P i then 1 else 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only at ih ⊢
    obtain ⟨hm_lt, hm_bit⟩ := ih
    set m := (List.range n).foldl (fun acc i => if P i then acc + 2 ^ i else acc) 0
    have h2n : 0 < 2 ^ n := Nat.two_pow_pos n
    by_cases hP : P n = true
    · simp only [hP, ↓reduceIte]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      by_cases hin : i = n
      · subst hin
        have hd : (m + 2 ^ i) / 2 ^ i = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hm_lt]
        simp [hd, hP]
      · have hilt : i < n := by omega
        have hdvd : 2 ^ (i + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨k, hk⟩ := hdvd
        have hdiv : (m + 2 ^ n) / 2 ^ i = m / 2 ^ i + 2 * k := by
          have h2 : 2 ^ n = (2 * k) * 2 ^ i := by rw [hk, Nat.pow_succ]; ring
          rw [h2, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
        rw [hdiv, Nat.add_mul_mod_self_left]
        exact hm_bit i hilt
    · have hPf : P n = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [Nat.pow_succ]; omega, ?_⟩
      intro i hi
      by_cases hin : i = n
      · subst hin
        rw [Nat.div_eq_of_lt hm_lt]; simp [hPf]
      · exact hm_bit i (by omega)

/-! ### Section 3.3: `buildPerm` & `canon10_excluded` (`Part B` -> `cyclicSpec_contradiction`) -/

private def buildPerm : List (Fin 5) → Nat → Equiv.Perm (Fin 5) → Equiv.Perm (Fin 5)
  | [], _, π => π
  | c :: cs, next, π =>
    let v := π c
    if v.val < next then buildPerm cs next π
    else if h5 : next < 5 then
      buildPerm cs (next + 1) (π.trans (Equiv.swap v ⟨next, h5⟩))
    else π

private theorem buildPerm_preserves (cs : List (Fin 5)) :
    ∀ next π (x : Fin 5), (π x).val < next → (buildPerm cs next π x).val = (π x).val := by
  induction cs with
  | nil => intro _ _ _ _; rfl
  | cons c cs ih =>
    intro next π x hx
    unfold buildPerm; dsimp only
    split_ifs with h1 h5
    · exact ih next π x hx
    · have hne1 : π x ≠ π c := fun e => by omega
      have hne2 : π x ≠ ⟨next, h5⟩ := fun e => by have := congrArg Fin.val e; dsimp at this; omega
      have hsw : (π.trans (Equiv.swap (π c) ⟨next, h5⟩)) x = π x := by
        simp [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have hx' : ((π.trans (Equiv.swap (π c) ⟨next, h5⟩)) x).val < next + 1 := by rw [hsw]; omega
      rw [ih (next + 1) _ x hx', hsw]
    · rfl

private theorem buildPerm_cons (c : Fin 5) (cs : List (Fin 5)) (next : Nat) (π : Equiv.Perm (Fin 5)) :
    buildPerm (c :: cs) next π =
      if (π c).val < next then buildPerm cs next π
      else if h5 : next < 5 then buildPerm cs (next + 1) (π.trans (Equiv.swap (π c) ⟨next, h5⟩))
      else π := rfl

private theorem buildPerm_canon (l : List (Fin 5)) (hlo : 2 ≤ l.length) (hhi : l.length ≤ 4) :
    let π := buildPerm l 0 (Equiv.refl (Fin 5))
    l.map (fun c => (π c).val) ∈ genCanonAsgns l.length := by
  have hhead : ∀ (c : Fin 5) (cs : List (Fin 5)) (next : Nat) (h5 : next < 5) (π : Equiv.Perm (Fin 5)),
      (buildPerm (c :: cs) next π c).val = if (π c).val < next then (π c).val else next := by
    intro c cs next h5 π
    rw [buildPerm_cons]
    split_ifs with h1
    · exact buildPerm_preserves cs next π c h1
    · have hsw : (π.trans (Equiv.swap (π c) ⟨next, h5⟩)) c = ⟨next, h5⟩ := by
        simp [Equiv.trans_apply]
      have hlt : ((π.trans (Equiv.swap (π c) ⟨next, h5⟩)) c).val < next + 1 := by rw [hsw]; simp
      rw [buildPerm_preserves cs (next + 1) _ c hlt, hsw]
  have step_next : ∀ (c : Fin 5) (cs : List (Fin 5)) (next : Nat) (h5 : next < 5) (π : Equiv.Perm (Fin 5)),
      ∃ (next' : Nat) (π' : Equiv.Perm (Fin 5)),
        buildPerm (c :: cs) next π = buildPerm cs next' π' ∧
        (buildPerm (c :: cs) next π c).val = (if (π c).val < next then (π c).val else next) ∧
        next' = (if (π c).val < next then next else next + 1) := by
    intro c cs next h5 π
    by_cases h1 : (π c).val < next
    · refine ⟨next, π, by rw [buildPerm_cons]; simp [h1], hhead c cs next h5 π, by simp [h1]⟩
    · refine ⟨next + 1, π.trans (Equiv.swap (π c) ⟨next, h5⟩),
        by rw [buildPerm_cons]; simp [h1, h5], hhead c cs next h5 π, by simp [h1]⟩
  match l with
  | [c0, c1] =>
    dsimp only [List.map, List.length]
    obtain ⟨n1, π1, e1, v0, hn1⟩ := step_next c0 [c1] 0 (by decide) (Equiv.refl _)
    have hv0 : (buildPerm [c0, c1] 0 (Equiv.refl _) c0).val = 0 := by simpa using v0
    have hn1' : n1 = 1 := by simpa using hn1
    have hv1 : (buildPerm [c0, c1] 0 (Equiv.refl _) c1).val ≤ 1 := by
      rw [e1, hn1', hhead c1 [] 1 (by decide) π1]; split_ifs <;> omega
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp canon_asgn_mem_2
      _ (List.mem_range.mpr (buildPerm [c0, c1] 0 (Equiv.refl _) c0).isLt))
      _ (List.mem_range.mpr (buildPerm [c0, c1] 0 (Equiv.refl _) c1).isLt)
    have hc : ((buildPerm [c0, c1] 0 (Equiv.refl _) c0).val == 0 &&
        decide ((buildPerm [c0, c1] 0 (Equiv.refl _) c1).val ≤ 1)) = true := by
      simp only [hv0, hv1, beq_self_eq_true, decide_true, Bool.and_self]
    simp only [hc, ↓reduceIte, elem_true] at hchk; exact hchk
  | [c0, c1, c2] =>
    dsimp only [List.map, List.length]
    obtain ⟨n1, π1, e1, v0, hn1⟩ := step_next c0 [c1, c2] 0 (by decide) (Equiv.refl _)
    have hv0 : (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c0).val = 0 := by simpa using v0
    have hn1' : n1 = 1 := by simpa using hn1
    subst hn1'
    obtain ⟨n2, π2, e2, v1, hn2⟩ := step_next c1 [c2] 1 (by decide) π1
    have hv1_eq : (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).val = if (π1 c1).val < 1 then (π1 c1).val else 1 := by
      rw [e1]; exact v1
    have hv1 : (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).val ≤ 1 := by rw [hv1_eq]; split_ifs <;> omega
    have hn2_eq : n2 = max (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c0).val
        (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).val + 1 := by
      rw [hv0, hv1_eq, hn2]; split_ifs <;> omega
    have hn2_lt : n2 < 5 := by omega
    have hv2_le_n2 : (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c2).val ≤ n2 := by
      rw [e1, e2, hhead c2 [] n2 hn2_lt π2]; split_ifs <;> omega
    have hv2 : (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c2).val ≤
        max (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c0).val
            (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).val + 1 := hn2_eq ▸ hv2_le_n2
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp canon_asgn_mem_3
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c0).isLt))
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).isLt))
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c2).isLt)
    have hc : ((buildPerm [c0, c1, c2] 0 (Equiv.refl _) c0).val == 0 &&
        decide ((buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).val ≤ 1) &&
        decide ((buildPerm [c0, c1, c2] 0 (Equiv.refl _) c2).val ≤
          max (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c0).val
              (buildPerm [c0, c1, c2] 0 (Equiv.refl _) c1).val + 1)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨hv0, hv1⟩, hv2⟩
    simp only [hc, ↓reduceIte, elem_true] at hchk; exact hchk
  | [c0, c1, c2, c3] =>
    dsimp only [List.map, List.length]
    obtain ⟨n1, π1, e1, v0, hn1⟩ := step_next c0 [c1, c2, c3] 0 (by decide) (Equiv.refl _)
    have hv0 : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val = 0 := by simpa using v0
    have hn1' : n1 = 1 := by simpa using hn1
    subst hn1'
    obtain ⟨n2, π2, e2, v1, hn2⟩ := step_next c1 [c2, c3] 1 (by decide) π1
    have hv1_eq : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val = if (π1 c1).val < 1 then (π1 c1).val else 1 := by
      rw [e1]; exact v1
    have hv1 : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val ≤ 1 := by rw [hv1_eq]; split_ifs <;> omega
    have hn2_eq : n2 = max (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val
        (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val + 1 := by
      rw [hv0, hv1_eq, hn2]; split_ifs <;> omega
    have hn2_lt : n2 < 5 := by omega
    obtain ⟨n3, π3, e3, v2, hn3⟩ := step_next c2 [c3] n2 hn2_lt π2
    have hv2_eq : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val = if (π2 c2).val < n2 then (π2 c2).val else n2 := by
      rw [e1, e2]; exact v2
    have hv2_le_n2 : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val ≤ n2 := by rw [hv2_eq]; split_ifs <;> omega
    have hv2 : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val ≤
        max (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val
            (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val + 1 := hn2_eq ▸ hv2_le_n2
    have hn3_eq : n3 = max (max (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val
        (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val)
        (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val + 1 := by
      rw [hv2_eq, hn3]; split_ifs <;> omega
    have hn3_lt : n3 < 5 := by omega
    have hv3_le_n3 : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c3).val ≤ n3 := by
      rw [e1, e2, e3, hhead c3 [] n3 hn3_lt π3]; split_ifs <;> omega
    have hv3 : (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c3).val ≤
        max (max (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val
            (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val)
            (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val + 1 := hn3_eq ▸ hv3_le_n3
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp canon_asgn_mem_4
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).isLt))
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).isLt))
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).isLt))
      _ (List.mem_range.mpr (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c3).isLt)
    have hc : ((buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val == 0 &&
        decide ((buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val ≤ 1) &&
        decide ((buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val ≤
          max (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val
              (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val + 1) &&
        decide ((buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c3).val ≤
          max (max (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c0).val
              (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c1).val)
              (buildPerm [c0, c1, c2, c3] 0 (Equiv.refl _) c2).val + 1)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨⟨hv0, hv1⟩, hv2⟩, hv3⟩
    simp only [hc, ↓reduceIte, elem_true] at hchk; exact hchk
  | [] | [_] => simp at hlo
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hhi; omega

/-- Any symmetric 5-colouring `g : ZMod 546 → Fin 5` whose exact monochromatic triangle-type set
is `canon10[cid]` yields `False` via `cert_partB` and `cyclicSpec_contradiction`. -/
private theorem canon10_excluded (cid : Fin 10) {g : ZMod 546 → Fin 5}
    (hsymm : ∀ x : ZMod 546, x ≠ 0 → g (-x) = g x)
    (hmono_iff : ∀ x y : ZMod 546, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      ((g x = g y ∧ g y = g (x + y)) ↔ normTri546 x.val y.val (x + y).val ∈ canon10[cid.val]!)) :
    False := by
  classical
  have hB := List.all_eq_true.mp cert_partB cid.val (List.mem_range.mpr cid.isLt)
  have hmeta := canon10_meta_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨hL1, hL2⟩, hL3⟩, hL4⟩, hq42_all⟩, hcomps_all⟩, hparts_all⟩ := hmeta
  have hq_some : canon10[cid.val]? = some canon10[cid.val]! := list_getElem?_eq_some_getElem! (by omega)
  have hq42_some : canon10_42[cid.val]? = some canon10_42[cid.val]! := list_getElem?_eq_some_getElem! (by omega)
  have hcomps_some : canonComps[cid.val]? = some canonComps[cid.val]! := list_getElem?_eq_some_getElem! (by omega)
  have hcparts_some : canonParts[cid.val]? = some canonParts[cid.val]! := list_getElem?_eq_some_getElem! (by omega)
  set q := canon10[cid.val]!
  set q42 := canon10_42[cid.val]!
  set comps := canonComps[cid.val]!
  set cparts := canonParts[cid.val]!
  simp only [hq_some, hq42_some, hcomps_some, hcparts_some, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨hq_eq, hcomps_le4⟩, hcomps_conn⟩, hq42_cov⟩, hasgn_all⟩ := hB
  have hq42_meta := List.all_eq_true.mp hq42_all q42 (List.mem_of_getElem? hq42_some)
  have hcomps_meta := List.all_eq_true.mp hcomps_all comps (List.mem_of_getElem? hcomps_some)
  have hcparts_meta := List.all_eq_true.mp hparts_all cparts (List.mem_of_getElem? hcparts_some)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomps_meta
  have hcomps_rng : 2 ≤ comps.length ∧ comps.length ≤ 4 := hcomps_meta.1
  -- Every triangle (a, b, c) ∈ q42 has g (z42 a) = g (z42 b) = g (z42 c)!
  have hq42_mono : ∀ a b c, (a, b, c) ∈ q42 → g (z42 a) = g (z42 b) ∧ g (z42 b) = g (z42 c) := by
    intro a b c hmem
    have htri_ok := List.all_eq_true.mp hq42_meta (a, b, c) hmem
    simp only [decide_eq_true_eq] at htri_ok
    obtain ⟨ha1, hab, hbc, hc21, hsum⟩ := htri_ok
    have h13 : (13 * a, 13 * b, 13 * c) ∈ q := by
      rw [hq_eq]; exact List.mem_map.mpr ⟨(a, b, c), hmem, rfl⟩
    have ha0 : z42 a ≠ 0 := fun e => by have := (z42_eq_zero_iff (by omega)).mp e; omega
    have hb0 : z42 b ≠ 0 := fun e => by have := (z42_eq_zero_iff (by omega)).mp e; omega
    have hc0 : z42 c ≠ 0 := fun e => by have := (z42_eq_zero_iff (by omega)).mp e; omega
    have hsum_z : z42 a + z42 b = z42 c ∨ z42 a + z42 b = -z42 c := by
      rw [← z42_add_nat]
      rcases hsum with h | h
      · left; rw [h]
      · right; rw [z42_neg (by omega) (by omega), show a + b = 42 - c by omega]
    have hab0 : z42 a + z42 b ≠ 0 := by
      rcases hsum_z with h | h
      · rwa [h]
      · rw [h]; exact neg_ne_zero.mpr hc0
    have hnorm : normTri546 (z42 a).val (z42 b).val (z42 a + z42 b).val = (13 * a, 13 * b, 13 * c) := by
      unfold normTri546
      have hva : rep546 (z42 a).val = 13 * a := by rw [z42_val (by omega), rep546_of_le (by omega)]
      have hvb : rep546 (z42 b).val = 13 * b := by rw [z42_val (by omega), rep546_of_le (by omega)]
      have hvc : rep546 (z42 a + z42 b).val = 13 * c := by
        rcases hsum_z with h | h
        · rw [h, z42_val (by omega), rep546_of_le (by omega)]
        · rw [h, rep546_neg, z42_val (by omega), rep546_of_le (by omega)]
      rw [hva, hvb, hvc, sort3_eq_of_le (by omega) (by omega)]
    have ⟨e1, e2⟩ := (hmono_iff (z42 a) (z42 b) ha0 hb0 hab0).mpr (hnorm ▸ h13)
    rcases hsum_z with h | h
    · exact ⟨e1, h ▸ e2⟩
    · rw [h, hsymm _ hc0] at e2; exact ⟨e1, e2⟩
  -- Every component in comps is monochromatic under g ∘ z42!
  have hcomp_const : ∀ comp ∈ comps, ∃ r, comp.head? = some r ∧ ∀ x ∈ comp, g (z42 x) = g (z42 r) := by
    intro comp hcomp
    have hc_ok := List.all_eq_true.mp hcomps_conn comp hcomp
    have hstep_pres : ∀ (r : Nat) (S : List Nat), (∀ x ∈ S, g (z42 x) = g (z42 r)) →
        ∀ x ∈ dedup (q42.foldl (fun acc (a, b, c) =>
          if acc.elem a || acc.elem b || acc.elem c then a :: b :: c :: acc else acc) S),
        g (z42 x) = g (z42 r) := by
      intro r S hS x hx
      rw [dedup_mem_iff] at hx
      suffices ∀ (L : List (Nat × Nat × Nat)) (acc : List Nat),
          (∀ t ∈ L, t ∈ q42) → (∀ y ∈ acc, g (z42 y) = g (z42 r)) →
          ∀ y ∈ L.foldl (fun acc (a, b, c) =>
            if acc.elem a || acc.elem b || acc.elem c then a :: b :: c :: acc else acc) acc,
          g (z42 y) = g (z42 r) from this q42 S (fun _ h => h) hS x hx
      intro L
      induction L with
      | nil => intro acc _ hacc y hy; exact hacc y hy
      | cons t ts ih =>
        intro acc hL hacc y hy
        rcases t with ⟨a, b, c⟩
        simp only [List.foldl_cons] at hy
        apply ih _ (fun u hu => hL u (by simp [hu])) _ y hy
        intro z hz
        split_ifs at hz with hcond
        · simp only [Bool.or_eq_true, elem_true] at hcond
          have ⟨hab, hbc⟩ := hq42_mono a b c (hL (a, b, c) (by simp))
          have hcol_a : g (z42 a) = g (z42 r) := by
            rcases hcond with (ha | hb) | hc
            · exact hacc a ha
            · exact hab.trans (hacc b hb)
            · exact (hab.trans hbc).trans (hacc c hc)
          simp only [List.mem_cons] at hz
          rcases hz with rfl | rfl | rfl | hz
          · exact hcol_a
          · exact hab.symm.trans hcol_a
          · exact (hab.trans hbc).symm.trans hcol_a
          · exact hacc z hz
        · exact hacc z hz
    cases hce : comp with
    | nil => simp [hce] at hc_ok
    | cons r rs =>
      refine ⟨r, rfl, ?_⟩
      simp only [hce] at hc_ok
      intro x hx
      let step (S : List Nat) : List Nat :=
        dedup (q42.foldl (fun acc (a, b, c) =>
          if acc.elem a || acc.elem b || acc.elem c then a :: b :: c :: acc else acc) S)
      have hreach : x ∈ step (step (step (step [r]))) :=
        elem_true.mp (List.all_eq_true.mp hc_ok x hx)
      have h0 : ∀ y ∈ [r], g (z42 y) = g (z42 r) := by intro y hy; simp at hy; subst hy; rfl
      have h1 := hstep_pres r _ h0
      have h2 := hstep_pres r _ h1
      have h3 := hstep_pres r _ h2
      have h4 := hstep_pres r _ h3
      exact h4 x hreach
  -- Extract representative colour of each component and canonicalize via buildPerm!
  let repCols : List (Fin 5) := comps.map fun comp => g (z42 comp.head!)
  have hrep_len : repCols.length = comps.length := List.length_map _
  let π : Equiv.Perm (Fin 5) := buildPerm repCols 0 (Equiv.refl (Fin 5))
  let asgn : List Nat := repCols.map fun c => (π c).val
  have hasgn_mem : asgn ∈ genCanonAsgns comps.length := by
    rw [← hrep_len]; exact buildPerm_canon repCols (by omega) (by omega)
  let h : ZMod 546 → Fin 5 := fun x => π (g x)
  have h_symm : ∀ x : ZMod 546, x ≠ 0 → h (-x) = h x := fun x hx => congrArg π (hsymm x hx)
  have h_mono_iff : ∀ x y : ZMod 546, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      ((h x = h y ∧ h y = h (x + y)) ↔ normTri546 x.val y.val (x + y).val ∈ q) := by
    intro x y hx hy hxy
    simp only [h, π.injective.eq_iff]
    exact hmono_iff x y hx hy hxy
  -- Show every comp has h (z42 x) = π (g (z42 comp.head!))!
  have hcomp_col : ∀ (idx : Nat) (hidx : idx < comps.length) (x : Nat),
      x ∈ comps[idx]! → (h (z42 x)).val = asgn[idx]! := by
    intro idx hidx x hx
    have hcm : comps[idx]! ∈ comps := List.mem_of_getElem? (list_getElem?_eq_some_getElem! hidx)
    obtain ⟨r, hr_head, hr_all⟩ := hcomp_const comps[idx]! hcm
    have hr_eq : comps[idx]!.head! = r := by
      cases hc : comps[idx]! with
      | nil => simp [hc] at hr_head
      | cons a _ => simp [hc] at hr_head; subst hr_head; rfl
    have hgx : g (z42 x) = g (z42 comps[idx]!.head!) := by rw [hr_eq]; exact hr_all x hx
    have hasgn_i : asgn[idx]! = (π (g (z42 comps[idx]!.head!))).val := by
      have hget : asgn[idx]? = some (π (g (z42 comps[idx]!.head!))).val := by
        dsimp only [asgn, repCols]
        rw [List.getElem?_map, List.getElem?_map, list_getElem?_eq_some_getElem! hidx]
        rfl
      exact list_getElem!_of_some hget
    rw [hasgn_i]; exact congrArg (fun c => (π c).val) hgx
  -- Build Fs = buildFsFromAsgn comps asgn and prove isExactPart42 q42 Fs = true!
  let Fs := buildFsFromAsgn comps asgn
  have hFs_mem : ∀ (col : Fin 5) (d : Nat),
      d ∈ Fs[col.val]! → 1 ≤ d ∧ d ≤ 21 ∧ h (z42 d) = col := by
    intro col d hd
    have hFcol : Fs[col.val]? = some (dedup (((comps.zip asgn).filterMap fun (comp, c) =>
        if c == col.val then some comp else none).flatten)) := by
      dsimp only [Fs, buildFsFromAsgn]
      rw [List.getElem?_map, List.getElem?_range col.isLt]; rfl
    rw [list_getElem!_of_some hFcol, dedup_mem_iff, List.mem_flatten] at hd
    obtain ⟨comp, hcf, hdc⟩ := hd
    rw [List.mem_filterMap] at hcf
    obtain ⟨⟨comp', c'⟩, hzip, hif⟩ := hcf
    dsimp only at hif
    by_cases hc_eq : (c' == col.val) = true
    · simp only [hc_eq, ↓reduceIte, Option.some.injEq] at hif
      subst comp'
      have hc_eq' : c' = col.val := beq_iff_eq.mp hc_eq
      obtain ⟨idx, hidx_len, hci, hai⟩ : ∃ idx < comps.length, comps[idx]? = some comp ∧ asgn[idx]? = some c' := by
        rw [List.mem_iff_getElem] at hzip
        obtain ⟨idx, hlt, heq⟩ := hzip
        rw [List.length_zip, show asgn.length = comps.length by simp [asgn, repCols], Nat.min_self] at hlt
        rw [List.getElem_zip] at heq
        simp only [Prod.mk.injEq] at heq
        refine ⟨idx, hlt, ?_, ?_⟩
        · rw [List.getElem?_eq_getElem hlt, heq.1]
        · rw [List.getElem?_eq_getElem (by simp [asgn, repCols]; omega), heq.2]
      have hcm : comp ∈ comps := List.mem_of_getElem? hci
      have hcm_ok := List.all_eq_true.mp hcomps_meta.2 comp hcm
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcm_ok
      have hd_rng := hcm_ok.2 d hdc
      have hcol_val := hcomp_col idx hidx_len d (list_getElem!_of_some hci ▸ hdc)
      rw [list_getElem!_of_some hai, hc_eq'] at hcol_val
      exact ⟨hd_rng.1, hd_rng.2, Fin.ext hcol_val⟩
    · simp only [hc_eq] at hif; cases hif
  have hExact : isExactPart42 q42 Fs = true := by
    unfold isExactPart42
    rw [Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro F hF
      rw [List.mem_iff_getElem] at hF
      obtain ⟨colN, hcolN_lt, rfl⟩ := hF
      have hcol5 : colN < 5 := by simp [Fs, buildFsFromAsgn] at hcolN_lt; exact hcolN_lt
      let col : Fin 5 := ⟨colN, hcol5⟩
      have hF_valid : ∀ d ∈ Fs[colN], 1 ≤ d ∧ d ≤ 21 := fun d hd => by
        have := hFs_mem col d (by rw [getElem!_pos Fs colN hcolN_lt]; exact hd); exact ⟨this.1, this.2.1⟩
      have hF_col : ∀ x ∈ signed42 Fs[colN], h (z42 x) = col := by
        intro x hx
        have ⟨hx0, hx42, hfx⟩ := (mem_signed42_iff hF_valid).mp hx
        have hc := (hFs_mem col (fold42 x 0) (by rw [getElem!_pos Fs colN hcolN_lt]; exact hfx)).2.2
        have hne : z42 (fold42 x 0) ≠ 0 := by
          have := fold42_bounds hx42 (by decide : 0 < 42) (by omega)
          intro e; exact absurd ((z42_eq_zero_iff (by omega)).mp e) (by omega)
        have heq : z42 x = z42 (fold42 x 0) ∨ z42 x = -z42 (fold42 x 0) := by
          have := z42_fold42 hx42 (by decide : 0 < 42)
          simpa [show z42 0 = 0 by decide] using this
        rcases heq with e | e
        · rw [e]; exact hc
        · rw [e, h_symm _ hne]; exact hc
      rw [List.all_eq_true]; intro x hx
      rw [List.all_eq_true]; intro y hy
      by_cases hxy : (x == y) = true
      · simp [hxy]
      · have hxy' : x ≠ y := fun e => hxy (beq_iff_eq.mpr e)
        have hxyf : (x == y) = false := Bool.eq_false_iff.mpr hxy
        simp only [hxyf, Bool.false_eq_true, ↓reduceIte]
        change (if (signed42 Fs[colN]).elem (sub42 y x) = true then
          q42.elem (sort3 (fold42 x 0) (fold42 y 0) (fold42 (sub42 y x) 0)) else true) = true
        by_cases hdS : (signed42 Fs[colN]).elem (sub42 y x) = true
        · have hdS' : sub42 y x ∈ signed42 Fs[colN] := elem_true.mp hdS
          have ⟨hx0, hx42, _⟩ := (mem_signed42_iff hF_valid).mp hx
          have ⟨hy0, hy42, _⟩ := (mem_signed42_iff hF_valid).mp hy
          have ⟨hd0, hd42, _⟩ := (mem_signed42_iff hF_valid).mp hdS'
          have hzx0 : z42 x ≠ 0 := fun e => absurd ((z42_eq_zero_iff hx42).mp e) (by omega)
          have hzd0 : z42 (sub42 y x) ≠ 0 := fun e => absurd ((z42_eq_zero_iff hd42).mp e) (by omega)
          have hsum_z : z42 x + z42 (sub42 y x) = z42 y := by rw [z42_sub hy42 hx42]; abel
          have hzy0 : z42 x + z42 (sub42 y x) ≠ 0 := by
            rw [hsum_z]; intro e; exact absurd ((z42_eq_zero_iff hy42).mp e) (by omega)
          have hin_q : normTri546 (z42 x).val (z42 (sub42 y x)).val (z42 x + z42 (sub42 y x)).val ∈ q :=
            (h_mono_iff _ _ hzx0 hzd0 hzy0).mp ⟨(hF_col x hx).trans (hF_col _ hdS').symm,
              (hF_col _ hdS').trans (hsum_z ▸ (hF_col y hy).symm)⟩
          rw [hsum_z, hq_eq, List.mem_map] at hin_q
          obtain ⟨⟨a, b, c⟩, habc, h13eq⟩ := hin_q
          have hrep42 : ∀ u, u < 42 → rep546 (z42 u).val = 13 * fold42 u 0 := by
            intro u hu; rw [z42_val hu, fold42_zero]; unfold rep546; dsimp only
            rw [Nat.mod_eq_of_lt (by omega : 13 * u < 546)]; split_ifs <;> omega
          have hnorm_eq : normTri546 (z42 x).val (z42 (sub42 y x)).val (z42 y).val =
              (let (p1, p2, p3) := sort3 (fold42 x 0) (fold42 y 0) (fold42 (sub42 y x) 0)
               (13 * p1, 13 * p2, 13 * p3)) := by
            unfold normTri546
            rw [hrep42 x hx42, hrep42 (sub42 y x) hd42, hrep42 y hy42, sort3_symm_23]
            exact sort3_mul13 _ _ _
          rw [hnorm_eq] at h13eq
          rcases hst : sort3 (fold42 x 0) (fold42 y 0) (fold42 (sub42 y x) 0) with ⟨p1, p2, p3⟩
          rw [hst] at h13eq
          simp only [Prod.mk.injEq] at h13eq
          have hpeq : (p1, p2, p3) = (a, b, c) := by
            simp only [Prod.mk.injEq]; omega
          simp only [hdS, ↓reduceIte, hpeq, elem_true]
          exact habc
        · have hdSf : (signed42 Fs[colN]).elem (sub42 y x) = false := Bool.eq_false_iff.mpr hdS
          simp only [hdSf, Bool.false_eq_true, ↓reduceIte]
    · rw [List.all_eq_true]
      rintro ⟨a, b, c⟩ habc
      have hcov := List.all_eq_true.mp hq42_cov (a, b, c) habc
      simp only [List.any_eq_true, Bool.and_eq_true, elem_true] at hcov
      obtain ⟨comp, hcomp, ⟨ha, hb⟩, hc⟩ := hcov
      rw [List.mem_iff_getElem] at hcomp
      obtain ⟨idx, hidx, rfl⟩ := hcomp
      have hasgn_lt : asgn[idx]! < 5 := by
        have hget : asgn[idx]? = some (π (g (z42 comps[idx]!.head!))).val := by
          dsimp only [asgn, repCols]
          rw [List.getElem?_map, List.getElem?_map, list_getElem?_eq_some_getElem! hidx]; rfl
        rw [list_getElem!_of_some hget]; exact (π _).isLt
      rw [List.any_eq_true]
      have hFs_len5 : Fs.length = 5 := by simp [Fs, buildFsFromAsgn]
      refine ⟨Fs[asgn[idx]!]!, List.mem_of_getElem? (list_getElem?_eq_some_getElem! (by omega)), ?_⟩
      have hinF : ∀ d, d ∈ comps[idx] → d ∈ Fs[asgn[idx]!]! := by
        intro d hd
        have hFcol : Fs[asgn[idx]!]? = some (dedup (((comps.zip asgn).filterMap fun (comp, col') =>
            if col' == asgn[idx]! then some comp else none).flatten)) := by
          dsimp only [Fs, buildFsFromAsgn]
          rw [List.getElem?_map, List.getElem?_range hasgn_lt]; rfl
        rw [list_getElem!_of_some hFcol, dedup_mem_iff, List.mem_flatten]
        refine ⟨comps[idx], ?_, hd⟩
        rw [List.mem_filterMap]
        refine ⟨(comps[idx], asgn[idx]!), ?_, by simp⟩
        rw [List.mem_iff_getElem]
        have hzip_len : idx < (comps.zip asgn).length := by
          rw [List.length_zip, show asgn.length = comps.length by simp [asgn, repCols]]; omega
        refine ⟨idx, hzip_len, ?_⟩
        rw [List.getElem_zip, getElem!_pos asgn idx (by simp [asgn, repCols]; omega)]
      simp only [Bool.and_eq_true, elem_true]
      exact ⟨⟨hinF a ha, hinF b hb⟩, hinF c hc⟩
  -- Use cert_partB to match `asgn` to some `pidx < 34` in `partF`!
  have hmatch := List.all_eq_true.mp hasgn_all asgn hasgn_mem
  change (if isExactPart42 q42 Fs = true then _ else true) = true at hmatch
  simp only [hExact, ↓reduceIte] at hmatch
  cases hfind : cparts.find? (fun (a, _) => a == asgn) with
  | none => rw [hfind] at hmatch; exact Bool.noConfusion hmatch
  | some entry =>
    rcases entry with ⟨a', pidx⟩
    rw [hfind] at hmatch
    dsimp only at hmatch
    have hpidx34 : pidx < 34 := by
      have hmem := List.mem_of_find?_eq_some hfind
      exact of_decide_eq_true (List.all_eq_true.mp hcparts_meta (a', pidx) hmem)
    cases hpF : partF[pidx]? with
    | none => rw [hpF] at hmatch; exact Bool.noConfusion hmatch
    | some pFs =>
      rw [hpF] at hmatch
      dsimp only at hmatch
      have hpFs_eq : partF[pidx]! = pFs := list_getElem!_of_some hpF
      -- Show sameSet between Fs[i]! and pFs[i]! for every i : Fin 5!
      have hsame_i : ∀ i : Fin 5, ∀ d, d ∈ pFs[i.val]! ↔ d ∈ Fs[i.val]! := by
        intro i d
        have hi := List.all_eq_true.mp hmatch i.val (List.mem_range.mpr i.isLt)
        have hFi : Fs[i.val]? = some Fs[i.val]! := list_getElem?_eq_some_getElem! (by simp [Fs, buildFsFromAsgn])
        have hp_len : pFs.length = 5 := by
          have hb := List.all_eq_true.mp cert_parts_basic pidx (List.mem_range.mpr hpidx34)
          rw [hpF] at hb
          cases hcv : partCover[pidx]? with
          | none => rw [hcv] at hb; exact Bool.noConfusion hb
          | some _ =>
            rw [hcv] at hb; simp only [Bool.and_eq_true, beq_iff_eq] at hb; exact hb.1.1
        have hpFi : pFs[i.val]? = some pFs[i.val]! := list_getElem?_eq_some_getElem! (by omega)
        dsimp only [Fs] at hFi
        simp only [hFi, hpFi, Bool.and_eq_true, List.all_eq_true, elem_true] at hi
        exact ⟨hi.2 d, hi.1 d⟩
      -- Construct CyclicSpec h (fun i => (partF[pidx]!)[i.val]!) and invoke cyclicSpec_contradiction!
      apply cyclicSpec_contradiction ⟨pidx, hpidx34⟩ (h := h)
      rw [hpFs_eq]
      refine ⟨h_symm, ?_, ?_, ?_, ?_⟩
      · intro i d hd; exact ⟨(hFs_mem i d ((hsame_i i d).mp hd)).1, (hFs_mem i d ((hsame_i i d).mp hd)).2.1⟩
      · intro i j hij d hdi hdj
        exact hij ((hFs_mem i d ((hsame_i i d).mp hdi)).2.2.symm.trans (hFs_mem j d ((hsame_i j d).mp hdj)).2.2)
      · intro i d hd; exact (hFs_mem i d ((hsame_i i d).mp hd)).2.2
      · intro i x y z hxy hyz hxz hc1 hc2 hc3
        have hsum : (y - x) + (z - y) = z - x := by abel
        have hne1 : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
        have hne2 : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
        have hne3 : (y - x) + (z - y) ≠ 0 := by rw [hsum]; exact sub_ne_zero.mpr hxz.symm
        have hin_q : normTri546 (y - x).val (z - y).val ((y - x) + (z - y)).val ∈ q :=
          (h_mono_iff _ _ hne1 hne2 hne3).mp ⟨hc1.trans hc2.symm, hc2.trans (hsum ▸ hc3.symm)⟩
        rw [hsum, hq_eq, List.mem_map] at hin_q
        obtain ⟨⟨a, b, c⟩, habc, h13eq⟩ := hin_q
        have htri_ok := of_decide_eq_true (List.all_eq_true.mp hq42_meta (a, b, c) habc)
        dsimp only at htri_ok
        obtain ⟨ha1, hab, hbc, hc21, _⟩ := htri_ok
        -- Every one of y-x, z-y, z-x has rep546 ∈ {13*a, 13*b, 13*c}, hence is z42 d for d ∈ signed42 (pFs[i.val]!)!
        have habc_F : a ∈ pFs[i.val]! ∧ b ∈ pFs[i.val]! ∧ c ∈ pFs[i.val]! := by
          have hcov := List.all_eq_true.mp hq42_cov (a, b, c) habc
          simp only [List.any_eq_true, Bool.and_eq_true, elem_true] at hcov
          obtain ⟨comp, hcomp, ⟨ha, hb⟩, hc⟩ := hcov
          rw [List.mem_iff_getElem] at hcomp
          obtain ⟨idx, hidx, rfl⟩ := hcomp
          -- Show asgn[idx]! = i.val (because rep546 (y-x).val ∈ {13a, 13b, 13c} and h (y-x) = i!)
          have hperm := (sort3_perm (rep546 (y - x).val) (rep546 (z - y).val) (rep546 (z - x).val))
          have hnorm_def : sort3 (rep546 (y - x).val) (rep546 (z - y).val) (rep546 (z - x).val) =
              (13 * a, 13 * b, 13 * c) := h13eq.symm
          rw [hnorm_def] at hperm
          dsimp only at hperm
          have hrep1 : rep546 (y - x).val = 13 * a ∨ rep546 (y - x).val = 13 * b ∨ rep546 (y - x).val = 13 * c :=
            (hperm.2.2.1 (rep546 (y - x).val)).mpr (Or.inl rfl)
          have hcol_z : ∀ k, k ∈ comps[idx] → 1 ≤ k → k ≤ 21 → rep546 (y - x).val = 13 * k → h (z42 k) = i := by
            intro k _ hk1 hk21 hrek
            have hzx : y - x = z42 k ∨ y - x = -z42 k := by
              have hzm := zmod_eq_or_neg_rep546 (y - x)
              rw [hrek] at hzm
              have hz_eq : ((13 * k : Nat) : ZMod 546) = z42 k := by
                unfold z42; rw [Nat.mod_eq_of_lt (by omega : k < 42)]
              rwa [hz_eq] at hzm
            have hzk0 : z42 k ≠ 0 := fun e => by have := (z42_eq_zero_iff (by omega)).mp e; omega
            rcases hzx with e | e
            · rw [← e]; exact hc1
            · rw [← h_symm _ hzk0, ← e]; exact hc1
          have hcol_asgn : asgn[idx]! = i.val := by
            rcases hrep1 with hr | hr | hr
            · rw [← hcomp_col idx hidx a (by rw [getElem!_pos comps idx hidx]; exact ha),
                  hcol_z a ha ha1 (by omega) hr]
            · rw [← hcomp_col idx hidx b (by rw [getElem!_pos comps idx hidx]; exact hb),
                  hcol_z b hb (by omega) (by omega) hr]
            · rw [← hcomp_col idx hidx c (by rw [getElem!_pos comps idx hidx]; exact hc),
                  hcol_z c hc (by omega) hc21 hr]
          have hinF : ∀ d, d ∈ comps[idx] → d ∈ pFs[i.val]! := by
            intro d hd
            rw [hsame_i i d]
            have hFcol : Fs[i.val]? = some (dedup (((comps.zip asgn).filterMap fun (comp, col') =>
                if col' == i.val then some comp else none).flatten)) := by
              dsimp only [Fs, buildFsFromAsgn]
              rw [List.getElem?_map, List.getElem?_range i.isLt]; rfl
            rw [list_getElem!_of_some hFcol, dedup_mem_iff, List.mem_flatten]
            refine ⟨comps[idx], ?_, hd⟩
            rw [List.mem_filterMap]
            refine ⟨(comps[idx], asgn[idx]!), ?_, by simp [hcol_asgn]⟩
            rw [List.mem_iff_getElem]
            have hzip_len : idx < (comps.zip asgn).length := by
              rw [List.length_zip, show asgn.length = comps.length by simp [asgn, repCols]]; omega
            refine ⟨idx, hzip_len, ?_⟩
            rw [List.getElem_zip, getElem!_pos asgn idx (by simp [asgn, repCols]; omega)]
          exact ⟨hinF a ha, hinF b hb, hinF c hc⟩
        have mk_sF : ∀ u : ZMod 546,
            (rep546 u.val = 13 * a ∨ rep546 u.val = 13 * b ∨ rep546 u.val = 13 * c) →
            ∃ d ∈ signed42 pFs[i.val]!, u = z42 d := by
          intro u hu
          have mk_one : ∀ k, 1 ≤ k → k ≤ 21 → k ∈ pFs[i.val]! → rep546 u.val = 13 * k →
              ∃ d ∈ signed42 pFs[i.val]!, u = z42 d := by
            intro k hk1 hk21 hkF hruk
            have hpValid : ∀ d ∈ pFs[i.val]!, 1 ≤ d ∧ d ≤ 21 := fun d hd => by
              have := hFs_mem i d ((hsame_i i d).mp hd); exact ⟨this.1, this.2.1⟩
            have hz_eq : ((13 * k : Nat) : ZMod 546) = z42 k := by
              unfold z42; rw [Nat.mod_eq_of_lt (by omega : k < 42)]
            rcases zmod_eq_or_neg_rep546 u with e | e
            · rw [hruk, hz_eq] at e
              refine ⟨k, (mem_signed42_iff hpValid).mpr ⟨by omega, by omega, ?_⟩, e⟩
              rw [fold42_zero]; simp only [hk21, ↓reduceIte]; exact hkF
            · rw [hruk, hz_eq, z42_neg (by omega) (by omega)] at e
              refine ⟨42 - k, (mem_signed42_iff hpValid).mpr ⟨by omega, by omega, ?_⟩, e⟩
              rw [fold42_zero]
              split_ifs
              · have heq : 42 - k = k := by omega
                rwa [heq]
              · have heq : 42 - (42 - k) = k := by omega
                rwa [heq]
          rcases hu with h | h | h
          · exact mk_one a ha1 (by omega) habc_F.1 h
          · exact mk_one b (by omega) (by omega) habc_F.2.1 h
          · exact mk_one c (by omega) hc21 habc_F.2.2 h
        have hperm := sort3_perm (rep546 (y - x).val) (rep546 (z - y).val) (rep546 (z - x).val)
        have hnorm_def : sort3 (rep546 (y - x).val) (rep546 (z - y).val) (rep546 (z - x).val) =
            (13 * a, 13 * b, 13 * c) := h13eq.symm
        rw [hnorm_def] at hperm
        dsimp only at hperm
        exact ⟨mk_sF (y - x) ((hperm.2.2.1 _).mpr (Or.inl rfl)),
          mk_sF (z - y) ((hperm.2.2.1 _).mpr (Or.inr (Or.inl rfl))),
          mk_sF (z - x) ((hperm.2.2.1 _).mpr (Or.inr (Or.inr rfl)))⟩

/-! ### Section 3.4: 17 Support-Orientation Cases (`Part A` -> `canon10_excluded`) -/

private def chosen17 (e1 e2 e3 : Nat) (bit0 : Bool) (r : Nat) : Nat :=
  if r = 182 then (if bit0 then 364 else 182)
  else if r = e1 ∨ r = e2 ∨ r = e3 then 546 - r
  else r

private def proj17 (c : Nat → Fin 6) (e1 e2 e3 : Nat) (bit0 : Bool) (x : ZMod 546) : Fin 5 :=
  ColourPresence.encode (c 546) (c (chosen17 e1 e2 e3 bit0 (rep546 x.val)))

private def GroupsMono (c : Nat → Fin 6) (groups : List (List Nat)) : Prop :=
  ∀ g ∈ groups, ∃ col : Fin 6, ∀ v ∈ g, 1 ≤ v ∧ v ≤ 545 ∧ c v = col

private theorem mergeGroupsGo_spec {c : Nat → Fin 6} :
    ∀ (gs : List (List Nat)) (cur : List Nat) (sep : List (List Nat)) (col : Fin 6),
      GroupsMono c gs → GroupsMono c sep →
      (∀ v ∈ cur, 1 ≤ v ∧ v ≤ 545 ∧ c v = col) →
      (mergeGroupsGo gs cur sep ≠ [] ∧ GroupsMono c (mergeGroupsGo gs cur sep)) := by
  intro gs
  induction gs with
  | nil =>
    intro cur sep col _ hsep hcur
    simp only [mergeGroupsGo, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    intro g hg
    simp only [List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨col, hcur⟩
    · exact hsep g hg
  | cons g gs ih =>
    intro cur sep col hgs hsep hcur
    have hg : ∃ colG, ∀ v ∈ g, 1 ≤ v ∧ v ≤ 545 ∧ c v = colG := hgs g (by simp)
    have hgs' : GroupsMono c gs := fun x hx => hgs x (by simp [hx])
    simp only [mergeGroupsGo]
    by_cases hd : listDisjoint g cur = true
    · simp only [hd, ↓reduceIte]
      apply ih cur (g :: sep) col hgs' _ hcur
      intro x hx; simp only [List.mem_cons] at hx
      exact hx.elim (fun e => e ▸ hg) (hsep x)
    · have hdf : listDisjoint g cur = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      unfold listDisjoint at hdf
      simp only [Bool.not_eq_false', List.any_eq_true, elem_true] at hdf
      obtain ⟨w, hwg, hwc⟩ := hdf
      obtain ⟨colG, hcolG⟩ := hg
      have hceq : colG = col := (hcolG w hwg).2.2.symm.trans (hcur w hwc).2.2
      apply ih (dedup (g ++ cur)) sep col hgs' hsep
      intro v hv
      rw [dedup_mem_iff, List.mem_append] at hv
      rcases hv with h | h
      · exact hceq ▸ hcolG v h
      · exact hcur v h

private theorem isSumFree_of_mono {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    {g : List Nat} {col : Fin 6} (hg : ∀ v ∈ g, 1 ≤ v ∧ v ≤ 545 ∧ c v = col) :
    isSumFree g = true := by
  unfold isSumFree
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  intro hany
  simp only [List.any_eq_true, elem_true] at hany
  obtain ⟨x, hx, y, hy, hxy⟩ := hany
  have h1 := hg x hx; have h2 := hg y hy; have h3 := hg (x + y) hxy
  exact hc x y h1.1 h2.1 (by omega) ⟨h1.2.2.trans h2.2.2.symm, h2.2.2.trans h3.2.2.symm⟩

private theorem consistentBuild_spec {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c) (mask : Nat) :
    ∀ (rest : List (List Nat)) (i : Nat) (groups : List (List Nat)),
      GroupsMono c groups →
      (∀ k (hk : k < rest.length), (mask / 2 ^ (i + k)) % 2 = 1 →
        ∃ col : Fin 6, ∀ v ∈ rest[k], 1 ≤ v ∧ v ≤ 545 ∧ c v = col) →
      ∃ out, consistentBuild mask i rest groups = some out ∧ GroupsMono c out := by
  intro rest
  induction rest with
  | nil =>
    intro i groups hgm _
    exact ⟨groups, rfl, hgm⟩
  | cons s rest ih =>
    intro i groups hgm hs_mono
    simp only [consistentBuild]
    by_cases hb : ((mask / 2 ^ i) % 2 == 1) = true
    · simp only [hb, ↓reduceIte]
      have hb1 : (mask / 2 ^ i) % 2 = 1 := beq_iff_eq.mp hb
      obtain ⟨col, hcol⟩ := hs_mono 0 (Nat.zero_lt_succ _) (by simpa using hb1)
      have ⟨hne, hgm'⟩ := mergeGroupsGo_spec groups s [] col hgm (by intro _ h; simp at h) hcol
      cases hmg : mergeGroups groups s with
      | nil => exact (hne hmg).elim
      | cons head tail =>
        have hhead_mem : head ∈ mergeGroupsGo groups s [] := by
          change head ∈ mergeGroups groups s; rw [hmg]; simp
        have hhead : ∃ colH, ∀ v ∈ head, 1 ≤ v ∧ v ≤ 545 ∧ c v = colH := hgm' head hhead_mem
        obtain ⟨colH, hcolH⟩ := hhead
        have hsf : isSumFree head = true := isSumFree_of_mono hc hcolH
        simp only [hsf, ↓reduceIte]
        apply ih (i + 1) (head :: tail) (hmg ▸ hgm')
        intro k hk hbit
        exact hs_mono (k + 1) (Nat.succ_lt_succ hk) (by rw [show i + (k + 1) = i + 1 + k by omega]; exact hbit)
    · have hbf : ((mask / 2 ^ i) % 2 == 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      apply ih (i + 1) groups hgm
      intro k hk hbit
      exact hs_mono (k + 1) (Nat.succ_lt_succ hk) (by rw [show i + (k + 1) = i + 1 + k by omega]; exact hbit)

private theorem consistentOmit_spec {c : Nat → Fin 6} (mask : Nat) (groups : List (List Nat))
    (hgm : GroupsMono c groups) :
    ∀ (rest : List (List Nat)) (i : Nat),
      (∀ k (hk : k < rest.length), (mask / 2 ^ (i + k)) % 2 ≠ 1 →
        ¬ ∃ col : Fin 6, ∀ v ∈ rest[k], 1 ≤ v ∧ v ≤ 545 ∧ c v = col) →
      consistentOmit mask groups i rest = true := by
  intro rest
  induction rest with
  | nil => intro _ _; rfl
  | cons s rest ih =>
    intro i hnot
    simp only [consistentOmit]
    by_cases hb : ((mask / 2 ^ i) % 2 == 1) = true
    · simp only [hb, ↓reduceIte]
      apply ih (i + 1)
      intro k hk hbit
      exact hnot (k + 1) (Nat.succ_lt_succ hk) (by rw [show i + (k + 1) = i + 1 + k by omega]; exact hbit)
    · have hbf : ((mask / 2 ^ i) % 2 == 1) = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      have hne1 : (mask / 2 ^ i) % 2 ≠ 1 := fun e => hb (beq_iff_eq.mpr e)
      constructor
      · rw [Bool.not_eq_true', List.any_eq_false]
        intro g hg hall
        rw [List.all_eq_true] at hall
        obtain ⟨col, hcol⟩ := hgm g hg
        apply hnot 0 (Nat.zero_lt_succ _) (by simpa using hne1)
        exact ⟨col, fun v hv => hcol v (elem_true.mp (hall v hv))⟩
      · apply ih (i + 1)
        intro k hk hbit
        exact hnot (k + 1) (Nat.succ_lt_succ hk) (by rw [show i + (k + 1) = i + 1 + k by omega]; exact hbit)

private theorem checkMaskRange_sound (sp : Case17Spec) (allSites : List (List Nat)) (eqBit : Nat) :
    ∀ (n m : Nat), m < n →
      checkMaskRange sp allSites eqBit n = true →
      (m / eqBit) % 2 = 1 →
      (sp.multIdxs.all fun idxs => listMemBit idxs m) = true →
      isConsistent allSites m = true →
      sp.surv.any (fun (sm, _, _, _) => sm == m) = true := by
  intro n
  induction n with
  | zero => intro m hm; omega
  | succ n ih =>
    intro m hm hchk heq hmult hcons
    simp only [checkMaskRange, Bool.and_eq_true] at hchk
    obtain ⟨hok, hrest⟩ := hchk
    by_cases hmn : m = n
    · subst hmn
      have heq0 : ((m / eqBit) % 2 == 0) = false := by simp [heq]
      simp only [heq0, Bool.false_eq_true, ↓reduceIte, hmult, hcons, Bool.not_true] at hok
      exact hok
    · exact ih m (by omega) hrest heq hmult hcons

/-- Any of the 17 `(support, bit0)` cases in `cases17` is excluded under `NoFive` alone. -/
private theorem case17_excluded (idx : Fin 17) {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (hfive : MixedPairCore.NoFive)
    (hsupp : ∀ s, 1 ≤ s → s ≤ 272 → c s ≠ c (546 - s) →
      s = 182 ∨ s = cases17[idx.val]!.e1 ∨ s = cases17[idx.val]!.e2 ∨ s = cases17[idx.val]!.e3)
    (hlow : c cases17[idx.val]!.e1 = c 546 ∧ c cases17[idx.val]!.e2 = c 546 ∧
      c cases17[idx.val]!.e3 = c 546)
    (h182 : c (if cases17[idx.val]!.bit0 then 364 else 182) ≠ c 546) : False := by
  classical
  have h17len : cases17.length = 17 := by decide
  have hsp_some : cases17[idx.val]? = some cases17[idx.val]! := list_getElem?_eq_some_getElem! (by omega)
  set sp := cases17[idx.val]!
  have hsp_mem : sp ∈ cases17 := List.mem_of_getElem? hsp_some
  have hpot_ok := List.all_eq_true.mp cert_cases17_pot sp hsp_mem
  have hmult_ok := List.all_eq_true.mp cert_cases17_mults sp hsp_mem
  have hcls_ok := List.all_eq_true.mp cert_cases17_classify sp hsp_mem
  have hmeta_ok := List.all_eq_true.mp cases17_meta_ok sp hsp_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta_ok
  obtain ⟨⟨he_rng, hpot_meta⟩, hsurv_meta⟩ := hmeta_ok
  obtain ⟨he1_lo, he1_hi, he2_lo, he2_hi, he3_lo, he3_hi, he1_ne, he2_ne, he3_ne⟩ := he_rng
  -- Define symmetric 5-colouring h0 = proj17 c sp.e1 sp.e2 sp.e3 sp.bit0!
  let h0 : ZMod 546 → Fin 5 := proj17 c sp.e1 sp.e2 sp.e3 sp.bit0
  have h0_symm : ∀ x : ZMod 546, h0 (-x) = h0 x := fun x => by
    unfold h0 proj17; rw [rep546_neg]
  have h_chosen_avail : ∀ r, 1 ≤ r → r ≤ 273 →
      Available 546 c r (c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r)) := by
    intro r hr1 hr2
    unfold chosen17
    by_cases h182r : r = 182
    · subst h182r; simp only [↓reduceIte]
      refine ⟨h182, ?_⟩
      cases sp.bit0
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [h182r, ↓reduceIte]
      by_cases he : r = sp.e1 ∨ r = sp.e2 ∨ r = sp.e3
      · simp only [he, ↓reduceIte]
        have hcr : c r = c 546 := by rcases he with rfl | rfl | rfl <;> tauto
        refine ⟨?_, Or.inr rfl⟩
        intro h546
        exact hc r (546 - r) hr1 (by omega) (by omega)
          ⟨hcr.trans h546.symm, by simpa [show r + (546 - r) = 546 by omega] using h546⟩
      · simp only [he, ↓reduceIte]
        refine ⟨?_, Or.inl rfl⟩
        intro h546
        by_cases h273 : r = 273
        · subst h273
          exact hc 273 273 (by omega) (by omega) (by omega) ⟨rfl, h546⟩
        · have hint : c r = c (546 - r) := by
            by_contra hne
            have := hsupp r hr1 (by omega) hne
            tauto
          exact hc r (546 - r) hr1 (by omega) (by omega)
            ⟨hint, by simpa [show r + (546 - r) = 546 by omega] using hint.symm.trans h546⟩
  have h_chosen_eq_iff : ∀ r1 r2, 1 ≤ r1 → r1 ≤ 273 → 1 ≤ r2 → r2 ≤ 273 →
      (ColourPresence.encode (c 546) (c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r1)) =
       ColourPresence.encode (c 546) (c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r2)) ↔
       c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r1) = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r2)) := by
    intro r1 r2 hr1a hr1b hr2a hr2b
    constructor
    · exact ColourPresence.encode_injective (h_chosen_avail r1 hr1a hr1b).1 (h_chosen_avail r2 hr2a hr2b).1
    · intro e; rw [e]
  -- Helper: sitesOf membership properties!
  have h_sites_prop : ∀ a b d, 1 ≤ a → a ≤ 273 → 1 ≤ b → b ≤ 273 → 1 ≤ d → d ≤ 273 →
      let s := sitesOf sp.e1 sp.e2 sp.e3 sp.bit0 (a, b, d)
      chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 a ∈ s ∧
      chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 b ∈ s ∧
      chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 d ∈ s ∧
      (∀ v ∈ s, 1 ≤ v ∧ v ≤ 545 ∧
        (c v = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 a) ∨
         c v = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 b) ∨
         c v = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 d))) := by
    intro a b d ha1 ha2 hb1 hb2 hd1 hd2
    have forLbl_prop : ∀ r, 1 ≤ r → r ≤ 273 →
        let L := if r == 182 then [if sp.bit0 then 364 else 182]
          else if r == sp.e1 || r == sp.e2 || r == sp.e3 then [546 - r]
          else [r, 546 - r]
        chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r ∈ L ∧
        (∀ v ∈ L, 1 ≤ v ∧ v ≤ 545 ∧ c v = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r)) := by
      intro r hr1 hr2
      dsimp only; unfold chosen17
      by_cases h182r : r = 182
      · subst h182r; simp only [beq_self_eq_true, ↓reduceIte, List.mem_singleton]
        refine ⟨trivial, fun v hv => ?_⟩
        subst hv; cases sp.bit0 <;> exact ⟨by decide, by decide, rfl⟩
      · have h182f : (r == 182) = false := beq_false_of_ne h182r
        simp only [h182r, h182f, Bool.false_eq_true, ↓reduceIte]
        by_cases he : r = sp.e1 ∨ r = sp.e2 ∨ r = sp.e3
        · have het : (r == sp.e1 || r == sp.e2 || r == sp.e3) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq]; rcases he with rfl|rfl|rfl <;> tauto
          simp only [he, het, ↓reduceIte, List.mem_singleton]
          exact ⟨trivial, fun v hv => by subst hv; exact ⟨by omega, by omega, rfl⟩⟩
        · have hef : (r == sp.e1 || r == sp.e2 || r == sp.e3) = false := by
            rw [Bool.eq_false_iff]; intro h; simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto
          simp only [he, hef, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨Or.inl trivial, fun v hv => ?_⟩
          rcases hv with rfl | rfl
          · exact ⟨hr1, by omega, rfl⟩
          · refine ⟨by omega, by omega, ?_⟩
            by_cases h273 : r = 273
            · subst h273; rfl
            · by_contra hne
              exact he (by have := hsupp r hr1 (by omega) (Ne.symm hne); tauto)
    have pa := forLbl_prop a ha1 ha2
    have pb := forLbl_prop b hb1 hb2
    have pd := forLbl_prop d hd1 hd2
    dsimp only [sitesOf]
    refine ⟨dedup_mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ pa.1)),
      dedup_mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ pb.1)),
      dedup_mem_iff.mpr (List.mem_append_right _ pd.1), ?_⟩
    intro v hv
    rw [dedup_mem_iff, List.mem_append, List.mem_append] at hv
    rcases hv with (h | h) | h
    · have := pa.2 v h; exact ⟨this.1, this.2.1, Or.inl this.2.2⟩
    · have := pb.2 v h; exact ⟨this.1, this.2.1, Or.inr (Or.inl this.2.2)⟩
    · have := pd.2 v h; exact ⟨this.1, this.2.1, Or.inr (Or.inr this.2.2)⟩
  -- Every monochromatic triangle of h0 has normTri546 ∈ sp.pot!
  have hmono_in_pot : ∀ x y : ZMod 546, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      h0 x = h0 y → h0 y = h0 (x + y) → normTri546 x.val y.val (x + y).val ∈ sp.pot := by
    intro x y hx hy hxy he1 he2
    have hx_val : 0 < x.val ∧ x.val < 546 := ⟨Nat.pos_of_ne_zero (fun e => hx (ZMod.val_injective 546 (e.trans (by decide : 0 = (0 : ZMod 546).val)))), x.val_lt⟩
    have hy_val : 0 < y.val ∧ y.val < 546 := ⟨Nat.pos_of_ne_zero (fun e => hy (ZMod.val_injective 546 (e.trans (by decide : 0 = (0 : ZMod 546).val)))), y.val_lt⟩
    have hxy_val : 0 < (x + y).val ∧ (x + y).val < 546 := ⟨Nat.pos_of_ne_zero (fun e => hxy (ZMod.val_injective 546 (e.trans (by decide : 0 = (0 : ZMod 546).val)))), (x + y).val_lt⟩
    set rx := rep546 x.val
    set ry := rep546 y.val
    set rz := rep546 (x + y).val
    have hrx : 1 ≤ rx ∧ rx ≤ 273 := ⟨rep546_pos (by rw [Nat.mod_eq_of_lt hx_val.2]; exact hx_val.1), rep546_le _⟩
    have hry : 1 ≤ ry ∧ ry ≤ 273 := ⟨rep546_pos (by rw [Nat.mod_eq_of_lt hy_val.2]; exact hy_val.1), rep546_le _⟩
    have hrz : 1 ≤ rz ∧ rz ≤ 273 := ⟨rep546_pos (by rw [Nat.mod_eq_of_lt hxy_val.2]; exact hxy_val.1), rep546_le _⟩
    have hc1 : c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 rx) = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 ry) :=
      (h_chosen_eq_iff rx ry hrx.1 hrx.2 hry.1 hry.2).mp he1
    have hc2 : c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 ry) = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 rz) :=
      (h_chosen_eq_iff ry rz hry.1 hry.2 hrz.1 hrz.2).mp he2
    set col := c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 rx)
    -- Step 1: By MixedPairCore.no_lifted, at least TWO of rx, ry, rz are in supp = [182, sp.e1, sp.e2, sp.e3]!
    let supp := [182, sp.e1, sp.e2, sp.e3]
    have h_intact_of_not_supp : ∀ u : ZMod 546, 0 < u.val → rep546 u.val ∉ supp → c u.val = c (546 - u.val) := by
      intro u hu hnot
      have hru : rep546 u.val = MixedPairCore.rep 546 u.val := rep546_eq_rep u.val_lt
      have hnot_m : ¬ Mixed 546 c (rep546 u.val) := by
        intro hm
        have hr_le : rep546 u.val ≤ 273 := rep546_le _
        have hr_pos : 1 ≤ rep546 u.val := rep546_pos (by rw [Nat.mod_eq_of_lt u.val_lt]; exact hu)
        by_cases h273 : rep546 u.val = 273
        · exact hm (by rw [h273])
        · have := hsupp (rep546 u.val) hr_pos (by omega) hm
          apply hnot; simp [supp]; tauto
      rw [hru, mixed_rep u.val_lt] at hnot_m
      exact Classical.byContradiction hnot_m
    have htwo : (rx ∈ supp ∧ ry ∈ supp) ∨ (rx ∈ supp ∧ rz ∈ supp) ∨ (ry ∈ supp ∧ rz ∈ supp) := by
      by_contra hnot2
      have hclean : (c x.val = c (546 - x.val) ∧ c y.val = c (546 - y.val)) ∨
          (c x.val = c (546 - x.val) ∧ c (x + y).val = c (546 - (x + y).val)) ∨
          (c y.val = c (546 - y.val) ∧ c (x + y).val = c (546 - (x + y).val)) := by
        by_cases hxS : rx ∈ supp <;> by_cases hyS : ry ∈ supp <;> by_cases hzS : rz ∈ supp
        · exact (hnot2 (Or.inl ⟨hxS, hyS⟩)).elim
        · exact (hnot2 (Or.inl ⟨hxS, hyS⟩)).elim
        · exact (hnot2 (Or.inr (Or.inl ⟨hxS, hzS⟩))).elim
        · exact Or.inr (Or.inr ⟨h_intact_of_not_supp y hy_val.1 hyS, h_intact_of_not_supp (x + y) hxy_val.1 hzS⟩)
        · exact (hnot2 (Or.inr (Or.inr ⟨hyS, hzS⟩))).elim
        · exact Or.inr (Or.inl ⟨h_intact_of_not_supp x hx_val.1 hxS, h_intact_of_not_supp (x + y) hxy_val.1 hzS⟩)
        · exact Or.inl ⟨h_intact_of_not_supp x hx_val.1 hxS, h_intact_of_not_supp y hy_val.1 hyS⟩
        · exact Or.inl ⟨h_intact_of_not_supp x hx_val.1 hxS, h_intact_of_not_supp y hy_val.1 hyS⟩
      have pa : Available 546 c x.val col :=
        available_unfold hx_val.2 (rep546_eq_rep hx_val.2 ▸ h_chosen_avail rx hrx.1 hrx.2)
      have pb : Available 546 c y.val col :=
        available_unfold hy_val.2 (rep546_eq_rep hy_val.2 ▸ (hc1 ▸ h_chosen_avail ry hry.1 hry.2))
      have pz : Available 546 c (x + y).val col :=
        available_unfold hxy_val.2 (rep546_eq_rep hxy_val.2 ▸ ((hc1.trans hc2) ▸ h_chosen_avail rz hrz.1 hrz.2))
      exact no_lifted hc hx_val hy_val hxy_val (ZMod.val_add x y).symm pa pb pz hclean
    -- Step 2: Check isSumFree (sitesOf ... (normTri546 x.val y.val (x + y).val)) = true!
    have hsf : isSumFree (sitesOf sp.e1 sp.e2 sp.e3 sp.bit0 (normTri546 x.val y.val (x + y).val)) = true := by
      rcases hnt : normTri546 x.val y.val (x + y).val with ⟨a, b, d⟩
      have hperm := sort3_perm rx ry rz
      have hnt' : sort3 rx ry rz = (a, b, d) := hnt
      rw [hnt'] at hperm
      have hcol_of : ∀ w, (w = rx ∨ w = ry ∨ w = rz) →
          1 ≤ w ∧ w ≤ 273 ∧ c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 w) = col := by
        intro w hw; rcases hw with rfl | rfl | rfl
        · exact ⟨hrx.1, hrx.2, rfl⟩
        · exact ⟨hry.1, hry.2, hc1.symm⟩
        · exact ⟨hrz.1, hrz.2, (hc1.trans hc2).symm⟩
      have pa := hcol_of a ((hperm.2.2.1 a).mp (Or.inl rfl))
      have pb := hcol_of b ((hperm.2.2.1 b).mp (Or.inr (Or.inl rfl)))
      have pd := hcol_of d ((hperm.2.2.1 d).mp (Or.inr (Or.inr rfl)))
      have hs := (h_sites_prop a b d pa.1 pa.2.1 pb.1 pb.2.1 pd.1 pd.2.1).2.2.2
      exact isSumFree_of_mono hc (col := col) fun v hv => by
        have ⟨h1, h2, h3⟩ := hs v hv
        exact ⟨h1, h2, by rcases h3 with h|h|h <;> rw [h] <;> [exact pa.2.2; exact pb.2.2; exact pd.2.2]⟩
    -- Step 3: Any two u, v ∈ {x, y, x+y} whose reps a, b are in supp determine the third rep as (a+b)%546 or (546+a-b)%546!
    simp only [checkPotComplete, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, elem_true] at hpot_ok
    have hpot_pair := hpot_ok.2
    have finish_of_pair : ∀ (u v w : ZMod 546),
        (u + v = w ∨ u + w = v ∨ v + w = u) →
        rep546 u.val ∈ supp → rep546 v.val ∈ supp → w ≠ 0 →
        normTri546 u.val v.val w.val = normTri546 x.val y.val (x + y).val →
        normTri546 x.val y.val (x + y).val ∈ sp.pot := by
      intro u v w hrel huS hvS hw0 hnorm_eq
      set a := rep546 u.val; set b := rep546 v.val
      have ha273 : a ≤ 273 := rep546_le _
      have hb273 : b ≤ 273 := rep546_le _
      have hpair := hpot_pair a huS b hvS
      -- Show rep546 w.val = rep546 ((a + b) % 546) ∨ rep546 w.val = rep546 ((546 + a - b) % 546)!
      have hrep_w : rep546 w.val = rep546 ((a + b) % 546) ∨ rep546 w.val = rep546 ((546 + a - b) % 546) := by
        have hpm : w = (a : ZMod 546) + (b : ZMod 546) ∨ w = -((a : ZMod 546) + (b : ZMod 546)) ∨
            w = (a : ZMod 546) - (b : ZMod 546) ∨ w = -((a : ZMod 546) - (b : ZMod 546)) := by
          rcases zmod_eq_or_neg_rep546 u with hu' | hu' <;>
          rcases zmod_eq_or_neg_rep546 v with hv' | hv' <;>
          rcases hrel with h | h | h
          · left; rw [← h, hu', hv']
          · right; right; right; have : w = v - u := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
          · right; right; left; have : w = u - v := eq_sub_of_add_eq' h; rw [this, hu', hv']
          · right; right; left; rw [← h, hu', hv']; abel
          · right; left; have : w = v - u := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
          · left; have : w = u - v := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
          · right; right; right; rw [← h, hu', hv']; abel
          · left; have : w = v - u := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
          · right; left; have : w = u - v := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
          · right; left; rw [← h, hu', hv']; abel
          · right; right; left; have : w = v - u := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
          · right; right; right; have : w = u - v := eq_sub_of_add_eq' h; rw [this, hu', hv']; abel
        have hadd_v : ((a : ZMod 546) + (b : ZMod 546)).val = (a + b) % 546 := by
          rw [← Nat.cast_add, ZMod.val_natCast]
        have hsub_v : ((a : ZMod 546) - (b : ZMod 546)).val = (546 + a - b) % 546 := by
          have : ((546 + a - b : Nat) : ZMod 546) = (a : ZMod 546) - (b : ZMod 546) := by
            apply eq_sub_of_add_eq
            rw [← Nat.cast_add, show 546 + a - b + b = 546 + a by omega, Nat.cast_add]
            have h546 : ((546 : Nat) : ZMod 546) = 0 := by decide
            rw [h546, zero_add]
          rw [← this, ZMod.val_natCast]
        rcases hpm with h | h | h | h
        · left; rw [h, hadd_v]
        · left; rw [h, rep546_neg, hadd_v]
        · right; rw [h, hsub_v]
        · right; rw [h, rep546_neg, hsub_v]
      have hw_pos : 1 ≤ rep546 w.val :=
        rep546_pos (by rw [Nat.mod_eq_of_lt w.val_lt]; exact Nat.pos_of_ne_zero (fun e =>
          hw0 (ZMod.val_injective 546 (e.trans (by decide : 0 = (0 : ZMod 546).val)))))
      rcases hrep_w with hw1 | hw2
      · have hs1_ne : (a + b) % 546 ≠ 0 := fun e => by
          rw [e] at hw1; have h0r : rep546 0 = 0 := rfl; rw [h0r] at hw1; omega
        have ht_eq : normTri546 a b ((a + b) % 546) = normTri546 x.val y.val (x + y).val := by
          rw [← hnorm_eq]; unfold normTri546; rw [rep546_of_le ha273, rep546_of_le hb273, ← hw1]
        rcases hpair.1 with h0' | hmem | hnsf
        · exact (hs1_ne h0').elim
        · rwa [ht_eq] at hmem
        · rw [ht_eq, hsf] at hnsf; exact Bool.noConfusion hnsf
      · have hs2_ne : (546 + a - b) % 546 ≠ 0 := fun e => by
          rw [e] at hw2; have h0r : rep546 0 = 0 := rfl; rw [h0r] at hw2; omega
        have ht_eq : normTri546 a b ((546 + a - b) % 546) = normTri546 x.val y.val (x + y).val := by
          rw [← hnorm_eq]; unfold normTri546; rw [rep546_of_le ha273, rep546_of_le hb273, ← hw2]
        rcases hpair.2 with h0' | hmem | hnsf
        · exact (hs2_ne h0').elim
        · rwa [ht_eq] at hmem
        · rw [ht_eq, hsf] at hnsf; exact Bool.noConfusion hnsf
    rcases htwo with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact finish_of_pair x y (x + y) (Or.inl rfl) h1 h2 hxy rfl
    · exact finish_of_pair x (x + y) y (Or.inr (Or.inl rfl)) h1 h2 hy (by unfold normTri546; exact sort3_symm_23 _ _ _)
    · exact finish_of_pair y (x + y) x (Or.inr (Or.inl (add_comm y x))) h1 h2 hx
        (by unfold normTri546; rw [sort3_symm_23, sort3_symm_12])
  -- Define actualMask over sp.pot using triIsMono!
  let triMonoB (i : Nat) : Bool :=
    match sp.pot[i]? with
    | some (a, b, d) => decide (h0 (a : ZMod 546) = h0 (b : ZMod 546) ∧ h0 (b : ZMod 546) = h0 (d : ZMod 546))
    | none => false
  let actualMask : Nat :=
    (List.range sp.pot.length).foldl (fun acc i => if triMonoB i then acc + 2 ^ i else acc) 0
  have ⟨hmask_lt, hmask_bit⟩ := bitmask_foldl_spec triMonoB sp.pot.length
  have hmask_iff : ∀ i (hi : i < sp.pot.length),
      (actualMask / 2 ^ i) % 2 = 1 ↔
      (h0 (sp.pot[i].1 : ZMod 546) = h0 (sp.pot[i].2.1 : ZMod 546) ∧
       h0 (sp.pot[i].2.1 : ZMod 546) = h0 (sp.pot[i].2.2 : ZMod 546)) := by
    intro i hi
    rw [hmask_bit i hi]
    dsimp only [triMonoB]
    have hget := List.getElem?_eq_getElem hi
    simp only [hget]
    rcases sp.pot[i] with ⟨a, b, d⟩
    by_cases hm : h0 (a : ZMod 546) = h0 (b : ZMod 546) ∧ h0 (b : ZMod 546) = h0 (d : ZMod 546)
    · simp [hm]
    · simp [hm]
  -- Property 1: eqIdx bit is set (since (182, 182, 182) is trivially monochromatic)!
  have heq_bit : (actualMask / 2 ^ sp.eqIdx) % 2 = 1 := by
    simp only [checkPotComplete, Bool.and_eq_true, beq_iff_eq] at hpot_ok
    have heq_some : sp.pot[sp.eqIdx]? = some (182, 182, 182) := hpot_ok.1.2
    rw [List.getElem?_eq_some_iff] at heq_some
    obtain ⟨heq_lt, heq_val⟩ := heq_some
    rw [hmask_iff sp.eqIdx heq_lt, heq_val]
    exact ⟨rfl, rfl⟩
  -- Property 2: Every multiplier in sp.mults forces a bit in sp.multIdxs via MixedPairCore.pull_mono hfive!
  have hmult_bits : (sp.multIdxs.all fun idxs => listMemBit idxs actualMask) = true := by
    simp only [checkMultIdxs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, elem_true] at hmult_ok
    obtain ⟨⟨hmlen, hmu_in⟩, hzip_ok⟩ := hmult_ok
    rw [List.all_eq_true]
    intro idxs hidxs
    rw [List.mem_iff_getElem] at hidxs
    obtain ⟨k, hk, rfl⟩ := hidxs
    have hk_m : k < sp.mults.length := by omega
    set u := sp.mults[k]
    have hu_w : u ∈ allWitnessMults := hmu_in u (List.getElem_mem hk_m)
    have hu_safe := List.all_eq_true.mp cert_mults_safe u hu_w
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hu_safe
    obtain ⟨hu_pos, hu_ndiv13⟩ := hu_safe
    have hu_pos' : ∀ i, 0 < i → i ≤ 161 → 0 < u * i % 546 := fun i h1 h2 =>
      hu_pos i (List.mem_range'.mpr ⟨i - 1, by omega, by omega⟩)
    -- Apply MixedPairCore.pull_mono hfive to d i := c (chosen17 ... (pull 546 u i))!
    let d : Nat → Fin 6 := fun i => c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 (pull 546 u i))
    have hd_avail : ∀ i, 0 < i → i ≤ 161 → Available 546 c (pull 546 u i) (d i) := by
      intro i hi1 hi2
      have hp := rep_bounds (hu_pos' i hi1 hi2) (Nat.mod_lt _ (by decide : 0 < 546))
      have hle : pull 546 u i ≤ 273 := by unfold pull MixedPairCore.rep; omega
      exact h_chosen_avail (pull 546 u i) hp.1 hle
    obtain ⟨x, y, hx, hy, hxy, hdx, hdy⟩ := pull_mono hfive hd_avail
    -- Lift to ZMod 546: ux = u*x, uy = u*y, uxy = u*(x+y)
    let ux : ZMod 546 := ((u * x : Nat) : ZMod 546)
    let uy : ZMod 546 := ((u * y : Nat) : ZMod 546)
    have hux_val : ux.val = u * x % 546 := by rw [ZMod.val_natCast]
    have huy_val : uy.val = u * y % 546 := by rw [ZMod.val_natCast]
    have huxy_eq : ux + uy = ((u * (x + y) : Nat) : ZMod 546) := by dsimp only [ux, uy]; push_cast; ring
    have huxy_val : (ux + uy).val = u * (x + y) % 546 := by rw [huxy_eq, ZMod.val_natCast]
    have hux0 : ux ≠ 0 := fun e => by
      have h0v := congrArg ZMod.val e; rw [hux_val, ZMod.val_zero] at h0v; have := hu_pos' x hx (by omega); omega
    have huy0 : uy ≠ 0 := fun e => by
      have h0v := congrArg ZMod.val e; rw [huy_val, ZMod.val_zero] at h0v; have := hu_pos' y hy (by omega); omega
    have huxy0 : ux + uy ≠ 0 := fun e => by
      have h0v := congrArg ZMod.val e; rw [huxy_val, ZMod.val_zero] at h0v; have := hu_pos' (x + y) (by omega) hxy; omega
    have hpull_eq : ∀ i, rep546 (((u * i : Nat) : ZMod 546).val) = pull 546 u i := by
      intro i; rw [ZMod.val_natCast, rep546_eq_rep (Nat.mod_lt _ (by decide : 0 < 546))]; rfl
    have he1 : h0 ux = h0 uy := by
      unfold h0 proj17; rw [hpull_eq x, hpull_eq y]; exact congrArg (ColourPresence.encode (c 546)) hdx
    have he2 : h0 uy = h0 (ux + uy) := by
      unfold h0 proj17; rw [huxy_eq, hpull_eq y, hpull_eq (x + y)]; exact congrArg (ColourPresence.encode (c 546)) hdy
    have ht_pot : normTri546 ux.val uy.val (ux + uy).val ∈ sp.pot := hmono_in_pot ux uy hux0 huy0 huxy0 he1 he2
    -- Every element of sp.pot is divisible by 13, and u % 13 ≠ 0, so 13 ∣ x and 13 ∣ y!
    have hdiv13_pot : ∀ t ∈ sp.pot, t.1 % 13 = 0 ∧ t.2.1 % 13 = 0 ∧ t.2.2 % 13 = 0 := by
      simp only [checkPotComplete, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpot_ok
      intro t ht; have := hpot_ok.1.1.2 t ht; exact ⟨this.1.1.1.1.1.1, this.1.1.1.1.1.2, this.1.1.1.1.2⟩
    have h13_all := hdiv13_pot _ ht_pot
    have hperm := sort3_perm (rep546 ux.val) (rep546 uy.val) (rep546 (ux + uy).val)
    have hdiv13_rep : ∀ w, (w = rep546 ux.val ∨ w = rep546 uy.val) → w % 13 = 0 := by
      intro w hw
      have := (hperm.2.2.1 w).mpr (by rcases hw with rfl | rfl <;> tauto)
      rcases this with rfl | rfl | rfl <;> [exact h13_all.1; exact h13_all.2.1; exact h13_all.2.2]
    have hdiv13_mul : ∀ i, rep546 (u * i % 546) % 13 = 0 → i % 13 = 0 := by
      intro i hrep
      have hm13 : (u * i % 546) % 13 = 0 := by
        unfold rep546 at hrep; dsimp only at hrep
        rw [Nat.mod_mod] at hrep; split_ifs at hrep <;> omega
      have hui13 : 13 ∣ u * i := by
        have h13_546 : 13 ∣ 546 := ⟨42, rfl⟩
        have := Nat.dvd_of_mod_eq_zero hm13
        have hdm := Nat.div_add_mod (u * i) 546
        omega
      have hcop : Nat.Coprime 13 u := by
        have hp13 : Nat.Prime 13 := by decide
        exact (hp13.coprime_iff_not_dvd).mpr (fun hd => hu_ndiv13 (Nat.mod_eq_zero_of_dvd hd))
      exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hui13)
    have hx13 : x % 13 = 0 := hdiv13_mul x (by rw [← hux_val]; exact hdiv13_rep _ (Or.inl rfl))
    have hy13 : y % 13 = 0 := hdiv13_mul y (by rw [← huy_val]; exact hdiv13_rep _ (Or.inr rfl))
    let a0 := min (x / 13) (y / 13)
    let b0 := max (x / 13) (y / 13)
    have hab_pairs : (a0, b0) ∈ pairs12 := by
      unfold pairs12
      rw [List.mem_flatMap]
      refine ⟨a0, List.mem_range'.mpr ⟨a0 - 1, by omega, by omega⟩, ?_⟩
      rw [List.mem_map]
      exact ⟨b0, List.mem_range'.mpr ⟨b0 - a0, by omega, by omega⟩, rfl⟩
    have ht_eq_ab : normTri546 (u * (13 * a0)) (u * (13 * b0)) (u * (13 * (a0 + b0))) =
        normTri546 ux.val uy.val (ux + uy).val := by
      have hx_eq : 13 * (x / 13) = x := by omega
      have hy_eq : 13 * (y / 13) = y := by omega
      have hnorm_mod : normTri546 ux.val uy.val (ux + uy).val =
          normTri546 (u * x) (u * y) (u * (x + y)) := by
        unfold normTri546; rw [hux_val, huy_val, huxy_val, rep546_mod, rep546_mod, rep546_mod]
      rw [hnorm_mod]
      by_cases hle : x / 13 ≤ y / 13
      · have ha' : 13 * a0 = x := by simp [a0, min_eq_left hle, hx_eq]
        have hb' : 13 * b0 = y := by simp [b0, max_eq_right hle, hy_eq]
        rw [ha', hb', show 13 * (a0 + b0) = x + y by omega]
      · have ha' : 13 * a0 = y := by simp [a0, min_eq_right (by omega : y / 13 ≤ x / 13), hy_eq]
        have hb' : 13 * b0 = x := by simp [b0, max_eq_left (by omega : y / 13 ≤ x / 13), hx_eq]
        rw [ha', hb', show 13 * (a0 + b0) = x + y by omega]
        unfold normTri546; exact sort3_symm_12 _ _ _
    obtain ⟨tIdx, htIdx⟩ := idxOfTri_exists_of_mem ht_pot
    have ⟨htIdx_lt, htIdx_get⟩ := idxOfTri_some_iff sp.pot tIdx htIdx
    have hzip_mem : (u, sp.multIdxs[k]) ∈ sp.mults.zip sp.multIdxs := by
      rw [List.mem_iff_getElem]
      exact ⟨k, by rw [List.length_zip]; omega, by rw [List.getElem_zip]⟩
    have hpair_ok := hzip_ok (u, sp.multIdxs[k]) hzip_mem (a0, b0) hab_pairs
    dsimp only at hpair_ok
    rw [ht_eq_ab, htIdx] at hpair_ok
    dsimp only at hpair_ok
    rw [elem_true] at hpair_ok
    -- Show bit tIdx is set in actualMask!
    have htIdx_bit : (actualMask / 2 ^ tIdx) % 2 = 1 := by
      rw [hmask_iff tIdx htIdx_lt]
      have hget : sp.pot[tIdx] = normTri546 ux.val uy.val (ux + uy).val := by
        rw [List.getElem?_eq_getElem htIdx_lt, Option.some.injEq] at htIdx_get; exact htIdx_get
      rw [hget]
      rcases hnt : normTri546 ux.val uy.val (ux + uy).val with ⟨p1, p2, p3⟩
      have hperm' := sort3_perm (rep546 ux.val) (rep546 uy.val) (rep546 (ux + uy).val)
      have hnt' : sort3 (rep546 ux.val) (rep546 uy.val) (rep546 (ux + uy).val) = (p1, p2, p3) := hnt
      rw [hnt'] at hperm'
      have hcol_of : ∀ w, (w = rep546 ux.val ∨ w = rep546 uy.val ∨ w = rep546 (ux + uy).val) →
          h0 (w : ZMod 546) = h0 ux := by
        intro w hw
        have hrep_z : ∀ v : ZMod 546, h0 ((rep546 v.val : Nat) : ZMod 546) = h0 v := by
          intro v; rcases zmod_eq_or_neg_rep546 v with e | e
          · rw [← e]
          · rw [← h0_symm, ← e]
        rcases hw with rfl | rfl | rfl
        · exact hrep_z ux
        · rw [hrep_z uy, he1]
        · rw [hrep_z (ux + uy), ← he2, ← he1]
      have c1 := hcol_of p1 ((hperm'.2.2.1 p1).mp (Or.inl rfl))
      have c2 := hcol_of p2 ((hperm'.2.2.1 p2).mp (Or.inr (Or.inl rfl)))
      have c3 := hcol_of p3 ((hperm'.2.2.1 p3).mp (Or.inr (Or.inr rfl)))
      exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩
    unfold listMemBit
    rw [List.any_eq_true]
    exact ⟨tIdx, hpair_ok, beq_iff_eq.mpr htIdx_bit⟩
  -- Property 3: isConsistent allSites actualMask = true!
  let allSites := sp.pot.map (sitesOf sp.e1 sp.e2 sp.e3 sp.bit0)
  have hcons : isConsistent allSites actualMask = true := by
    unfold isConsistent
    have hall_len : allSites.length = sp.pot.length := List.length_map _
    have hpot_rng : ∀ k (hk : k < sp.pot.length),
        1 ≤ sp.pot[k].1 ∧ sp.pot[k].1 ≤ 273 ∧
        1 ≤ sp.pot[k].2.1 ∧ sp.pot[k].2.1 ≤ 273 ∧
        1 ≤ sp.pot[k].2.2 ∧ sp.pot[k].2.2 ≤ 273 := by
      intro k hk
      have htm := of_decide_eq_true (List.all_eq_true.mp hpot_meta sp.pot[k] (List.getElem_mem hk))
      obtain ⟨h1, h2, h3, h4, _⟩ := htm
      exact ⟨h1, Nat.le_trans h2 (Nat.le_trans h3 h4), Nat.le_trans h1 h2, Nat.le_trans h3 h4,
        Nat.le_trans h1 (Nat.le_trans h2 h3), h4⟩
    obtain ⟨groups, hbuild, hgm⟩ := consistentBuild_spec hc actualMask allSites 0 [] (by intro _ h; simp at h) (by
      intro k hk hbit
      have hkp : k < sp.pot.length := by omega
      have hget : allSites[k] = sitesOf sp.e1 sp.e2 sp.e3 sp.bit0 sp.pot[k] := by
        simp [allSites]
      rw [hget]
      have ⟨hm1, hm2⟩ := (hmask_iff k hkp).mp (by simpa using hbit)
      rcases hpk : sp.pot[k] with ⟨a, b, d⟩
      have hrng := hpot_rng k hkp; rw [hpk] at hrng hm1 hm2
      have heq_ab : c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 a) = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 b) := by
        apply (h_chosen_eq_iff a b hrng.1 hrng.2.1 hrng.2.2.1 hrng.2.2.2.1).mp
        simpa [h0, proj17, ZMod.val_natCast, rep546_mod, rep546_of_le hrng.2.1, rep546_of_le hrng.2.2.2.1] using hm1
      have heq_bd : c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 b) = c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 d) := by
        apply (h_chosen_eq_iff b d hrng.2.2.1 hrng.2.2.2.1 hrng.2.2.2.2.1 hrng.2.2.2.2.2).mp
        simpa [h0, proj17, ZMod.val_natCast, rep546_mod, rep546_of_le hrng.2.2.2.1, rep546_of_le hrng.2.2.2.2.2] using hm2
      refine ⟨c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 a), fun v hv => ?_⟩
      have ⟨h1, h2, h3⟩ := (h_sites_prop a b d hrng.1 hrng.2.1 hrng.2.2.1 hrng.2.2.2.1 hrng.2.2.2.2.1 hrng.2.2.2.2.2).2.2.2 v hv
      refine ⟨h1, h2, ?_⟩
      rcases h3 with h | h | h
      · rw [h]
      · rw [h]; exact heq_ab.symm
      · rw [h]; exact (heq_ab.trans heq_bd).symm)
    rw [hbuild]
    apply consistentOmit_spec actualMask groups hgm allSites 0
    intro k hk hbit hmono
    have hkp : k < sp.pot.length := by omega
    have hget : allSites[k] = sitesOf sp.e1 sp.e2 sp.e3 sp.bit0 sp.pot[k] := by simp [allSites]
    rw [hget] at hmono
    obtain ⟨col, hcol⟩ := hmono
    rcases hpk : sp.pot[k] with ⟨a, b, d⟩
    have hrng := hpot_rng k hkp; rw [hpk] at hrng hcol
    have hs := h_sites_prop a b d hrng.1 hrng.2.1 hrng.2.2.1 hrng.2.2.2.1 hrng.2.2.2.2.1 hrng.2.2.2.2.2
    have hca := (hcol _ hs.1).2.2
    have hcb := (hcol _ hs.2.1).2.2
    have hcd := (hcol _ hs.2.2.1).2.2
    apply hbit
    simp only [Nat.zero_add]
    rw [hmask_iff k hkp, hpk]
    have hproj_nat : ∀ r : Nat, r ≤ 273 → h0 (r : ZMod 546) = ColourPresence.encode (c 546) (c (chosen17 sp.e1 sp.e2 sp.e3 sp.bit0 r)) := by
      intro r hr; unfold h0 proj17; rw [ZMod.val_natCast, rep546_mod, rep546_of_le hr]
    rw [hproj_nat a hrng.2.1, hproj_nat b hrng.2.2.2.1, hproj_nat d hrng.2.2.2.2.2, hca, hcb, hcd]
    exact ⟨rfl, rfl⟩
  -- Apply cert_cases17_classify -> actualMask survives with (cidIdx, u, uInv)!
  simp only [checkCase17Classify, Bool.and_eq_true] at hcls_ok
  have hsurv_any := checkMaskRange_sound sp allSites (2 ^ sp.eqIdx) (2 ^ sp.pot.length)
    actualMask hmask_lt hcls_ok.1 heq_bit hmult_bits hcons
  simp only [List.any_eq_true, beq_iff_eq] at hsurv_any
  obtain ⟨⟨sm, cidIdx, u, uInv⟩, hsm_mem, hsm_eq⟩ := hsurv_any
  dsimp only at hsm_eq; subst hsm_eq
  have hmeta_s := of_decide_eq_true (List.all_eq_true.mp hsurv_meta (actualMask, cidIdx, u, uInv) hsm_mem)
  have hcid10 : cidIdx < 10 := hmeta_s.1
  have hsurv_ok := List.all_eq_true.mp hcls_ok.2 (actualMask, cidIdx, u, uInv) hsm_mem
  dsimp only at hsurv_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hsurv_ok
  obtain ⟨huinv_mod, hmatch_q⟩ := hsurv_ok
  have h10len : canon10.length = 10 := by decide
  have hq_some : canon10[cidIdx]? = some canon10[cidIdx]! := list_getElem?_eq_some_getElem! (by omega)
  simp only [hq_some, Bool.and_eq_true, List.all_eq_true, elem_true] at hmatch_q
  obtain ⟨hscaled_sub, hq_sub⟩ := hmatch_q
  -- Define g x := h0 ((uInv : ZMod 546) * x) and apply canon10_excluded!
  have huinv_z : (u : ZMod 546) * (uInv : ZMod 546) = 1 := by
    rw [← Nat.cast_mul]; apply ZMod.val_injective; rw [ZMod.val_natCast, huinv_mod]; decide
  have huinv_z' : (uInv : ZMod 546) * (u : ZMod 546) = 1 := by rw [mul_comm, huinv_z]
  let g : ZMod 546 → Fin 5 := fun x => h0 ((uInv : ZMod 546) * x)
  apply canon10_excluded ⟨cidIdx, hcid10⟩ (g := g)
  · intro x _; dsimp only [g]; rw [mul_neg]; exact h0_symm _
  · intro x y hx hy hxy
    have huinv_ne0 : ∀ v : ZMod 546, v ≠ 0 → (uInv : ZMod 546) * v ≠ 0 := by
      intro v hv h0'
      apply hv
      calc v = 1 * v := (one_mul v).symm
        _ = (u : ZMod 546) * ((uInv : ZMod 546) * v) := by rw [← mul_assoc, huinv_z]
        _ = 0 := by rw [h0', mul_zero]
    have hux : (uInv : ZMod 546) * x ≠ 0 := huinv_ne0 x hx
    have huy : (uInv : ZMod 546) * y ≠ 0 := huinv_ne0 y hy
    have huxy_add : (uInv : ZMod 546) * x + (uInv : ZMod 546) * y = (uInv : ZMod 546) * (x + y) := by ring
    have huxy : (uInv : ZMod 546) * x + (uInv : ZMod 546) * y ≠ 0 := by rw [huxy_add]; exact huinv_ne0 (x + y) hxy
    have hscale_inv : scaleTri546 u (normTri546 ((uInv : ZMod 546) * x).val ((uInv : ZMod 546) * y).val ((uInv : ZMod 546) * (x + y)).val) =
        normTri546 x.val y.val (x + y).val := by
      rw [scaleTri546_zmod]
      have h1 : (u : ZMod 546) * ((uInv : ZMod 546) * x) = x := by rw [← mul_assoc, huinv_z, one_mul]
      have h2 : (u : ZMod 546) * ((uInv : ZMod 546) * y) = y := by rw [← mul_assoc, huinv_z, one_mul]
      have h3 : (u : ZMod 546) * ((uInv : ZMod 546) * (x + y)) = x + y := by rw [← mul_assoc, huinv_z, one_mul]
      rw [h1, h2, h3]
    constructor
    · rintro ⟨hg1, hg2⟩
      have hpot := hmono_in_pot _ _ hux huy huxy hg1 (huxy_add.symm ▸ hg2)
      rw [huxy_add] at hpot
      rw [List.mem_iff_getElem] at hpot
      obtain ⟨i, hi, hiEq⟩ := hpot
      -- Prove bit i is set in actualMask!
      have hbit_i : (actualMask / 2 ^ i) % 2 = 1 := by
        rw [hmask_iff i hi, hiEq]
        rcases hnt : normTri546 ((uInv : ZMod 546) * x).val ((uInv : ZMod 546) * y).val ((uInv : ZMod 546) * (x + y)).val with ⟨p1, p2, p3⟩
        have hperm := sort3_perm (rep546 ((uInv : ZMod 546) * x).val) (rep546 ((uInv : ZMod 546) * y).val) (rep546 ((uInv : ZMod 546) * (x + y)).val)
        have hnt' : sort3 (rep546 ((uInv : ZMod 546) * x).val) (rep546 ((uInv : ZMod 546) * y).val) (rep546 ((uInv : ZMod 546) * (x + y)).val) = (p1, p2, p3) := hnt
        rw [hnt'] at hperm
        have hcol_of : ∀ w, (w = rep546 ((uInv : ZMod 546) * x).val ∨ w = rep546 ((uInv : ZMod 546) * y).val ∨ w = rep546 ((uInv : ZMod 546) * (x + y)).val) →
            h0 (w : ZMod 546) = g x := by
          intro w hw
          have hrep_z : ∀ v : ZMod 546, h0 ((rep546 v.val : Nat) : ZMod 546) = h0 v := by
            intro v; rcases zmod_eq_or_neg_rep546 v with e | e
            · rw [← e]
            · rw [← h0_symm, ← e]
          dsimp only [g] at hg1 hg2 ⊢
          rcases hw with rfl | rfl | rfl
          · exact hrep_z _
          · rw [hrep_z _, ← hg1]
          · rw [hrep_z _, ← hg2, ← hg1]
        have c1 := hcol_of p1 ((hperm.2.2.1 p1).mp (Or.inl rfl))
        have c2 := hcol_of p2 ((hperm.2.2.1 p2).mp (Or.inr (Or.inl rfl)))
        have c3 := hcol_of p3 ((hperm.2.2.1 p3).mp (Or.inr (Or.inr rfl)))
        exact ⟨c1.trans c2.symm, c2.trans c3.symm⟩
      have hsel_mem : normTri546 ((uInv : ZMod 546) * x).val ((uInv : ZMod 546) * y).val ((uInv : ZMod 546) * (x + y)).val ∈
          ((List.range sp.pot.length).filterMap fun j => if (actualMask / 2 ^ j) % 2 = 1 then sp.pot[j]? else none) := by
        rw [List.mem_filterMap]
        exact ⟨i, List.mem_range.mpr hi, by simp [hbit_i, List.getElem?_eq_getElem hi, hiEq]⟩
      rw [← hscale_inv]
      exact hscaled_sub _ (List.mem_map.mpr ⟨_, hsel_mem, rfl⟩)
    · intro hmem_q
      have hin_scaled := hq_sub _ hmem_q
      rw [List.mem_map] at hin_scaled
      obtain ⟨t, ht_sel, ht_sc⟩ := hin_scaled
      rw [List.mem_filterMap] at ht_sel
      obtain ⟨i, hi_rng, hi_if⟩ := ht_sel
      have hi : i < sp.pot.length := List.mem_range.mp hi_rng
      by_cases hbit_i : (actualMask / 2 ^ i) % 2 = 1
      · simp only [hbit_i, ↓reduceIte] at hi_if
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hi_if
        subst hi_if
        have ⟨hm1, hm2⟩ := (hmask_iff i hi).mp hbit_i
        have htri_meta := of_decide_eq_true (List.all_eq_true.mp hpot_meta sp.pot[i] (List.getElem_mem hi))
        have hback : scaleTri546 uInv (scaleTri546 u sp.pot[i]) = sp.pot[i] := by
          rcases hpi : sp.pot[i] with ⟨a, b, d⟩
          rw [hpi] at htri_meta
          dsimp only at htri_meta
          obtain ⟨ha1, hab, hbd, hd273, _⟩ := htri_meta
          have h1 : scaleTri546 u (a, b, d) =
              normTri546 (((u : ZMod 546) * (a : ZMod 546)).val) (((u : ZMod 546) * (b : ZMod 546)).val) (((u : ZMod 546) * (d : ZMod 546)).val) := by
            have := scaleTri546_zmod u (a : ZMod 546) (b : ZMod 546) (d : ZMod 546)
            have hnorm_id : normTri546 (a : ZMod 546).val (b : ZMod 546).val (d : ZMod 546).val = (a, b, d) := by
              unfold normTri546
              rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, rep546_mod, rep546_mod, rep546_mod,
                  rep546_of_le (by omega), rep546_of_le (by omega), rep546_of_le hd273,
                  sort3_eq_of_le hab hbd]
            rwa [hnorm_id] at this
          rw [h1, scaleTri546_zmod]
          have ha_e : (uInv : ZMod 546) * ((u : ZMod 546) * (a : ZMod 546)) = (a : ZMod 546) := by rw [← mul_assoc, huinv_z', one_mul]
          have hb_e : (uInv : ZMod 546) * ((u : ZMod 546) * (b : ZMod 546)) = (b : ZMod 546) := by rw [← mul_assoc, huinv_z', one_mul]
          have hd_e : (uInv : ZMod 546) * ((u : ZMod 546) * (d : ZMod 546)) = (d : ZMod 546) := by rw [← mul_assoc, huinv_z', one_mul]
          rw [ha_e, hb_e, hd_e]
          unfold normTri546
          rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, rep546_mod, rep546_mod, rep546_mod,
              rep546_of_le (by omega), rep546_of_le (by omega), rep546_of_le hd273,
              sort3_eq_of_le hab hbd]
        have hnorm_uinv : normTri546 ((uInv : ZMod 546) * x).val ((uInv : ZMod 546) * y).val ((uInv : ZMod 546) * (x + y)).val = sp.pot[i] := by
          rw [← hback, ht_sc, scaleTri546_zmod]
        have hperm := sort3_perm (rep546 ((uInv : ZMod 546) * x).val) (rep546 ((uInv : ZMod 546) * y).val) (rep546 ((uInv : ZMod 546) * (x + y)).val)
        have hnorm_uinv' : sort3 (rep546 ((uInv : ZMod 546) * x).val) (rep546 ((uInv : ZMod 546) * y).val) (rep546 ((uInv : ZMod 546) * (x + y)).val) = sp.pot[i] := hnorm_uinv
        rw [hnorm_uinv'] at hperm
        have hcol_z : ∀ v : ZMod 546,
            (rep546 v.val = sp.pot[i].1 ∨ rep546 v.val = sp.pot[i].2.1 ∨ rep546 v.val = sp.pot[i].2.2) →
            h0 v = h0 (sp.pot[i].1 : ZMod 546) := by
          intro v hv
          have hrep_z : h0 v = h0 ((rep546 v.val : Nat) : ZMod 546) := by
            rcases zmod_eq_or_neg_rep546 v with e | e
            · conv_lhs => rw [e]
            · conv_lhs => rw [e, h0_symm]
          rw [hrep_z]
          rcases hv with h | h | h
          · rw [h]
          · rw [h, hm1]
          · rw [h, ← hm2, ← hm1]
        have gx := hcol_z ((uInv : ZMod 546) * x) ((hperm.2.2.1 _).mpr (Or.inl rfl))
        have gy := hcol_z ((uInv : ZMod 546) * y) ((hperm.2.2.1 _).mpr (Or.inr (Or.inl rfl)))
        have gxy := hcol_z ((uInv : ZMod 546) * (x + y)) ((hperm.2.2.1 _).mpr (Or.inr (Or.inr rfl)))
        exact ⟨gx.trans gy.symm, gy.trans gxy.symm⟩
      · simp only [hbit_i, ↓reduceIte] at hi_if; cases hi_if

/-! ## Section 4: Top-Level Ramsey-Free Exclusion of `BlueprintS6.no_initial13` -/

private theorem ne_c546_of_sum {c : Nat → Fin 6} (hc : ObstructionClosure546.Proper c)
    {a b s : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : s ≤ 546) (hab : a + b = s)
    (hca : c a = c 546) (hcb : c b = c 546) : c s ≠ c 546 := fun hcs =>
  hc a b ha hb (by omega) ⟨hca.trans hcb.symm, by rw [hab]; exact hcb.trans hcs.symm⟩

private theorem ne_c546_of_diff {c : Nat → Fin 6} (hc : ObstructionClosure546.Proper c)
    {a b s : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (hs : s ≤ 546) (hab : a + b = s)
    (hcb : c b = c 546) (hcs : c s = c 546) : c a ≠ c 546 := fun hca =>
  hc a b ha hb (by omega) ⟨hca.trans hcb.symm, by rw [hab]; exact hcb.trans hcs.symm⟩

/-- **Main Ramsey-free exclusion theorem**: excludes all 13 supports of `.listed .initial13`
from `MixedPairCore.NoFive` (`S(5) ≤ 160`) and `LowEndpoints c` alone — with ZERO dependence
on `RamseyFour60` / `TriangleRamsey 4 62` or `RamseyFive307`. -/
theorem no_initial13_of_noFive (hfive : MixedPairCore.NoFive) {c : ℕ → Fin 6}
    (hc : ObstructionClosure546.Proper c)
    (hlow : ∀ x ∈ ObstructionClosure546.mixedLabels c, x ≠ 182 → c x = c 546) :
    ¬ ObstructionClosure546.InRow c (.listed .initial13) := by
  intro hrow
  have hc' : MixedPairCore.Proper 546 c := hc
  -- Helper: from mixedLabels c = l, unpack hsupp and hlow for the 3 extra endpoints!
  have unpack : ∀ (e1 e2 e3 : Nat) {l : List Nat},
      ObstructionClosure546.mixedLabels c = l →
      (∀ s, s ∈ l → s = 182 ∨ s = e1 ∨ s = e2 ∨ s = e3) →
      e1 ∈ l → e2 ∈ l → e3 ∈ l →
      e1 ≠ 182 → e2 ≠ 182 → e3 ≠ 182 →
      (∀ s, 1 ≤ s → s ≤ 272 → c s ≠ c (546 - s) → s = 182 ∨ s = e1 ∨ s = e2 ∨ s = e3) ∧
      (c e1 = c 546 ∧ c e2 = c 546 ∧ c e3 = c 546) := by
    intro e1 e2 e3 l hl hmem h1 h2 h3 n1 n2 n3
    refine ⟨fun s hs1 hs2 hne => hmem s (hl ▸ ObstructionClosure546.mem_mixedLabels.mpr ⟨hs1, hs2, hne⟩),
      ⟨hlow e1 (hl ▸ h1) n1, hlow e2 (hl ▸ h2) n2, hlow e3 (hl ▸ h3) n3⟩⟩
  simp only [ObstructionClosure546.InRow, ObstructionClosure546.Matches,
    ObstructionClosure546.supports, ObstructionClosure546.extras,
    ObstructionClosure546.support, List.map, List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow.2 with hform | hform | hform | hform | hform | hform | hform | hform | hform | hform | hform | hform | hform
  · -- (13, 130, 234): 130 + 234 = 364 -> bit0 = true (case 0)
    have ⟨hs, h1, h2, h3⟩ := unpack 13 130 234 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨0, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 130 + 234 = 364) h2 h3)
  · -- (26, 130, 195): split on c 182 = c 546 (cases 1, 2)
    have ⟨hs, h1, h2, h3⟩ := unpack 26 130 195 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    by_cases h182 : c 182 = c 546
    · exact case17_excluded ⟨2, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
        (ne_c546_of_diff hc (by decide) (by decide) (by decide) (rfl : 364 + 182 = 546) h182 rfl)
    · exact case17_excluded ⟨1, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩ h182
  · -- (26, 156, 208): 156 + 208 = 364 -> bit0 = true (case 3)
    have ⟨hs, h1, h2, h3⟩ := unpack 26 156 208 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨3, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 156 + 208 = 364) h2 h3)
  · -- (26, 156, 221): 26 + 156 = 182 -> bit0 = false (case 4)
    have ⟨hs, h1, h2, h3⟩ := unpack 26 156 221 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨4, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 26 + 156 = 182) h1 h2)
  · -- (39, 104, 260): 104 + 260 = 364 -> bit0 = true (case 5)
    have ⟨hs, h1, h2, h3⟩ := unpack 39 104 260 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨5, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 104 + 260 = 364) h2 h3)
  · -- (39, 208, 260): split on c 182 = c 546 (cases 6, 7)
    have ⟨hs, h1, h2, h3⟩ := unpack 39 208 260 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    by_cases h182 : c 182 = c 546
    · exact case17_excluded ⟨7, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
        (ne_c546_of_diff hc (by decide) (by decide) (by decide) (rfl : 364 + 182 = 546) h182 rfl)
    · exact case17_excluded ⟨6, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩ h182
  · -- (52, 117, 130): 52 + 130 = 182 -> bit0 = false (case 8)
    have ⟨hs, h1, h2, h3⟩ := unpack 52 117 130 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨8, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 52 + 130 = 182) h1 h3)
  · -- (52, 117, 260): split on c 182 = c 546 (cases 9, 10)
    have ⟨hs, h1, h2, h3⟩ := unpack 52 117 260 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    by_cases h182 : c 182 = c 546
    · exact case17_excluded ⟨10, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
        (ne_c546_of_diff hc (by decide) (by decide) (by decide) (rfl : 364 + 182 = 546) h182 rfl)
    · exact case17_excluded ⟨9, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩ h182
  · -- (52, 130, 234): 130 + 234 = 364 -> bit0 = true (case 11)
    have ⟨hs, h1, h2, h3⟩ := unpack 52 130 234 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨11, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 130 + 234 = 364) h2 h3)
  · -- (52, 195, 208): split on c 182 = c 546 (cases 12, 13)
    have ⟨hs, h1, h2, h3⟩ := unpack 52 195 208 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    by_cases h182 : c 182 = c 546
    · exact case17_excluded ⟨13, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
        (ne_c546_of_diff hc (by decide) (by decide) (by decide) (rfl : 364 + 182 = 546) h182 rfl)
    · exact case17_excluded ⟨12, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩ h182
  · -- (65, 78, 104): 78 + 104 = 182 -> bit0 = false (case 14)
    have ⟨hs, h1, h2, h3⟩ := unpack 65 78 104 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨14, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 78 + 104 = 182) h2 h3)
  · -- (78, 104, 260): 104 + 260 = 364 -> bit0 = true (case 15)
    have ⟨hs, h1, h2, h3⟩ := unpack 78 104 260 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨15, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_sum hc (by decide) (by decide) (by decide) (rfl : 104 + 260 = 364) h2 h3)
  · -- (78, 247, 260): 182 + 78 = 260 -> bit0 = false (case 16)
    have ⟨hs, h1, h2, h3⟩ := unpack 78 247 260 hform (by intro s h; simp at h; tauto) (by simp) (by simp) (by simp) (by decide) (by decide) (by decide)
    exact case17_excluded ⟨16, by decide⟩ hc' hfive hs ⟨h1, h2, h3⟩
      (ne_c546_of_diff hc (by decide) (by decide) (by decide) (rfl : 182 + 78 = 260) h1 h3)

/-- Drop-in replacement matching upstream `ClassicalSchur.BlueprintS6.no_initial13`
definitionally (ignoring both Ramsey hypotheses). -/
theorem no_initial13 : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, ObstructionClosure546.Proper c →
    (∀ x ∈ ObstructionClosure546.mixedLabels c, x ≠ 182 → c x = c 546) →
    ¬ ObstructionClosure546.InRow c (.listed .initial13) := by
  intro hfive _ _ c hc hlow
  exact no_initial13_of_noFive hfive hc hlow

end ClassicalSchur.Initial13Exclusion



