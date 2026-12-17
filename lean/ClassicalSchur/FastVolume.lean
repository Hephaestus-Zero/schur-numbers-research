/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.MaskVolume

/-!
# Bit-parallel volume of six colour masks

Threshold masks count how many colours are allowed at every site in parallel.
When all list sizes are between one and three, only the counts of sizes two
and three contribute to the product. Other inputs use the direct product.
-/

namespace ClassicalSchur.IndependentSites

open Finset
open scoped BigOperators

private structure ThresholdMasks where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

private def ThresholdMasks.push (s : ThresholdMasks) (x : ℕ) : ThresholdMasks :=
  ⟨s.one ||| x, s.two ||| (s.one &&& x),
    s.three ||| (s.two &&& x), s.four ||| (s.three &&& x)⟩

private def thresholds (m : Fin 6 → ℕ) : ThresholdMasks :=
  ((((((⟨0, 0, 0, 0⟩ : ThresholdMasks).push (m 0)).push (m 1)).push (m 2)).push
    (m 3)).push (m 4)).push (m 5)

private def optionsAt (m : Fin 6 → ℕ) (i : ℕ) : ℕ :=
  ((m 0).testBit i).toNat + ((m 1).testBit i).toNat + ((m 2).testBit i).toNat +
    ((m 3).testBit i).toNat + ((m 4).testBit i).toNat + ((m 5).testBit i).toNat

private def ThresholdMasks.Valid (s : ThresholdMasks) (i k : ℕ) : Prop :=
  s.one.testBit i = decide (1 ≤ k) ∧ s.two.testBit i = decide (2 ≤ k) ∧
    s.three.testBit i = decide (3 ≤ k) ∧ s.four.testBit i = decide (4 ≤ k)

private theorem ThresholdMasks.Valid.push {s : ThresholdMasks} {i k : ℕ}
    (h : s.Valid i k) (x : ℕ) : (s.push x).Valid i (k + (x.testBit i).toNat) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  cases hb : x.testBit i
  · simp [ThresholdMasks.Valid, ThresholdMasks.push, hb, h₁, h₂, h₃, h₄]
  · simp only [ThresholdMasks.Valid, ThresholdMasks.push, Nat.testBit_or, Nat.testBit_and,
      hb, h₁, h₂, h₃, h₄, Bool.toNat_true, Bool.or_true, Bool.and_true, ← Bool.decide_or]
    have hstep (j : ℕ) : (j + 2 ≤ k ∨ j + 1 ≤ k) ↔ j + 2 ≤ k + 1 := by omega
    exact ⟨by simp, by simp only [hstep 0], by simp only [hstep 1], by simp only [hstep 2]⟩

private theorem thresholds_valid (m : Fin 6 → ℕ) (i : ℕ) :
    (thresholds m).Valid i (optionsAt m i) := by
  have h : (⟨0, 0, 0, 0⟩ : ThresholdMasks).Valid i 0 := by
    simp [ThresholdMasks.Valid]
  simpa only [thresholds, optionsAt, Nat.zero_add] using
    (((((h.push (m 0)).push (m 1)).push (m 2)).push (m 3)).push (m 4)).push (m 5)

private def active (n : ℕ) : ℕ :=
  (2 ^ n - 1) <<< 1

private theorem testBit_active (n i : ℕ) :
    (active n).testBit i = true ↔ i ∈ Icc 1 n := by
  simp only [active, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, mem_Icc]
  omega

private theorem active_lt (n : ℕ) : active n < 2 ^ (n + 1) := by
  simp only [active, Nat.shiftLeft_eq, pow_succ]
  have hp : 0 < 2 ^ n := by positivity
  omega

private def bitsBelow (n x : ℕ) : Finset ℕ :=
  (range n).filter fun i => x.testBit i = true

private theorem card_bitsBelow_bit (n : ℕ) (b : Bool) (x : ℕ) :
    (bitsBelow (n + 1) (Nat.bit b x)).card = b.toNat + (bitsBelow n x).card := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have heq : bitsBelow (n + 1) (Nat.bit b x) =
      (if b then {0} else ∅) ∪ (bitsBelow n x).map e := by
    ext i
    cases i with
    | zero =>
        have hz : 0 ∈ bitsBelow (n + 1) (Nat.bit b x) ↔ b = true := by
          simp only [bitsBelow, mem_filter, mem_range, Nat.zero_lt_succ, true_and,
            Nat.testBit_bit_zero]
        rw [hz]
        cases b <;> simp [e, mem_map]
    | succ i =>
        have hi : i.succ ∈ bitsBelow (n + 1) (Nat.bit b x) ↔ i ∈ bitsBelow n x := by
          simp only [bitsBelow, mem_filter, mem_range, Nat.succ_lt_succ_iff, Nat.testBit_bit_succ]
        rw [hi]
        cases b <;> simp [e]
  have hd : Disjoint (if b then {0} else ∅) ((bitsBelow n x).map e) := by
    cases b <;> simp [e, mem_map]
  rw [heq, card_union_of_disjoint hd, card_map]
  cases b <;> simp

private theorem clear_bit_true (x : ℕ) :
    Nat.bit true x &&& (Nat.bit true x - 1) = Nat.bit false x := by
  rw [show Nat.bit true x - 1 = Nat.bit false x by simp [Nat.bit_val],
    Nat.land_bit, Nat.and_self]
  rfl

private theorem clear_bit_false (x : ℕ) (hx : x ≠ 0) :
    Nat.bit false x &&& (Nat.bit false x - 1) = Nat.bit false (x &&& (x - 1)) := by
  rw [show Nat.bit false x - 1 = Nat.bit true (x - 1) by simp [Nat.bit_val]; omega,
    Nat.land_bit]
  rfl

private theorem card_clear_bit {n x : ℕ} (hx : x < 2 ^ n) (hnz : x ≠ 0) :
    (bitsBelow n x).card = 1 + (bitsBelow n (x &&& (x - 1))).card := by
  induction n generalizing x with
  | zero => simp at hx; omega
  | succ n ih =>
      obtain ⟨b, y, rfl⟩ : ∃ b y, Nat.bit b y = x :=
        ⟨_, _, Nat.bit_testBit_zero_shiftRight_one x⟩
      have hy : y < 2 ^ n := by
        rw [Nat.bit_val, Nat.pow_succ] at hx
        omega
      cases b with
      | false =>
          have hynz : y ≠ 0 := fun h => hnz (h.symm ▸ rfl)
          simpa only [clear_bit_false y hynz, card_bitsBelow_bit, Bool.toNat_false, Nat.zero_add]
            using ih hy hynz
      | true =>
          simp only [clear_bit_true, card_bitsBelow_bit, Bool.toNat_true, Bool.toNat_false,
            Nat.zero_add]

/-- Count set bits by clearing the lowest one. The fuel bounds the number
of set bits, and computation stops as soon as the remaining mask is zero. -/
private def sparsePop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else 1 + sparsePop fuel (x &&& (x - 1))

private theorem sparsePop_eq_card {fuel n x : ℕ} (hx : x < 2 ^ n)
    (hcount : (bitsBelow n x).card ≤ fuel) :
    sparsePop fuel x = (bitsBelow n x).card := by
  induction fuel generalizing x with
  | zero => exact (Nat.eq_zero_of_le_zero hcount).symm
  | succ fuel ih =>
      by_cases hzero : x = 0
      · subst x
        simp [sparsePop, bitsBelow]
      · have hcard := card_clear_bit hx hzero
        have hy : x &&& (x - 1) < 2 ^ n := Nat.and_le_left.trans_lt hx
        rw [sparsePop, ite_eq_right hzero, ih hy (by omega), ← hcard]

private theorem sparsePop_active (n x : ℕ) :
    sparsePop (n + 1) (active n &&& x) =
      ((Icc 1 n).filter fun i => x.testBit i = true).card := by
  have hcount : (bitsBelow (n + 1) (active n &&& x)).card ≤ n + 1 :=
    (card_filter_le _ _).trans_eq (card_range _)
  rw [sparsePop_eq_card (Nat.and_le_left.trans_lt (active_lt n)) hcount, bitsBelow]
  congr 1
  ext i
  simp only [mem_filter, mem_range, Nat.testBit_and, Bool.and_eq_true, testBit_active]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (mem_Icc.mp h.1).2, h⟩⟩

private theorem maskLists_card_optionsAt (m : Fin 6 → ℕ) (i : ℕ) :
    (maskLists m i).card = optionsAt m i := by
  have toNat (b : Bool) : (if b = true then (1 : ℕ) else 0) = b.toNat := by
    cases b <;> rfl
  simp only [maskLists, card_filter, toNat, Fin.sum_univ_six, optionsAt]

/-- Count the product from the numbers of binary and ternary sites whenever
all lists have one to three options. Fall back to the direct product otherwise. -/
def fastVolume (m : Fin 6 → ℕ) (n : ℕ) : ℕ :=
  let s := thresholds m
  let w := active n
  if w &&& s.one = w ∧ w &&& s.four = 0 then
    2 ^ sparsePop (n + 1) (w &&& (s.two ^^^ s.three)) *
      3 ^ sparsePop (n + 1) (w &&& s.three)
  else maskVolume m n

/-- The faster count gives the same product as the direct computation. -/
theorem fastVolume_eq (m : Fin 6 → ℕ) (n : ℕ) : fastVolume m n = maskVolume m n := by
  let s := thresholds m
  let w := active n
  change (if w &&& s.one = w ∧ w &&& s.four = 0 then
    2 ^ sparsePop (n + 1) (w &&& (s.two ^^^ s.three)) *
      3 ^ sparsePop (n + 1) (w &&& s.three) else maskVolume m n) = maskVolume m n
  split
  next h =>
    have valid (i) : s.Valid i (optionsAt m i) := thresholds_valid m i
    have bounds (i) (hi : i ∈ Icc 1 n) : 1 ≤ optionsAt m i ∧ optionsAt m i < 4 := by
      have hw : w.testBit i = true := (testBit_active n i).mpr hi
      have hone := congrArg (fun x : ℕ => x.testBit i) h.1
      have hfour := congrArg (fun x : ℕ => x.testBit i) h.2
      constructor
      · simpa [(valid i).1, hw] using hone
      · simpa [(valid i).2.2.2, hw] using hfour
    have htwo (i : ℕ) : (s.two ^^^ s.three).testBit i = true ↔ optionsAt m i = 2 := by
      rw [Nat.testBit_xor, (valid i).2.1, (valid i).2.2.1]
      by_cases h₂ : 2 ≤ optionsAt m i <;> by_cases h₃ : 3 ≤ optionsAt m i <;>
        simp [h₂, h₃] <;> omega
    have hthree (i : ℕ) (hi : i ∈ Icc 1 n) :
        s.three.testBit i = true ↔ optionsAt m i = 3 := by
      rw [(valid i).2.2.1, decide_eq_true_eq]
      have := (bounds i hi).2
      omega
    have hfilter :
        (Icc 1 n).filter (fun i => s.three.testBit i = true) =
          (Icc 1 n).filter (fun i => optionsAt m i = 3) :=
      filter_congr hthree
    simp only [w, sparsePop_active, htwo, hfilter, ← maskVolume_eq m n, maskLists_card_optionsAt]
    symm
    calc
      _ = ∏ i ∈ Icc 1 n, ((if optionsAt m i = 2 then 2 else 1) *
          (if optionsAt m i = 3 then 3 else 1)) := by
        apply prod_congr rfl
        intro i hi
        have hb := bounds i hi
        have hc : optionsAt m i = 1 ∨ optionsAt m i = 2 ∨ optionsAt m i = 3 := by omega
        rcases hc with hc | hc | hc <;> simp [hc]
      _ = _ := by
        simp only [prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const]
  next => rfl

end ClassicalSchur.IndependentSites
