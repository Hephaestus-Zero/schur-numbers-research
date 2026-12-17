/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.MaskVolume
import ClassicalSchur.ClashSites

/-!
# Bitmask certificates for anchors and clashes

Singleton sites are found by clearing all bits present in another colour's
mask. A clash uses one shared singleton and a second site where the first
family has the same singleton while the second family excludes that colour.
-/

namespace ClassicalSchur.IndependentSites

private def eraseBits (p q : ℕ) : ℕ :=
  p ^^^ (p &&& q)

private theorem testBit_eraseBits (p q i : ℕ) :
    (eraseBits p q).testBit i = true ↔ p.testBit i = true ∧ ¬ q.testBit i = true := by
  rw [eraseBits, Nat.testBit_xor, Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> decide

private def intervalMask (N : ℕ) : ℕ :=
  ((2 ^ N) - 1) <<< 1

private theorem testBit_intervalMask (N i : ℕ) :
    (intervalMask N).testBit i = true ↔ i ∈ Finset.Icc 1 N := by
  simp only [intervalMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, Finset.mem_Icc]
  omega

private def colourExcept (m : Fin 6 → ℕ) (c d : Fin 6) : ℕ :=
  if d = c then 0 else m d

private theorem testBit_colourExcept (m : Fin 6 → ℕ) (c d : Fin 6) (i : ℕ) :
    (colourExcept m c d).testBit i = true ↔ d ≠ c ∧ (m d).testBit i = true := by
  by_cases h : d = c <;> simp [colourExcept, h]

private def otherMask (m : Fin 6 → ℕ) (c : Fin 6) : ℕ :=
  colourExcept m c 0 ||| colourExcept m c 1 ||| colourExcept m c 2 |||
    colourExcept m c 3 ||| colourExcept m c 4 ||| colourExcept m c 5

private theorem testBit_otherMask (m : Fin 6 → ℕ) (c : Fin 6) (i : ℕ) :
    (otherMask m c).testBit i = true ↔ ∃ d : Fin 6, d ≠ c ∧ (m d).testBit i = true := by
  simp only [otherMask, Nat.testBit_or, Bool.or_eq_true, testBit_colourExcept, or_assoc]
  constructor
  · rintro (h | h | h | h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
  · rintro ⟨d, hd⟩
    fin_cases d <;> tauto

/-- The singleton positions of colour `c` in the interval `[1, N]`. -/
def fixedMask (m : Fin 6 → ℕ) (c : Fin 6) (N : ℕ) : ℕ :=
  eraseBits (m c &&& intervalMask N) (otherMask m c)

private theorem maskLists_eq_singleton (m : Fin 6 → ℕ) (c : Fin 6) (i : ℕ) :
    maskLists m i = {c} ↔ (m c).testBit i = true ∧
      ¬ ∃ d : Fin 6, d ≠ c ∧ (m d).testBit i = true := by
  constructor
  · intro h
    have hc : c ∈ maskLists m i := by rw [h]; simp
    refine ⟨by simpa [maskLists] using hc, ?_⟩
    rintro ⟨d, hdc, hd⟩
    have hmem : d ∈ maskLists m i := by simp [maskLists, hd]
    exact hdc (by simpa [h] using hmem)
  · rintro ⟨hc, hrest⟩
    ext d
    simp only [maskLists, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hd => by by_contra hdc; exact hrest ⟨d, hdc, hd⟩, fun hd => hd.symm ▸ hc⟩

private theorem testBit_fixedMask (m : Fin 6 → ℕ) (c : Fin 6) (N i : ℕ) :
    (fixedMask m c N).testBit i = true ↔
      i ∈ Finset.Icc 1 N ∧ maskLists m i = {c} := by
  simp only [fixedMask, testBit_eraseBits, Nat.testBit_and, Bool.and_eq_true,
    testBit_intervalMask, testBit_otherMask, maskLists_eq_singleton]
  tauto

private def clashForColour (m r : Fin 6 → ℕ) (N : ℕ) (c : Fin 6) : Bool :=
  let fm := fixedMask m c N
  (fm &&& fixedMask r c N != 0) && (eraseBits fm (r c) != 0)

/-- Search for a clash witnessed by one of the six colours. -/
def clashes (m r : Fin 6 → ℕ) (N : ℕ) : Bool :=
  clashForColour m r N 0 || clashForColour m r N 1 || clashForColour m r N 2 ||
    clashForColour m r N 3 || clashForColour m r N 4 || clashForColour m r N 5

private theorem clashForColour_sound {m r : Fin 6 → ℕ} {N : ℕ} {c : Fin 6}
    (h : clashForColour m r N c = true) : Clash N (maskLists m) (maskLists r) := by
  have h' : fixedMask m c N &&& fixedMask r c N ≠ 0 ∧
      eraseBits (fixedMask m c N) (r c) ≠ 0 := by
    simpa [clashForColour] using h
  obtain ⟨a, ha⟩ := Nat.exists_testBit_of_ne_zero h'.1
  obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h'.2
  have ha' : (fixedMask m c N).testBit a = true ∧ (fixedMask r c N).testBit a = true := by
    simpa only [Nat.testBit_and, Bool.and_eq_true] using ha
  obtain ⟨haN, hma⟩ := (testBit_fixedMask m c N a).mp ha'.1
  obtain ⟨_, hra⟩ := (testBit_fixedMask r c N a).mp ha'.2
  obtain ⟨hb', hrb⟩ := (testBit_eraseBits _ _ b).mp hb
  obtain ⟨hbN, hmb⟩ := (testBit_fixedMask m c N b).mp hb'
  exact ⟨a, haN, b, hbN, c, c, hma, hmb, hra, fun hmem => hrb (by
    simpa [maskLists] using hmem)⟩

/-- A successful bitmask clash gives two separating sites in the list families. -/
theorem clashes_sound {m r : Fin 6 → ℕ} {N : ℕ} (h : clashes m r N = true) :
    Clash N (maskLists m) (maskLists r) := by
  simp only [clashes, Bool.or_eq_true, or_assoc] at h
  rcases h with h | h | h | h | h | h <;> exact clashForColour_sound h

/-- A nonempty singleton mask for each colour supplies all the anchors. -/
theorem fixed_anchors {m : Fin 6 → ℕ} {N : ℕ} (h : ∀ c, fixedMask m c N ≠ 0) :
    Anchored N (maskLists m) := by
  intro c
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero (h c)
  obtain ⟨hiN, hlist⟩ := (testBit_fixedMask m c N i).mp hi
  exact ⟨i, hiN, hlist⟩

end ClassicalSchur.IndependentSites
