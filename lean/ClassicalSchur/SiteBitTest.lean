/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.IndependentSites

/-!
# Bitmask certificates for independent sites

For each positive occupied position `a`, shifting its colour's mask by `a`
detects whether another occupied position `b` has an occupied sum `a + b`.
-/

namespace ClassicalSchur.IndependentSites

/-- For every occupied bit at a positive position up to `n`, require that
shifting the mask by that position produces no overlap. -/
def sumFreeBits (m : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
      (if m.testBit (n + 1) then (m &&& (m <<< (n + 1))) == 0 else true) &&
        sumFreeBits m n

private theorem and_shift_eq_zero {m n a : ℕ} (h : sumFreeBits m n = true)
    (ha : 0 < a) (han : a ≤ n) (hbit : m.testBit a = true) :
    m &&& (m <<< a) = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [sumFreeBits, Bool.and_eq_true] at h
      rcases Nat.lt_or_eq_of_le han with hlt | rfl
      · exact ih h.2 (by omega)
      · simpa [hbit] using h.1

/-- If the masks contain all allowed sites and pass the shift test, each
in-range Schur triple has an empty intersection of allowed colours. -/
theorem bit_test {k N : ℕ} (L : ℕ → Finset (Fin k)) (m : Fin k → ℕ)
    (hsub : ∀ i ∈ Finset.Icc 1 N, ∀ c ∈ L i, (m c).testBit i = true)
    (h : ∀ c, sumFreeBits (m c) N = true) : TripleTest N L := by
  intro a b ha hb hab c hca hcb hcz
  have hba := hsub a (Finset.mem_Icc.mpr ⟨ha, by omega⟩) c hca
  have hbb := hsub b (Finset.mem_Icc.mpr ⟨hb, by omega⟩) c hcb
  have hbz := hsub (a + b) (Finset.mem_Icc.mpr ⟨by omega, hab⟩) c hcz
  have hz := and_shift_eq_zero (h c) ha (by omega) hba
  have hbits := congrArg (fun mask : ℕ => mask.testBit (a + b)) hz
  have hle : a ≤ a + b := by omega
  have hsubIndex : a + b - a = b := by omega
  simp [Nat.testBit_and, Nat.testBit_shiftLeft, hle, hsubIndex, hbb, hbz] at hbits

end ClassicalSchur.IndependentSites
