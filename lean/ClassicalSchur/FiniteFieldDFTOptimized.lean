import ClassicalSchur.FiniteFieldDFTOffsets
namespace ClassicalSchur.FiniteFieldDFT

theorem exponent_mod_identity (k i j : I) :
   (k.val * i.val + ((78 - k.val) % 78) * j.val) % 78 =
     (k.val * ((i.val + 78 - j.val) % 78)) % 78 := by
  have hj : j.val ≤ i.val + 78 := by omega
  have hk : k.val ≤ 78 := by omega
  apply (ZMod.natCast_eq_natCast_iff _ _ 78).mp
  simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_sub hj]
  have hz : ((78 : ℕ) : ZMod 78) = 0 := ZMod.natCast_self 78
  rw [hz]
  simp only [zero_sub, add_zero]
  ring

theorem wave_product (k i j : I) : wave k i * inverseWave k j =
    (3 : F) ^ ((k.val * ((i.val + 78 - j.val) % 78)) % 78) := by
  unfold wave inverseWave
  rw [← pow_add, pow_eq_pow_mod _ ClassicalSchur.ChargeSpectrum157.root_order_check.1,
    exponent_mod_identity]

theorem orthogonal_fast : Orthogonal := by
  intro i j
  simp_rw [wave_product]
  let d : I := ⟨(i.val + 78 - j.val) % 78, Nat.mod_lt _ (by decide)⟩
  have hd : d.val = 0 ↔ i = j := by
    dsimp [d]
    constructor
    · intro h
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega
    · intro h
      subst j
      simp
  simpa only [d, hd] using geometric_offsets d

/-- Fourier inversion over the field of order 157. -/
theorem inversion_fast (f : I → F) (j : I) :
    (78 : F)⁻¹ * (∑ k : I, transform f k * inverseWave k j) = f j := by
  rw [scaled_inversion orthogonal_fast]
  letI : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  have h : (78 : F) ≠ 0 := by decide
  have hinv : (78 : F)⁻¹ * 78 = 1 := inv_mul_cancel₀ h
  calc
    (78 : F)⁻¹ * (78 * f j) = ((78 : F)⁻¹ * 78) * f j := by ring
    _ = f j := by rw [hinv, one_mul]
end ClassicalSchur.FiniteFieldDFT
