import ClassicalSchur.FiniteFieldDFTCore

/-! The Fourier coefficient killed by a nontrivial shift character. -/
namespace ClassicalSchur.ChargeFrequencySupport
open ClassicalSchur.FiniteFieldDFT

theorem pow_reduce (n : ℕ) : (3 : F) ^ (n % 78) = (3 : F) ^ n := by
  have hr := ClassicalSchur.ChargeSpectrum157.root_order_check.1
  conv_rhs => rw [← Nat.mod_add_div n 78]
  rw [pow_add, pow_mul, hr]
  simp

theorem wave_add (k n s : I) : wave k (n + s) = wave k n * wave k s := by
  unfold wave
  rw [← pow_add, ← pow_reduce, ← pow_reduce (k.val * n.val + k.val * s.val)]
  congr 1
  change (k.val * ((n.val + s.val) % 78)) % 78 =
    (k.val * n.val + k.val * s.val) % 78
  rw [Nat.mul_mod_mod, Nat.mul_add]

/-- Shift invariance annihilates a Fourier coefficient whenever the wave
has a nontrivial multiplier for that shift. -/
theorem shift_invariant_transform_zero (f : I → F) (k shift : I)
    (hperiod : ∀ n, f (n + shift) = f n)
    (hchar : ∀ n, wave k (n + shift) = wave k n * wave k shift)
    (hneq : wave k shift ≠ 1) : transform f k = 0 := by
  let : Fact (Nat.Prime 157) := ⟨by decide⟩
  have hshift : transform f k = transform f k * wave k shift := by
    unfold transform
    calc
      (∑ n : I, f n * wave k n) = ∑ n : I, f (n + shift) * wave k (n + shift) := by
        symm
        exact Equiv.sum_comp (Equiv.addRight shift) (fun n => f n * wave k n)
      _ = ∑ n : I, (f n * wave k n) * wave k shift := by
        apply Finset.sum_congr rfl
        intro n _
        rw [hperiod, hchar]
        ring
      _ = (∑ n : I, f n * wave k n) * wave k shift := by rw [Finset.sum_mul]
  have hprod : transform f k * (1 - wave k shift) = 0 := by linear_combination hshift
  rcases mul_eq_zero.mp hprod with h | h
  · exact h
  · exfalso
    apply hneq
    exact (sub_eq_zero.mp h).symm

/-- The 26-shift acts nontrivially at frequencies not divisible by three. -/
theorem shift26_nontrivial (k : I) (hk : k.val % 3 ≠ 0) :
    wave k ⟨26, by decide⟩ ≠ 1 := by
  intro h
  have hpow : (3 : F) ^ ((k.val * 26) % 78) = 1 := by
    rw [pow_reduce]
    exact h
  have hm : (k.val * 26) % 78 = 0 :=
    (ClassicalSchur.ChargeSpectrum157.root_order_check.2 _
      (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))).1 hpow
  omega

/-- A 26-periodic signal has zero Fourier coefficients at frequencies not
divisible by three. -/
theorem period26_transform_zero (f : I → F)
    (hperiod : ∀ n, f (n + ⟨26, by decide⟩) = f n)
    (k : I) (hk : k.val % 3 ≠ 0) : transform f k = 0 :=
  shift_invariant_transform_zero f k ⟨26, by decide⟩ hperiod
    (fun n => wave_add k n ⟨26, by decide⟩) (shift26_nontrivial k hk)
end ClassicalSchur.ChargeFrequencySupport
