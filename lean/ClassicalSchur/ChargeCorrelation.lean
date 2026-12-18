import ClassicalSchur.ChargeFrequencySupport

/-! Fourier transform of cyclic correlation over the 78-cycle. -/
namespace ClassicalSchur.ChargeCorrelation
open ClassicalSchur.FiniteFieldDFT ClassicalSchur.ChargeFrequencySupport

def correlation (f p : I → F) (s : I) : F := ∑ n : I, f n * p (n + s)

theorem translated_transform (p : I → F) (k n : I) :
    (∑ s : I, p (n + s) * wave k s) = wave k (-n) * transform p k := by
  calc
    (∑ s : I, p (n+s) * wave k s) =
        ∑ y : I, p y * wave k (y + -n) := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (Equiv.sum_comp (Equiv.addLeft n) (fun y => p y * wave k (y + -n)))
    _ = wave k (-n) * transform p k := by
      unfold transform
      simp_rw [wave_add]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      ring

theorem transform_correlation (f p : I → F) (k : I) :
    transform (correlation f p) k =
      transform p k * (∑ n : I, f n * wave k (-n)) := by
  calc
    transform (correlation f p) k =
        ∑ n : I, f n * (∑ s : I, p (n+s) * wave k s) := by
      unfold transform correlation
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    _ = transform p k * (∑ n : I, f n * wave k (-n)) := by
      simp_rw [translated_transform]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      ring

theorem wave_comm (k n : I) : wave k n = wave n k := by
  simp [wave, Nat.mul_comm]

theorem wave_neg (k n : I) : wave k (-n) = wave (-k) n := by
  have h1 : wave k (-n) * wave k n = 1 := by
    rw [← wave_add]
    simp [wave]
  have h2 : wave (-k) n * wave k n = 1 := by
    rw [wave_comm (-k) n, wave_comm k n, ← wave_add]
    simp [wave]
  calc
    wave k (-n) = wave k (-n) * 1 := by simp
    _ = wave k (-n) * (wave (-k) n * wave k n) := by rw [h2]
    _ = wave (-k) n * (wave k (-n) * wave k n) := by ring
    _ = wave (-k) n := by rw [h1]; simp

/-- The transform of the correlation is the product of the mask transform
and the input transform at the negative frequency. -/
theorem transform_correlation_factor (f p : I → F) (k : I) :
    transform (correlation f p) k = transform p k * transform f (-k) := by
  have hsum : (∑ n : I, f n * wave k (-n)) = transform f (-k) := by
    unfold transform
    apply Finset.sum_congr rfl
    intro n _
    rw [wave_neg]
  rw [transform_correlation, hsum]

/-- Frequencies outside the three-divisible modes and the two exceptional
mask zeros. -/
def outside (k : I) : Prop := k.val % 3 ≠ 0 ∧ k.val ≠ 26 ∧ k.val ≠ 52

/-- Indicator of the second 42-mark mask. -/
def maskIndicator (n : I) : F :=
  if n.val ∈ ClassicalSchur.TranslationChargeMasks.mask1 then 1 else 0

theorem transform_maskIndicator (k : I) :
    transform maskIndicator k = ClassicalSchur.ChargeSpectrum157.spectrum k.val := by
  unfold transform maskIndicator wave ClassicalSchur.ChargeSpectrum157.spectrum
  simp only [ite_mul, one_mul, zero_mul]
  simp_rw [Nat.mul_comm k.val]
  change (∑ n : I, (fun i : ℕ => if i ∈ ClassicalSchur.TranslationChargeMasks.mask1
      then (3 : F) ^ (i * k.val) else 0) n.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ∈ ClassicalSchur.TranslationChargeMasks.mask1
      then (3 : F) ^ (i * k.val) else 0) 78]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.range 78).filter
      (fun i => i ∈ ClassicalSchur.TranslationChargeMasks.mask1) =
      ClassicalSchur.TranslationChargeMasks.mask1 := by
    have hsub : ClassicalSchur.TranslationChargeMasks.mask1 ⊆ Finset.range 78 := by decide
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  rw [hfilter]

theorem maskIndicator_nonzero (k : I) (hk : outside k) :
    transform maskIndicator k ≠ 0 := by
  rw [transform_maskIndicator]
  intro hzero
  have h := (ClassicalSchur.ChargeSpectrum157.spectrum_zero_indices k.val
    (Finset.mem_range.mpr k.isLt)).1 hzero
  rcases h with h | h
  · exact hk.2.1 h
  · exact hk.2.2 h

theorem outside_neg : ∀ k : I, outside k → outside (-k) := by
  unfold outside
  decide

/-- If the correlation is 26-periodic and the mask transform has no zeros
outside the stated modes, the input transform vanishes outside those modes. -/
theorem transform_support_of_periodic_correlation (f p : I → F)
    (hperiod : ∀ n, correlation f p (n + ⟨26, by decide⟩) = correlation f p n)
    (hmask : ∀ k, outside k → transform p k ≠ 0)
    (k : I) (hk : outside k) : transform f k = 0 := by
  let : Fact (Nat.Prime 157) := ⟨by decide⟩
  have hn := outside_neg k hk
  have hz := period26_transform_zero (correlation f p) hperiod (-k) hn.1
  rw [transform_correlation_factor] at hz
  have hf := (mul_eq_zero.mp hz).resolve_left (hmask (-k) hn)
  simpa using hf

/-- The checked second mask supplies the required spectral nonvanishing. -/
theorem mask_periodic_support (f : I → F)
    (hperiod : ∀ n, correlation f maskIndicator (n + ⟨26, by decide⟩) =
      correlation f maskIndicator n)
    (k : I) (hk : outside k) : transform f k = 0 :=
  transform_support_of_periodic_correlation f maskIndicator hperiod
    maskIndicator_nonzero k hk
end ClassicalSchur.ChargeCorrelation
