import ClassicalSchur.ChargeSpectrum157

/-! Finite-field Fourier inversion under explicit orthogonality. -/
namespace ClassicalSchur.FiniteFieldDFT

abbrev F := ZMod 157
abbrev I := Fin 78

def wave (k n : I) : F := 3 ^ (k.val * n.val)
def inverseWave (k n : I) : F := 3 ^ (((78 - k.val) % 78) * n.val)
def transform (f : I → F) (k : I) : F := ∑ n : I, f n * wave k n

def Orthogonal : Prop := ∀ i j : I,
  (∑ k : I, wave k i * inverseWave k j) = if i = j then 78 else 0

theorem scaled_inversion (h : Orthogonal) (f : I → F) (j : I) :
    (∑ k : I, transform f k * inverseWave k j) = 78 * f j := by
  unfold Orthogonal at h
  unfold transform
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, h]
  simp
  ring

end ClassicalSchur.FiniteFieldDFT
