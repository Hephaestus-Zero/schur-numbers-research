import ClassicalSchur.FiniteFieldDFTDecomposition
import ClassicalSchur.ChargeBooleanPeriod

/-! Boolean Fourier support implies a 26- or 3-periodic word. -/
namespace ClassicalSchur.FiniteFieldDFT

theorem support_boolean_periodic (f : I → F)
    (hs : ∀ k : I, transform f k ≠ 0 → k.val % 3 = 0 ∨ k.val = 26 ∨ k.val = 52)
    (hb : ∀ n : I, f n = 0 ∨ f n = 1) :
    (∀ n : ℕ, f ⟨(n + 26) % 78, by omega⟩ = f ⟨n % 78, by omega⟩) ∨
    (∀ n : ℕ, f ⟨(n + 3) % 78, by omega⟩ = f ⟨n % 78, by omega⟩) := by
  apply ClassicalSchur.ChargeBooleanPeriod.boolean_decomposition_periodic
    (fun n => f ⟨n % 78, by omega⟩) (part26 f) (part3 f)
  · intro n
    have h := support_decomposition f hs ⟨n % 78, by omega⟩
    simpa only [Nat.mod_mod_of_dvd _ (by decide : 26 ∣ 78),
      Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 78)] using h
  · intro n
    exact hb _
end ClassicalSchur.FiniteFieldDFT
