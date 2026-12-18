import ClassicalSchur.TranslationChargeMasks
import Mathlib.Data.ZMod.Basic

/-! Finite-field spectrum of the second 78-cycle mark set. -/
namespace ClassicalSchur.ChargeSpectrum157
open ClassicalSchur.TranslationChargeMasks

def spectrum (k : ℕ) : ZMod 157 :=
  ∑ i ∈ mask1, (3 : ZMod 157) ^ (i * k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem root_order_check : (3 : ZMod 157) ^ 78 = 1 ∧
    ∀ k ∈ Finset.range 78, (3 : ZMod 157) ^ k = 1 ↔ k = 0 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spectrum_zero_indices : ∀ k ∈ Finset.range 78,
    spectrum k = 0 ↔ k = 26 ∨ k = 52 := by
  decide

end ClassicalSchur.ChargeSpectrum157
