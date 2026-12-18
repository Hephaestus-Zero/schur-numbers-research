/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.PropagationCertificate
import ClassicalSchur.FiveWitness

/-! Connect checked propagation leaves to the complementary-pair obstruction. -/
namespace ClassicalSchur.PropagationCertificate

theorem witness_forcesGap {w : ℕ → Fin 6} (h : WitnessResult w) :
    ∃ t c, 0 < t ∧ t < 546 ∧
      FiveWitness.ForcesGap 546 t w c (fun x => ¬ 13 ∣ x) := by
  obtain ⟨t, c, ht, htM, hc, hw⟩ := h
  let colour : Fin 6 := ⟨c, hc⟩
  refine ⟨t, colour, ht, htM, ?_⟩
  intro d hd
  have hd' : d.val ≠ c := fun he => hd (Fin.ext he)
  obtain ⟨x, y, hy, hyx, hx, _, _, _, hnx, _, _, hgap, hwx, hwm, hwy⟩ := hw d hd'
  refine ⟨x, y, hy, hyx, hx, hgap, ?_, hwx, hwm, hwy⟩
  intro hdiv
  exact hnx (Nat.mod_eq_zero_of_dvd hdiv)

theorem witness_not_extension {w v : ℕ → Fin 6} (h : WitnessResult w)
    (ha : ∀ i, 0 < i → i < 546 → v i = w i) : ¬ SchurColoring 546 v := by
  obtain ⟨t, c, ht, htM, hf⟩ := witness_forcesGap h
  exact hf.not_extension ht htM ha

/-- Checked branch traces rule out any extension of an agreeing prefix. -/
theorem six_branch_not_extension {site : Nat} {ps : Pins} {w v : ℕ → Fin 6}
    (bs : Fin 6 → Branch) (hc : SchurColoring 545 w) (ha : Agrees w ps)
    (hb : ∀ d, ValidBranch 545 ((site,d) :: ps) (bs d))
    (hag : ∀ i, 0 < i → i < 546 → v i = w i) : ¬ SchurColoring 546 v :=
  witness_not_extension (six_branch_sound bs hc ha hb) hag

end ClassicalSchur.PropagationCertificate
