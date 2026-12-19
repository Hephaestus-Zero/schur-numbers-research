/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.PairCert545
import ClassicalSchur.UnitImages545

/-! # Five lost fixed sites in each of three source colours

Only the comparison colouring must be proper. The same pattern and
normalization work for every comparison and every relabelling.
-/

namespace ClassicalSchur.Locked545

/-- Every completion of one of the 23 patterns incurs at least five losses
on fixed sites of each of at least three colours when compared to a proper
colouring through 546, under any permutation of the source labels. -/
theorem three_source_colours_lose_five {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) :
    3 ≤ (changedSourceLabelsAtLeast K 5 (π ∘ w) v).card :=
  (all_pair_rows_five hk).count hk hw hv π

/-- For a tracked word, choose its pattern before the comparison.
This also applies to every proper unit image of a tracked word. -/
theorem InPatterns.three_source_colours_lose_five {w : ℕ → Fin 6} (hw : InPatterns w) :
    ∃ K ∈ cores, ∃ τ : Equiv.Perm (Fin 6), Completes K (τ ∘ w) ∧
      ∀ v : ℕ → Fin 6, SchurColoring 546 v → ∀ π : Equiv.Perm (Fin 6),
        3 ≤ (changedSourceLabelsAtLeast K 5 (π ∘ w) v).card := by
  obtain ⟨K, hk, τ, ht⟩ := hw
  refine ⟨K, hk, τ, ht, ?_⟩
  intro v hv π
  have h : (τ.symm.trans π) ∘ (τ ∘ w) = π ∘ w := by
    funext x
    simp
  rw [← h]
  exact ClassicalSchur.Locked545.three_source_colours_lose_five hk ht hv (τ.symm.trans π)

end ClassicalSchur.Locked545
