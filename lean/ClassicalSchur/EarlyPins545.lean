/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.EarlyPins100
import ClassicalSchur.EarlyPinsPacks545
import ClassicalSchur.UnitImages545

/-!
# How early a proper target must change fixed sites

Fix a completion of any of the 23 patterns and compare it with a
proper six-colouring through 546. At least one fixed site in 1–100
changes. In longer prefixes one can count several distinct changes.
These bounds hold together after every global permutation of the
target colours. They count overlapping sets and must not be added.
-/

namespace ClassicalSchur.Locked545

namespace EarlyPins

/-- All counts use the same pattern, source and aligned target. -/
def Bounds (K : List ℕ) (w f : ℕ → Fin 6) : Prop :=
  1 ≤ (edits 100 K w f).card ∧
  2 ≤ (edits 178 K w f).card ∧
  3 ≤ (edits 210 K w f).card ∧
  4 ≤ (edits 255 K w f).card ∧
  5 ≤ (edits 272 K w f).card ∧
  60 ≤ (edits 545 K w f).card

theorem fixed_prefix_changes {K : List ℕ} {w f : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hf : SchurColoring 546 f)
    (σ : Equiv.Perm (Fin 6)) : Bounds K w (σ ∘ f) :=
  ⟨one_of_misses_prefix (completes_take hw _) (misses_prefix hk hf σ),
    edits2 hk (completes_take hw _) (hf.comp_perm σ),
    edits3 hk (completes_take hw _) (hf.comp_perm σ),
    edits4 hk (completes_take hw _) (hf.comp_perm σ),
    edits5 hk (completes_take hw _) (hf.comp_perm σ),
    fixed_distance hk hw hf σ⟩

end EarlyPins

open EarlyPins

/-- The pattern and the relabelling of the source are fixed before
the choice of the target or its relabelling. -/
theorem InPatterns.prefix_changes {v : ℕ → Fin 6} (hv : InPatterns v) :
    ∃ K ∈ cores, ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ v) ∧
      ∀ f : ℕ → Fin 6, SchurColoring 546 f → ∀ σ : Equiv.Perm (Fin 6),
        Bounds K v (σ ∘ f) := by
  obtain ⟨K, hk, π, hw⟩ := hv
  refine ⟨K, hk, π, hw, ?_⟩
  intro f hf σ
  simpa only [Bounds, edits, Function.comp_apply, Equiv.trans_apply, ne_eq,
    Equiv.apply_eq_iff_eq] using fixed_prefix_changes hk hw hf (σ.trans π)

/-- Replace an arbitrary suffix after the first 272 entries. Even if
the replacement is chosen with the target in mind, the first 272 sites
still contain five disagreements. This includes any mirrored suffix of
length at most 274 for a word of length 546. -/
theorem InPatterns.suffix_distance {v g f : ℕ → Fin 6} (hv : InPatterns v)
    (ha : ∀ i, 1 ≤ i → i ≤ 272 → v i = g i) (hf : SchurColoring 546 f)
    (σ : Equiv.Perm (Fin 6)) :
    5 ≤ ((Finset.Icc 1 272).filter fun i => g i ≠ σ (f i)).card := by
  obtain ⟨K, _, _, _, h⟩ := hv.prefix_changes
  have he : 5 ≤ (edits 272 K v (σ ∘ f)).card := (h f hf σ).2.2.2.2.1
  refine he.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi, _, hn⟩ := Finset.mem_filter.mp (subset_of_agree le_rfl
    (fun i a b _ => ha i a b) hi)
  exact Finset.mem_filter.mpr ⟨hi, hn⟩

end ClassicalSchur.Locked545
