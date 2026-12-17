/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# One-step extensions of ordinary Schur colourings

The endpoint can be added precisely when some colour has no blocker among the
ordered positive complementary pairs. The test includes the central double.

This formalization was prompted by Onur Eşer's discussion of extendible Schur
colourings and the counting research note he shared, especially its prefix
conflict-graph construction (page 2):
docs/references/counting-schur-colourings.pdf. The results here give a general
one-step criterion; they do not formalize the note's numerical or fixed-prefix
claims.
-/
namespace ClassicalSchur.OneStepExtension

/-- Blocker count zero means no ordered complementary pair has this colour. -/
theorem blockerCount_eq_zero_iff {k M : ℕ} (c : ℕ → Fin k) (p : Fin k) :
    blockerCount c M p = 0 ↔
      ∀ a, 1 ≤ a → a ≤ M / 2 → ¬ (c a = p ∧ c (M - a) = p) := by
  simp only [blockerCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_Icc]
  aesop

/-- A proper colouring through `n` extends through `n + 1` with the same
positive prefix precisely when an endpoint colour has no blockers. -/
theorem exists_extension_iff_blockerCount {k n : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring n c) :
    (∃ d : ℕ → Fin k, SchurColoring (n + 1) d ∧
      ∀ i, 1 ≤ i → i ≤ n → d i = c i) ↔
      ∃ p, blockerCount c (n + 1) p = 0 := by
  constructor
  · rintro ⟨d, hd, he⟩
    refine ⟨d (n + 1), (schurColoring_update_iff (M := n + 1) (by simpa using hc) _).1 ?_⟩
    intro x y hx hy hxy hcol
    have hpoint : ∀ i, 1 ≤ i → i ≤ n + 1 →
        Function.update c (n + 1) (d (n + 1)) i = d i := by
      intro i hi hi'
      by_cases h : i = n + 1
      · subst i
        simp
      · rw [Function.update_of_ne h]
        exact (he i hi (by omega)).symm
    rw [hpoint x hx (by omega), hpoint y hy (by omega)] at hcol
    rw [hpoint (x + y) (by omega) hxy, hpoint x hx (by omega)]
    exact hd x y hx hy hxy hcol
  · rintro ⟨p, hp⟩
    refine ⟨Function.update c (n + 1) p,
      (schurColoring_update_iff (M := n + 1) (by simpa using hc) p).2 hp, ?_⟩
    intro i _ hi
    simp [Function.update_of_ne (show i ≠ n + 1 by omega)]

/-- For an arbitrary endpoint, existence is decided by ordered complementary
pairs, including the midpoint when the endpoint is even. -/
theorem exists_extension_iff_pairs {k n : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring n c) :
    (∃ d : ℕ → Fin k, SchurColoring (n + 1) d ∧
      ∀ i, 1 ≤ i → i ≤ n → d i = c i) ↔
      ∃ p, ∀ a, 1 ≤ a → a ≤ (n + 1) / 2 →
        ¬ (c a = p ∧ c (n + 1 - a) = p) := by
  rw [exists_extension_iff_blockerCount hc]
  simp only [blockerCount_eq_zero_iff]

/-- Every colour has a blocker exactly when there is no same-prefix extension. -/
theorem no_extension_iff_all_colours_blocked {k n : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring n c) :
    (¬ ∃ d : ℕ → Fin k, SchurColoring (n + 1) d ∧
      ∀ i, 1 ≤ i → i ≤ n → d i = c i) ↔
      ∀ p, ∃ a, 1 ≤ a ∧ a ≤ (n + 1) / 2 ∧
        c a = p ∧ c (n + 1 - a) = p := by
  rw [exists_extension_iff_pairs hc]
  push Not
  rfl

/-- At 546 the test ranges from 1 to 273, including 273 + 273. -/
theorem extension_545_iff {k : ℕ} {c : ℕ → Fin k} (hc : SchurColoring 545 c) :
    (∃ d : ℕ → Fin k, SchurColoring 546 d ∧
      ∀ i, 1 ≤ i → i ≤ 545 → d i = c i) ↔
      ∃ p, ∀ a, 1 ≤ a → a ≤ 273 → ¬ (c a = p ∧ c (546 - a) = p) := by
  simpa using (exists_extension_iff_pairs hc)

/-- A proper six-colour prefix through 545 has no same-prefix extension to 546
when each colour occurs on a complementary pair, and conversely. -/
theorem no_six_colour_extension_545_iff {c : ℕ → Fin 6} (hc : SchurColoring 545 c) :
    (¬ ∃ d : ℕ → Fin 6, SchurColoring 546 d ∧
      ∀ i, 1 ≤ i → i ≤ 545 → d i = c i) ↔
      ∀ p : Fin 6, ∃ a, 1 ≤ a ∧ a ≤ 273 ∧ c a = p ∧ c (546 - a) = p := by
  simpa using (no_extension_iff_all_colours_blocked hc)

end ClassicalSchur.OneStepExtension
