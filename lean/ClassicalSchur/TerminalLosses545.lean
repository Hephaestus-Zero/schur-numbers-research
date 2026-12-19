/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.PairLosses545

/-!
# A second source colour with many losses

Fix the actual colour of site 546. If every other source colour lost
fewer than q pins, the single-colour case checker would give a
monochromatic Schur triple. All six choices are checked per pattern.
-/

namespace ClassicalSchur.Locked545

def checkTerminalRow (K : List ℕ) (q : ℕ) (row : List (ℕ × PairCase)) : Bool :=
  (List.range 6).all fun a => row.any fun t =>
    t.1 == a && checkPairCase (pack K) a a q t.2 (1 <<< 546) (fun _ => 0) (fun _ => 0)

def TerminalLossRow (K : List ℕ) (q : ℕ) : Prop :=
  ∀ a : Fin 6, ∃ c,
    checkPairCase (pack K) a.val a.val q c (1 <<< 546) (fun _ => 0) (fun _ => 0) = true

theorem checkTerminalRow_sound {K : List ℕ} {q : ℕ} {row : List (ℕ × PairCase)}
    (h : checkTerminalRow K q row = true) : TerminalLossRow K q := by
  intro a
  have ha := List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp ha
  rw [Bool.and_eq_true] at hc
  exact ⟨c.2, hc.2⟩

theorem TerminalLossRow.exists_other {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (h : TerminalLossRow K q) (hk : K ∈ cores) (hw : Completes K w)
    (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6)) :
    ∃ d : Fin 6, d ≠ v 546 ∧ q ≤ (changedFixedSitesOf K (π ∘ w) v d).card := by
  obtain ⟨a, ha⟩ := π.surjective (v 546)
  obtain ⟨c, hc⟩ := h a
  by_contra! hsmall
  apply checkTerminalCase_sound hk hw hv π ha.symm _ hc
  intro d hd
  exact hsmall (π d) (fun he => hd (π.injective (he.trans ha.symm)))

end ClassicalSchur.Locked545
