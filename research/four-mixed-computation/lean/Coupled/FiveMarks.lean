/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.SharpBudget

/-! # Five different nonterminal colours cannot be chosen from five mixed labels -/

namespace ClassicalSchur.Coupled.FiveMarks
open ThreeSplit ThreeSplit.Cycle ObstructionClosure546

variable {S : List Nat} {f : Nat → Colour}

theorem collision_small (co : Covers f S)
    (small : ∀ d ∈ S, 1 ≤ d ∧ d ≤ 272) (q : 182 ∈ S) (len : S.length ≤ 5) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ f a = f b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,ok,mb,ma⟩ := get_plan co small (fun a ha b hb e =>
    Classical.byContradiction (fun ne => no ⟨_,ha,_,hb,ne,e⟩))
  rw [List.length_erase_of_mem q] at ma
  have cap : 546 ≤ 539 := Nat.le_trans ok.tight_total (by omega)
  exact (by decide : ¬546 ≤ 539) cap

theorem collision (co : Covers f S)
    (small : ∀ d ∈ S, 1 ≤ d ∧ d ≤ 272) (q : 182 ∈ S) (len : S.length = 5) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ f a = f b :=
  collision_small co small q (Nat.le_of_eq len)

/-- Even if both endpoints of a mixed pair avoid the terminal colour
one may choose either. No choice can give five distinct colours. -/
theorem repeated_selection {w g : Nat → Fin 6} (hc : Proper w)
    (len : (mixedLabels w).length = 5)
    (avail : ∀ x, Label x → MixedPairCore.Available 546 w x (g x)) :
    ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ b ∧ g a = g b := by
  exact selection_of_collision hc avail (fun _ co sm q => collision co sm q len)

/-- Only the choices on the mixed labels have to be supplied. -/
theorem mixed_only {w g : Nat → Fin 6} (hc : Proper w)
    (len : (mixedLabels w).length = 5)
    (avail : ∀ x ∈ mixedLabels w, MixedPairCore.Available 546 w x (g x)) :
    ∃ a ∈ mixedLabels w, ∃ b ∈ mixedLabels w, a ≠ b ∧ g a = g b := by
  let v x := if x ∈ mixedLabels w then g x else w (MixedPairCore.selected (n := 546) w x)
  have ok (x : Nat) (hx : Label x) : MixedPairCore.Available 546 w x (v x) := by
    unfold v
    split
    · exact avail x (by assumption)
    · exact MixedPairCore.selected_available hc hx.1 (by have := hx.2; omega)
  obtain ⟨a,ha,b,hb,ne,eq⟩ := repeated_selection hc len ok
  exact ⟨a,ha,b,hb,ne,by simpa [v,ha,hb] using eq⟩

end ClassicalSchur.Coupled.FiveMarks
