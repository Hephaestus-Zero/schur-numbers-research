/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Cases
import ClassicalSchur.ThreeSplitFour
import ClassicalSchur.MixedPairCore

/-!
# At least five mixed complementary pairs, conditional on S(5) ≤ 160

There is one assumption, `MixedPairCore.NoFive`. There are no conditions
on the colour at 182 or 364. All finite cases are proved by the kernel.
-/

namespace ClassicalSchur.Row

open Eser546.CyclicSchur.Transfer Eser546.CyclicSchur.Obstruction
open Eser546.CyclicSchur.Four

private def high (D : List Nat) := D.map fun d => if d = 182 then 364 else d

private theorem orientations : ∀ D ∈ listed,
    Admissible D ∧ orientation D [] D = true ∧ orientation D [] (high D) = true := by
  decide +kernel

private theorem high_cases (five : FiveBound) : ∀ D ∈ listed, ¬graph (high D) := by
  intro D h
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_01b five
  · exact no_02b five
  · exact no_03b five
  · exact no_04b five
  · exact no_05b five
  · exact no_06b five
  · exact no_07b five
  · exact no_08b five
  · exact no_09b five
  · exact no_10b five
  · exact no_11b five
  · exact no_12b five
  · exact no_13b five
  · exact no_14b five
  · exact no_15b five
  · exact no_16b five
  · exact no_17b five
  · exact no_18b five

private theorem low_cases (five : FiveBound) :
    ∀ D ∈ listed, ¬sumFree D ∨ ¬graph D := by
  intro D h
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (no_01a five)
  · left; unfold sumFree; decide +kernel
  · exact Or.inr (no_03a five)
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel
  · exact Or.inr (no_07a five)
  · exact Or.inr (no_08a five)
  · left; unfold sumFree; decide +kernel
  · exact Or.inr (no_10a five)
  · left; unfold sumFree; decide +kernel
  · exact Or.inr (no_12a five)
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel
  · left; unfold sumFree; decide +kernel

private theorem not_fails {w : Paint} {S : List Nat}
    (agree : ∀ x ∈ S, w (546-x) ≠ w 546) : ¬fails w S := by
  induction S with
  | nil => exact id
  | cons x xs ih =>
    rw [fails]
    exact fun h => h.elim (agree x (by simp))
      (ih (fun y hy => agree y (List.mem_cons_of_mem _ hy)))

theorem not_four (five : FiveBound) {w : Paint}
    (pr : Eser546.CyclicSchur.Proper 546 w) (n : (splits w).length = 4) : False := by
  have h := only18 five pr n
  obtain ⟨sm,lo,hi⟩ := orientations _ h
  have endpoints := Low.endpoints five pr h
  have other (x : Nat) (hx : x ∈ splits w) (e : w x = w 546) :
      w (546-x) ≠ w 546 := by
    intro bad
    have b := sm _ hx
    apply forbidden pr x (546-x) (by omega) e bad
    rw [show x+(546-x) = 546 by omega]
  by_cases q : w 182 = w 546
  · have term (x : Nat) (hx : x ∈ splits w) : w x = w 546 := by
      by_cases eq : x = 182
      · rwa [eq]
      · exact endpoints _ hx eq
    rcases low_cases five _ h with no|no
    · apply no
      intro a ha b hb more
      have e : a+b ≤ 546 ∧ w (a+b) = w 546 := by
        rcases more with eq|mem
        · exact ⟨Nat.le_of_eq eq,congrArg w eq⟩
        · exact ⟨Nat.le_of_lt (sm _ mem).2,term _ mem⟩
      exact forbidden pr a b ⟨(sm _ ha).1,(sm _ hb).1,e.1⟩ (term a ha) (term b hb) e.2
    · exact not_fails (fun x hx => other x hx (term x hx)) (mustFail pr rfl lo no)
  apply not_fails (w := w) (S := high (splits w)) _ (mustFail pr rfl hi (high_cases five _ h))
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  split
  · exact q
  next ne => exact other _ hd (endpoints _ hd ne)

theorem of_noFive (five : MixedPairCore.NoFive) : FiveBound := by
  intro g
  apply Classical.byContradiction
  intro no
  apply five g
  rintro a b ha hb le ⟨ab,bs⟩
  exact no ⟨a,b,ha,hb,le,ab,ab.trans bs⟩

open ObstructionClosure546

/-- Assuming only the five-colour Schur bound, five complementary pairs split. -/
theorem five_le_mixedLabels (five : MixedPairCore.NoFive)
    {w : Nat → Fin 6} (hc : Proper w) : 5 ≤ (mixedLabels w).length := by
  have four := ThreeSplit.four_le_mixedLabels hc
  by_cases n : (mixedLabels w).length = 4
  · have pr : Eser546.CyclicSchur.Proper 546 w := by
      intro a b ha hb le ab ac
      exact hc a b ha hb le ⟨ab,ab.symm.trans ac⟩
    exact False.elim (not_four (of_noFive five) pr n)
  omega

/-- The same lower bound for a finite word on 546 sites. -/
theorem five_le_word (five : MixedPairCore.NoFive) {w : Fin 546 → Fin 6}
    (hc : ProperWord w) : 5 ≤ (mixedLabels (extendWord w)).length :=
  five_le_mixedLabels five ((proper_extendWord w).mpr hc)

end ClassicalSchur.Row
