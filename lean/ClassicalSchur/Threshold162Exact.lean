/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Threshold162Terminal
import ClassicalSchur.Multiplier162

/-! The exact projected type sets passed to the additional-case search. -/

namespace ClassicalSchur.Threshold162

open MixedPairCore

def CoversSlopes (k : Nat) (T : Set (List Nat)) : Prop :=
  ∀ u ∈ slopes, ∃ t ∈ T, Hits k u t

theorem monoTypes_cover162 {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive162) {D : Support} (hD : ValidSupport D)
    (hcover : CoversMixed c D) {e : Choice} (he : Admissible c D e) :
    CoversSlopes 162 (Multiplier162.monoTypes (c ∘ selectedLabel D e)) := by
  intro u hu
  have horder : 161 < addOrderOf (u : ZMod 546) := by
    rw [ZMod.addOrderOf_coe u (by decide : 546 ≠ 0)]
    exact (mem_slopes.mp hu).2.2
  have hav (q : Nat) (hq : 0 < q) (hq' : q ≤ 273) :
      (c ∘ selectedLabel D e) q ≠ c 546 :=
    (selectedLabel_available hc hD hcover he (Reflection546.mem_labels.mpr ⟨hq,hq'⟩)).1
  obtain ⟨a,b,ha,hab,hk,ht⟩ :=
    Multiplier162.passes_test_of_nonterminal hfive horder hav
  rw [Multiplier162.multiplierType_natCast] at ht
  exact ⟨triangleType u a b,ht, ⟨a,b,mem_progressionPairs.mpr ⟨ha,hab,hk⟩,rfl⟩⟩

/-- Failure of a short list identifies an exact type from the newly
introduced summand pairs for that slope. -/
theorem added_type_of_missing_short {T : Set (List Nat)}
    (hlong : CoversSlopes 162 T) (hshort : ¬ CoversSlopes 161 T) :
    ∃ u ∈ slopes, (∀ t ∈ T, ¬ Hits 161 u t) ∧
      ∃ a, 1 ≤ a ∧ a ≤ 81 ∧ triangleType u a (162-a) ∈ T := by
  classical
  simp only [CoversSlopes, not_forall, not_exists, not_and] at hshort
  obtain ⟨u,hu,hm⟩ := hshort
  obtain ⟨t,ht,htl⟩ := hlong u hu
  obtain ⟨a,ha,ha',he⟩ := new_hit htl (hm t ht)
  exact ⟨u,hu,hm, a,ha,ha',he ▸ ht⟩

end ClassicalSchur.Threshold162
