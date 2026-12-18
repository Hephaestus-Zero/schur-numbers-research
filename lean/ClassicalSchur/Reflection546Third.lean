/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Second
import ClassicalSchur.Reflection546ThirdData

/-! Four-pair supports after joint colour-consistency checks. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

theorem possible27_count : possible27.length=27 := by decide +kernel
theorem possible27_nodup : possible27.Nodup := by decide +kernel
theorem possible27_wellFormed :
    possible27.all (fun (a,b,d) => decide (1≤a ∧ a<b ∧ b<d ∧ d≤272 ∧
      a≠182 ∧ b≠182 ∧ d≠182)) = true := by decide +kernel

/-- Exactly four mixed pairs have one of 27 explicitly listed placements. -/
theorem four_pair_support27 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∃ a b d, 1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧ d≠182 ∧
      (a,b,d) ∈ possible27 ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,hne,hposs,hform⟩ := four_pair_support65 hc hfive hsize
  have hcert := List.all_eq_true.mp verified_third (a,b,d) hposs
  simp only [thirdCertified,Bool.or_eq_true] at hcert
  have h27 : (a,b,d) ∈ possible27 := by
    rcases hcert with h | h
    · exact List.contains_iff_mem.mp h
    · exfalso
      have hD : [182,a,b,d] ⊆ labels := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        apply mem_labels.mpr
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      have support (x : Nat) (hx : x ∈ labels) (hm : Mixed 546 c x) :
          x ∈ [182,a,b,d] := by
        have hx' := mem_labels.mp hx
        have hn : x ≠ 273 := by
          intro he
          apply hm
          rw [he]
        have hlist : x ∈ MixedPair546.mixedLabels c := by
          apply List.mem_filter.mpr
          exact ⟨List.mem_range'.mpr ⟨x-1,by omega,by omega⟩,decide_eq_true hm⟩
        exact (hform x).mp hlist
      obtain ⟨S,hS,hE,hcover⟩ := nonendpoint_selection hc _ hD
      exact forbidden_by_choice_list hc hfive support hE hcover hS h
  exact ⟨a,b,d,ha,hab,hbd,hd,hne,h27,hform⟩

end ClassicalSchur.Reflection546
