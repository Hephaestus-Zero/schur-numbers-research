/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546FourthData

/-! Four-pair supports after endpoint-colour domain checks. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

theorem possible21_count : possible21.length=21 := by decide +kernel
theorem possible21_nodup : possible21.Nodup := by decide +kernel
theorem possible21_wellFormed :
    possible21.all (fun (a,b,d) => decide (1≤a ∧ a<b ∧ b<d ∧ d≤272 ∧
      a≠182 ∧ b≠182 ∧ d≠182)) = true := by decide +kernel

/-- Exactly four mixed pairs have one of 21 explicitly listed placements. -/
theorem four_pair_support21 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∃ a b d, 1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧ d≠182 ∧
      (a,b,d) ∈ possible21 ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,hne,hposs,hform⟩ := four_pair_support27 hc hfive hsize
  have hcert := List.all_eq_true.mp verified_fourth (a,b,d) hposs
  simp only [fourthCertified,Bool.or_eq_true] at hcert
  have h21 : (a,b,d) ∈ possible21 := by
    rcases hcert with h | h
    · exact List.contains_iff_mem.mp h
    · exfalso
      cases he : lookupEndpoint a b d with
      | none => simp [endpointCaseValid,he] at h
      | some e =>
        have hh : endpointImpossible [182,a,b,d] e.good = true ∧
            checkedOrientations [182,a,b,d] e.good e.witnesses = true := by
          simpa [endpointCaseValid,he] using h
        have hD : ∀ x∈[182,a,b,d], 1≤x ∧ x≤272 := by
          intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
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
        exact forbidden_by_endpoint hc hfive hD support hh.2 hh.1
  exact ⟨a,b,d,ha,hab,hbd,hd,hne,h21,hform⟩

end ClassicalSchur.Reflection546
