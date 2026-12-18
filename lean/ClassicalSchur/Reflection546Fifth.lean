/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546FifthData

/-! Four-pair supports after the five-colour Ramsey exclusions. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

theorem possible18_count : possible18.length=18 := by decide +kernel
theorem possible18_nodup : possible18.Nodup := by decide +kernel
theorem possible18_wellFormed :
    possible18.all (fun (a,b,d) => decide (1≤a ∧ a<b ∧ b<d ∧ d≤272 ∧
      a≠182 ∧ b≠182 ∧ d≠182)) = true := by decide +kernel

/-- Exactly four mixed pairs have one of 18 explicitly listed placements,
assuming the five-colour Schur and triangle Ramsey bounds. -/
theorem four_pair_support18 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hr : IntervalExtension.RamseyFive307)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∃ a b d, 1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧ d≠182 ∧
      (a,b,d) ∈ possible18 ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,hne,hposs,hform⟩ := four_pair_support21 hc hfive hsize
  have hcert := List.all_eq_true.mp verified_fifth (a,b,d) hposs
  simp only [fifthCertified,Bool.or_eq_true] at hcert
  have h18 : (a,b,d) ∈ possible18 := by
    rcases hcert with h | h
    · exact List.contains_iff_mem.mp h
    · exfalso
      cases he : lookupRamsey a b d with
      | none => simp [ramseyCaseValid,he] at h
      | some e =>
        have hh : (a%13=0 ∧ b%13=0 ∧ d%13=0) ∧
            checkedOrientations [182,a,b,d] e.good e.witnesses = true ∧
            checkedMarks e.good e.marks = true := by
          simpa [ramseyCaseValid,he, and_assoc] using h
        have hD : [182,a,b,d] ⊆ labels := by
          intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          apply mem_labels.mpr
          rcases hx with rfl | rfl | rfl | rfl <;> omega
        have hgrid : ∀ x∈[182,a,b,d], x%13=0 := by
          intro x hx
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> simp_all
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
        have hs := List.all_eq_true.mp hh.2.1 S hS
        simp only [Bool.or_eq_true] at hs
        have hg : S ∈ e.good := by
          rcases hs with hg | hw
          · exact List.contains_iff_mem.mp hg
          · exact (forbidden_by_witness hc hfive support hE hcover hw).elim
        have hmarks := List.all_eq_true.mp hh.2.2 S hg
        cases hm : lookupMarks e.marks S with
        | none => simp [hm] at hmarks
        | some marks =>
          have hv : marks.length=24 ∧ vertexCheck marks=true ∧ marksCheck marks S=true := by
            simpa [checkedMarks,hm,and_assoc] using hmarks
          exact forbidden_by_marks hc support hgrid hE hcover hv.1 hv.2.1 hv.2.2 hr
  exact ⟨a,b,d,ha,hab,hbd,hd,hne,h18,hform⟩

end ClassicalSchur.Reflection546
