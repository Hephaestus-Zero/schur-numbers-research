/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546SecondData

/-!
# Four-pair supports after nonunit multiplier checks

Every support with exactly four mixed labels belongs to the displayed list
of 65 supports. The remaining colour-consistency and Ramsey arguments can
reduce the list further.
-/
namespace ClassicalSchur.Reflection546
open MixedPairCore

private theorem checked_any {D S : List Nat} {os : List (List Nat)} {ws : List Nat}
    (hS : S ∈ os) (h : checkAnyChoices D os ws = true) :
    ∃ u, (∀ i, 0 < i → i ≤ 161 → 0 < u*i%546) ∧ orientAny S D u = true := by
  induction os generalizing ws with
  | nil => simp at hS
  | cons a rest ih =>
    cases ws with
    | nil => simp [checkAnyChoices] at h
    | cons u us =>
      simp only [checkAnyChoices,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hS with rfl | e
      · refine ⟨u,?_,h.1.2⟩
        intro i hi hi'
        have hm : i ∈ List.range' 1 161 := List.mem_range'.mpr ⟨i-1,by omega,by omega⟩
        exact of_decide_eq_true (List.all_eq_true.mp h.1.1 i hm)
      · exact ih e h.2

/-- The remaining support table has 65 distinct well-formed entries. -/
theorem possible65_count : possible65.length=65 := by decide +kernel

theorem possible65_nodup : possible65.Nodup := by decide +kernel

theorem possible65_wellFormed :
    possible65.all (fun (a,b,d) => decide (1≤a ∧ a<b ∧ b<d ∧ d≤272 ∧
      a≠182 ∧ b≠182 ∧ d≠182)) = true := by decide +kernel

/-- Exactly four mixed pairs have one of 65 explicitly listed placements. -/
theorem four_pair_support65 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∃ a b d, 1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧ d≠182 ∧
      (a,b,d) ∈ possible65 ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,hne,hposs,hform⟩ := four_pair_support hc hfive hsize
  have hmem : (a,b,d) ∈ possible.filter (fun (_,_,d) => decide (d ≠ 182)) :=
    List.mem_filter.mpr ⟨hposs,decide_eq_true hne⟩
  have hcert := List.all_eq_true.mp verified_second (a,b,d) hmem
  simp only [secondCertified,Bool.or_eq_true] at hcert
  have h65 : (a,b,d) ∈ possible65 := by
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
      obtain ⟨u,hu,hgood⟩ := checked_any hS h
      exact forbid_orientation_any hc hfive support hE hcover hu hgood
  exact ⟨a,b,d,ha,hab,hbd,hd,hne,h65,hform⟩

end ClassicalSchur.Reflection546
