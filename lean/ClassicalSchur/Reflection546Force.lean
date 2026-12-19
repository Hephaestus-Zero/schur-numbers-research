/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
Ported from schur-numbers at bd2c6056f02bf693a102a4a75bbd118e1b405701.
-/
import ClassicalSchur.Reflection546ForceData
import ClassicalSchur.Reflection546NoFive
import ClassicalSchur.ObstructionClosure546

/-! Endpoint-colour assignments in the 18-placement census. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

/-- Every site below 546 with the endpoint colour belongs to a mixed pair. -/
theorem endpoint_colour_is_mixed {c : Nat → Fin 6} (hc : Proper 546 c)
    {r : Nat} (hr : 0<r) (hr' : r<546) (he : c r=c 546) :
    rep 546 r ∈ MixedPair546.mixedLabels c := by
  have hm : Mixed 546 c r := by
    intro h
    have hs : r+(546-r)=546 := by omega
    exact hc r (546-r) (by omega) (by omega) (by omega)
      ⟨h,by simpa [hs] using h.symm.trans he⟩
  have hm' := (mixed_rep hr').mpr hm
  have hrep := rep_bounds hr hr'
  have hcentre : rep 546 r ≠ 273 := by
    intro h
    apply hm'
    rw [h]
  have hupper : rep 546 r ≤ 272 := by unfold rep at *; omega
  exact List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨rep 546 r-1,by omega,by omega⟩,decide_eq_true hm'⟩

/-- Containment in a listed support forces the three low endpoints other
than 182 to have the terminal colour. No Ramsey bound is needed here. -/
theorem listed_low_endpoints18 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {a b d : Nat} (hposs : (a,b,d) ∈ possible18)
    (hform : MixedPair546.mixedLabels c ⊆ [182,a,b,d]) :
    c a = c 546 ∧ c b = c 546 ∧ c d = c 546 := by
  have hw := List.all_eq_true.mp possible18_wellFormed (a,b,d) hposs
  simp only [decide_eq_true_eq] at hw
  have hcert := List.all_eq_true.mp verified_force (a,b,d) hposs
  cases he : lookupForce a b d with
  | none => simp [forceCaseValid,he] at hcert
  | some e =>
    have hh : checkedOrientations [182,a,b,d] e.good e.witnesses = true ∧
        e.good.all (fun S => !(S.contains a) && !(S.contains b) && !(S.contains d)) = true := by
      simpa [forceCaseValid,he] using hcert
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
      exact hform hlist
    have absentA : ∀ S∈e.good, a∉S := by
      intro S hS hin
      have h := List.all_eq_true.mp hh.2 S hS
      simp at h
      exact h.1.1 hin
    have absentB : ∀ S∈e.good, b∉S := by
      intro S hS hin
      have h := List.all_eq_true.mp hh.2 S hS
      simp at h
      exact h.1.2 hin
    have absentD : ∀ S∈e.good, d∉S := by
      intro S hS hin
      have h := List.all_eq_true.mp hh.2 S hS
      simp at h
      exact h.2 hin
    have ca : c a=c 546 :=
      endpoint_colour_of_absent hc hfive hD support hh.1 (by simp) (Or.inl rfl) absentA
    have cb : c b=c 546 :=
      endpoint_colour_of_absent hc hfive hD support hh.1 (by simp) (Or.inl rfl) absentB
    have cd : c d=c 546 :=
      endpoint_colour_of_absent hc hfive hD support hh.1 (by simp) (Or.inl rfl) absentD
    exact ⟨ca,cb,cd⟩

private theorem low_endpoint_of_listed_support {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    {a b d : Nat} (hposs : (a,b,d) ∈ possible18)
    (hform : MixedPair546.mixedLabels c ⊆ [182,a,b,d]) :
    ∀ x∈MixedPair546.mixedLabels c, x≠182 → c x = c 546 := by
  obtain ⟨ca,cb,cd⟩ := listed_low_endpoints18 hc hfive hposs hform
  intro x hx hx'
  have hh := hform hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with h | rfl | rfl | rfl
  · exact (hx' h).elim
  · exact ca
  · exact cb
  · exact cd

/-- Each listed row supplies its own support, independently of the
Ramsey argument excluding the unlisted four-pair supports. -/
theorem listed_row_low_endpoint18 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {g : ObstructionClosure546.Group} (hrow : ObstructionClosure546.InRow c (.listed g)) :
    ∀ x∈MixedPair546.mixedLabels c, x≠182 → c x = c 546 := by
  have hlist := (ObstructionClosure546.mem_supports_iff
    (MixedPair546.mixedLabels c)).mpr ⟨g,hrow.2⟩
  obtain ⟨⟨a,b,d⟩,hposs,hform⟩ := List.mem_map.mp hlist
  apply low_endpoint_of_listed_support hc hfive (a := a) (b := b) (d := d) hposs
  rw [← hform]
  intro x hx
  simp only [ObstructionClosure546.support] at hx
  repeat' split at hx
  all_goals simpa [or_comm, or_assoc, or_left_comm] using hx

/-- With four mixed pairs, all low endpoints except 182 have the terminal
colour under the five-colour Schur bound alone. -/
theorem four_pair_low_endpoint18_of_noFive {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∀ x∈MixedPair546.mixedLabels c, x≠182 → c x = c 546 := by
  obtain ⟨a,b,d,_,_,_,_,_,hposs,hform⟩ := four_pair_support18_of_noFive hc hfive hsize
  exact low_endpoint_of_listed_support hc hfive hposs (fun {x} hx => (hform x).mp hx)

/-- The original argument using the five-colour Ramsey bound. -/
theorem four_pair_low_endpoint18 {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hr : IntervalExtension.RamseyFive307)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∀ x∈MixedPair546.mixedLabels c, x≠182 → c x = c 546 := by
  obtain ⟨a,b,d,_,_,_,_,_,hposs,hform⟩ := four_pair_support18 hc hfive hr hsize
  exact low_endpoint_of_listed_support hc hfive hposs (fun {x} hx => (hform x).mp hx)

end ClassicalSchur.Reflection546
