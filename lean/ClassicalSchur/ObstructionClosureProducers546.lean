import ClassicalSchur.ObstructionClosure546
import ClassicalSchur.Reflection546NoFive

namespace ClassicalSchur.ObstructionClosure546

open MixedPairCore

theorem no_atMostThree {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive) :
    ¬ InRow c .atMostThree := by
  intro h
  have h4 := MixedPair546.four_le_mixedLabels (show MixedPairCore.Proper 546 c from hc) hfive
  change (mixedLabels c).length ≤ 3 at h
  change 4 ≤ (mixedLabels c).length at h4
  omega

/-- Filtering the label range puts the four entries in the matrix order. -/
private theorem support_order : ∀ t ∈ possible18,
    ((List.range' 1 272).filter fun x => decide (x ∈ [182,t.1,t.2.1,t.2.2])) =
      support t := by decide +kernel

private theorem mem_supports_of_placement {c : Nat → Fin 6} {a b d : Nat}
    (hposs : (a,b,d) ∈ Reflection546.possible18)
    (hform : ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d]) :
    mixedLabels c ∈ possible18.map support := by
  have hp : (a,b,d) ∈ possible18 := hposs
  refine List.mem_map.mpr ⟨(a,b,d),hp,?_⟩
  rw [← support_order _ hp]
  apply List.filter_congr
  intro x hx
  have hm := hform x
  simp only [MixedPair546.mixedLabels,List.mem_filter,hx,true_and,decide_eq_true_eq] at hm
  exact decide_eq_decide.mpr hm.symm

/-- The 18-support reduction needs only the five-colour Schur bound. -/
theorem no_outside18_of_noFive {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive) :
    ¬ InRow c .outside18 := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,hp,hform⟩ :=
    Reflection546.four_pair_support18_of_noFive (c := c) hc hfive h.1
  exact h.2 (mem_supports_of_placement hp hform)

theorem no_outside18 {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive)
    (hr : IntervalExtension.RamseyFive307) : ¬ InRow c .outside18 := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,hp,hform⟩ :=
    Reflection546.four_pair_support18 (c := c) hc hfive hr h.1
  exact h.2 (mem_supports_of_placement hp hform)

private theorem remaining_of_exclusions {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive)
    (houtside : ¬ InRow c .outside18) :
    (∃ g, InRow c (.listed g)) ∨ InRow c .exactlyFive ∨ InRow c .sixTo272 := by
  obtain ⟨r, _, hm, _⟩ := unique_row c
  cases r with
  | atMostThree => exact False.elim (no_atMostThree hc hfive hm)
  | outside18 => exact False.elim (houtside hm)
  | listed g => exact Or.inl ⟨g, hm⟩
  | exactlyFive => exact Or.inr (Or.inl hm)
  | sixTo272 => exact Or.inr (Or.inr hm)

/-- Under the five-colour Schur bound, every proper colouring occupies one of
    the five listed four-split groups or has at least five splits. -/
theorem remaining_rows_of_noFive {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive) :
    (∃ g, InRow c (.listed g)) ∨ InRow c .exactlyFive ∨ InRow c .sixTo272 :=
  remaining_of_exclusions hc hfive (no_outside18_of_noFive hc hfive)

theorem remaining_rows {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive)
    (hr : IntervalExtension.RamseyFive307) :
    (∃ g, InRow c (.listed g)) ∨ InRow c .exactlyFive ∨ InRow c .sixTo272 :=
  remaining_of_exclusions hc hfive (no_outside18 hc hfive hr)

end ClassicalSchur.ObstructionClosure546
