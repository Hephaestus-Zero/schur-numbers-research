import ClassicalSchur.ObstructionClosure546
import ClassicalSchur.Reflection546Fifth
import Mathlib.Data.List.Sort

namespace ClassicalSchur.ObstructionClosure546

open MixedPairCore

theorem no_atMostThree {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive) :
    ¬ InRow c .atMostThree := by
  intro h
  have h4 := MixedPair546.four_le_mixedLabels (show MixedPairCore.Proper 546 c from hc) hfive
  change (mixedLabels c).length ≤ 3 at h
  change 4 ≤ (mixedLabels c).length at h4
  omega

theorem no_outside18 {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive)
    (hr : IntervalExtension.RamseyFive307) : ¬ InRow c .outside18 := by
  intro h
  change (mixedLabels c).length = 4 ∧ mixedLabels c ∉ possible18.map support at h
  have hh := Reflection546.four_pair_support18 (show MixedPairCore.Proper 546 c from hc) hfive hr (show (MixedPair546.mixedLabels c).length = 4 from h.1)
  obtain ⟨a,b,d,ha,hab,hbd,hd,hne,hposs,hform⟩ := hh
  have hp : (a,b,d) ∈ possible18 := by simpa [possible18, Reflection546.possible18] using hposs
  have hs : (support (a,b,d)).Pairwise (· < ·) := (support_checks.2.2.2 _ hp).2.1
  have hm : ∀ x, x ∈ mixedLabels c ↔ x ∈ support (a,b,d) := by
    intro x
    rw [show mixedLabels c = MixedPair546.mixedLabels c from rfl, hform x]
    simp only [support]
    split <;> (try split) <;> (try split) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] <;> tauto
  have hsorted : (mixedLabels c).Pairwise (· < ·) := by
    unfold mixedLabels
    exact (List.pairwise_lt_range' 1 (by omega)).filter _
  have he : mixedLabels c = support (a,b,d) := hsorted.eq_of_mem_iff hs hm
  exact h.2 (he ▸ List.mem_map.mpr ⟨(a,b,d),hp,rfl⟩)

/-- Under the two stated bounds, every proper colouring occupies one of
    the five listed four-split groups or has at least five splits. -/
theorem remaining_rows {c : Nat → Fin 6} (hc : Proper c) (hfive : NoFive)
    (hr : IntervalExtension.RamseyFive307) :
    (∃ g, InRow c (.listed g)) ∨ InRow c .exactlyFive ∨ InRow c .sixTo272 := by
  obtain ⟨r, _, hm, _⟩ := unique_row c
  cases r with
  | atMostThree => exact False.elim (no_atMostThree hc hfive hm)
  | outside18 => exact False.elim (no_outside18 hc hfive hr hm)
  | listed g => exact Or.inl ⟨g, hm⟩
  | exactlyFive => exact Or.inr (Or.inl hm)
  | sixTo272 => exact Or.inr (Or.inr hm)

end ClassicalSchur.ObstructionClosure546
