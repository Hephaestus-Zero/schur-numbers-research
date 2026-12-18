import ClassicalSchur.NineCover545
import ClassicalSchur.CoverWords545

/-! Necessary condition for any universal fixed test of size at most nine,
conditional on the finite hitting-set computation. -/

namespace ClassicalSchur.NineCover545

theorem classify_universal (hc : EnumerationOK) {S : Finset ℕ}
    (hr : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 273) (hs : S.card ≤ 9)
    (hu : CoverWords545.Universal S) :
    S.card = 9 ∧ ∃ t ∈ five, S = t.toFinset :=
  classify_hits hc hs (CoverWords545.hits_constraints S hr hu)

end ClassicalSchur.NineCover545
