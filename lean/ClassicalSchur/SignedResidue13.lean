import Mathlib

/-! Finite signed-residue count for the six row pairs modulo 13. -/
namespace ClassicalSchur.SignedResidue13

def positive (i : Fin 6) : Fin 13 := ⟨i.val + 1, by omega⟩
def signed (s : Finset (Fin 6)) : Finset (Fin 13) :=
  s.biUnion fun i => {positive i, -positive i}
def sums (s : Finset (Fin 6)) : Finset (Fin 13) :=
  (signed s).biUnion fun a => (signed s).image fun b => a + b
def forced (s : Finset (Fin 6)) : Finset (Fin 6) :=
  Finset.univ.filter fun i => positive i ∈ sums s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_check : ∀ s ∈ (Finset.univ : Finset (Fin 6)).powerset,
    s.Nonempty → Disjoint (signed s) (sums s) →
      s.card ≤ 2 ∧ 2 * s.card - 1 ≤ (forced s).card := by
  decide

theorem signed_sumfree_bound (s : Finset (Fin 6)) (hn : s.Nonempty)
    (hd : Disjoint (signed s) (sums s)) :
    s.card ≤ 2 ∧ 2 * s.card - 1 ≤ (forced s).card :=
  finite_check s (Finset.mem_powerset.mpr (Finset.subset_univ s)) hn hd

/-- If every positive representative occurring in the sumset has an empty
row, there are at least `2 * s.card - 1` empty representative rows. The
application must establish this inclusion and the disjointness hypothesis
from its row-addition rule and its large-row assumptions. -/
theorem empty_rows_bound (large empty : Finset (Fin 6))
    (hn : large.Nonempty) (hd : Disjoint (signed large) (sums large))
    (hforced : forced large ⊆ empty) :
    large.card ≤ 2 ∧ 2 * large.card - 1 ≤ empty.card := by
  obtain ⟨hcard, hbound⟩ := signed_sumfree_bound large hn hd
  exact ⟨hcard, hbound.trans (Finset.card_le_card hforced)⟩

end ClassicalSchur.SignedResidue13
