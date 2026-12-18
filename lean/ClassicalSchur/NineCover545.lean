import ClassicalSchur.LockedCovers545
import ClassicalSchur.NineCover545Search
import ClassicalSchur.CoverWords545Masks

/-!
# The five candidate nine-pair tests at 545

Source: `research/edit-bound-545/covers.out`.
Each candidate hits all 144 constraints. Necessity remains conditional on
the closed finite computation `EnumerationOK` below.
-/
namespace ClassicalSchur.NineCover545

open CoverWords545

def five : Rows := Locked545.tests

theorem five_card : (five.map List.toFinset).toFinset.card = 5 := by decide +kernel

theorem five_sizes : ∀ t ∈ five, t.toFinset.card = 9 := by decide +kernel

theorem five_range : ∀ t ∈ five, ∀ i ∈ t, 1 ≤ i ∧ i ≤ 273 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem five_hit : ∀ t ∈ five, Hits t.toFinset constraints := by
  have h : five.all (fun t => constraints.all (fun r => t.any (fun i => i ∈ r))) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  intro t ht r hr
  obtain ⟨i, hi, hir⟩ := h t ht r hr
  exact ⟨i, List.mem_toFinset.mpr hi, hir⟩

/-- Outstanding computation. The external C++ enumeration uses further pruning. -/
def EnumerationOK : Prop := check five 9 [] constraints = true

theorem classify_hits (hc : EnumerationOK) {S : Finset ℕ} (hs : S.card ≤ 9)
    (hh : ∀ r ∈ constraints, S ∩ r.toFinset ≠ ∅) :
    S.card = 9 ∧ ∃ t ∈ five, S = t.toFinset := by
  have hit : Hits S constraints := by
    intro r hr
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp (hh r hr)
    exact ⟨i, (Finset.mem_inter.mp hi).1, List.mem_toFinset.mp (Finset.mem_inter.mp hi).2⟩
  obtain ⟨t, ht, hsub⟩ := check_sound (targets := five) (picked := []) hc hit hs
  simp only [List.toFinset_nil, Finset.empty_union] at hsub
  have hsize := five_sizes t ht
  have he := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨by rw [← he, hsize], t, ht, he.symm⟩

end ClassicalSchur.NineCover545
