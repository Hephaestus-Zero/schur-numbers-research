import ClassicalSchur.ChargeCorrelation
import ClassicalSchur.TranslationChargeMasks

/-! Tight translation bounds force equal corrected intersections. -/
namespace ClassicalSchur.ChargeTightCorrelation
open ClassicalSchur.TranslationChargeMasks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fullShift_period26 : ∀ i : Fin 26, ∀ t : Fin 78,
    fullShift mask1 i.val t.val ↔ fullShift mask1 i.val (t + 26).val := by
  unfold fullShift
  decide

/-- Shift-by-26 preserves the full-column charge of any row. -/
theorem charge_period26 (A : Finset ℕ) (t : Fin 78) :
    ((fullColumns A).filter (fun i => fullShift mask1 i t.val)).card =
    ((fullColumns A).filter (fun i => fullShift mask1 i (t + 26).val)).card := by
  congr 1
  apply Finset.filter_congr
  intro i hi
  have hirange : i ∈ Finset.range 26 := (Finset.mem_filter.mp hi).1
  exact fullShift_period26 ⟨i, Finset.mem_range.mp hirange⟩ t

/-- Tightness of the global charge bound saturates every local bound. -/
theorem tight_local (A : Finset ℕ) (j : ℕ) (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j + ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) :
    ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card = j + ((fullColumns A).filter fun i => fullShift mask1 i t).card := by
  classical
  have hcount : (∑ t ∈ Finset.range 78, (A ∩ shifted mask1 t).card) = A.card * 42 := by
    have hi : ∀ t, (A ∩ shifted mask1 t).card =
        ∑ x ∈ A, if x ∈ shifted mask1 t then 1 else 0 := by
      intro t
      rw [← Finset.sum_filter]
      have hs : A.filter (fun x => x ∈ shifted mask1 t) = A ∩ shifted mask1 t := by
        ext x
        simp
      rw [hs]
      simp
    simp_rw [hi]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _x ∈ A, 42 := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter]
        simpa using mask1_coverage x (hA hx)
      _ = A.card * 42 := by simp
  have hc := mask1_total_full_shifts A
  have hsum : (∑ t ∈ Finset.range 78, (A ∩ shifted mask1 t).card) =
      ∑ t ∈ Finset.range 78, (j + ((fullColumns A).filter fun i => fullShift mask1 i t).card) := by
    rw [Finset.sum_add_distrib, hcount, hc]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    omega
  exact (Finset.sum_eq_sum_iff_of_le hclean).mp hsum

theorem tight_overlap_period26 (A : Finset ℕ) (j : ℕ) (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j + ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) (t : Fin 78) :
    (A ∩ shifted mask1 t.val).card = (A ∩ shifted mask1 (t + 26).val).card := by
  rw [tight_local A j hA hclean htight t.val (Finset.mem_range.mpr t.isLt),
      tight_local A j hA hclean htight (t + 26).val (Finset.mem_range.mpr (t + 26).isLt),
      charge_period26 A t]

end ClassicalSchur.ChargeTightCorrelation
