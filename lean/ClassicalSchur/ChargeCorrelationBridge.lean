import ClassicalSchur.ChargeCorrelation
import ClassicalSchur.ChargeTightCorrelation
import ClassicalSchur.FiniteFieldDFTBoolean

/-! Relating cyclic correlation to the natural-number shifted intersections. -/
namespace ClassicalSchur.ChargeCorrelationBridge

open ClassicalSchur.FiniteFieldDFT ClassicalSchur.ChargeCorrelation
open ClassicalSchur.TranslationChargeMasks

def siteIndicator (A : Finset ℕ) (n : I) : F := if n.val ∈ A then 1 else 0

theorem neg_shift_index (n s : I) :
    (n.val + 78 - (-s).val) % 78 = (n + s).val := by
  rw [Fin.val_neg, Fin.val_add]
  have hn := n.isLt
  have hs := s.isLt
  split_ifs with h
  · have hv : s.val = 0 := by simp [h]
    simp [hv]
  · have hv : 0 < s.val := by
      have : s.val ≠ 0 := by simpa using h
      omega
    omega

theorem correlation_eq_overlap (A : Finset ℕ) (s : I) :
    correlation (siteIndicator A) maskIndicator s =
      ((A ∩ shifted mask1 (-s).val).card : F) := by
  classical
  let g : ℕ → F := fun n => if n ∈ A ∧ (n + 78 - (-s).val) % 78 ∈ mask1 then 1 else 0
  calc
    correlation (siteIndicator A) maskIndicator s = ∑ n : I, g n.val := by
      unfold correlation
      apply Finset.sum_congr rfl
      intro n _
      simp only [siteIndicator, maskIndicator, g, neg_shift_index]
      split_ifs <;> simp_all
    _ = ∑ n ∈ Finset.range 78, g n := Fin.sum_univ_eq_sum_range g 78
    _ = ((A ∩ shifted mask1 (-s).val).card : F) := by
      unfold g
      rw [← Finset.sum_filter]
      have hset : (Finset.range 78).filter
          (fun n => n ∈ A ∧ (n + 78 - (-s).val) % 78 ∈ mask1) =
          A ∩ shifted mask1 (-s).val := by
        ext n
        simp [shifted, and_left_comm]
      rw [hset]
      simp

/-- Equality in the translation bound makes the checked mask correlation
26-periodic. -/
theorem tight_correlation_period26 (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j + ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) :
    ∀ s : I, correlation (siteIndicator A) maskIndicator (s + 26) =
      correlation (siteIndicator A) maskIndicator s := by
  intro s
  rw [correlation_eq_overlap, correlation_eq_overlap]
  have h := ClassicalSchur.ChargeTightCorrelation.tight_overlap_period26
    A j hA hclean htight (-(s + 26))
  have hshift : -(s + 26) + 26 = -s := by abel
  rw [hshift] at h
  rw [h]

/-- Under the clean-intersection hypotheses, equality in the 78-cycle
translation bound forces the indicator of the other set to have period 26
or period 3. -/
theorem tight_forces_periodic (A : Finset ℕ) (j : ℕ)
    (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j + ((fullColumns A).filter fun i => fullShift mask1 i t).card)
    (htight : 7 * A.card = 13 * j + 5 * (fullColumns A).card) :
    (∀ n : ℕ, (n + 26) % 78 ∈ A ↔ n % 78 ∈ A) ∨
    (∀ n : ℕ, (n + 3) % 78 ∈ A ↔ n % 78 ∈ A) := by
  have hperiod := tight_correlation_period26 A j hA hclean htight
  have hs : ∀ k : I, transform (siteIndicator A) k ≠ 0 →
      k.val % 3 = 0 ∨ k.val = 26 ∨ k.val = 52 := by
    intro k hk
    by_contra hn
    push Not at hn
    exact hk (mask_periodic_support (siteIndicator A) hperiod k hn)
  have hb : ∀ n : I, siteIndicator A n = 0 ∨ siteIndicator A n = 1 := by
    intro n
    unfold siteIndicator
    split_ifs <;> simp
  have hi : ∀ a b : I, siteIndicator A a = siteIndicator A b →
      (a.val ∈ A ↔ b.val ∈ A) := by
    have hne : (0 : F) ≠ 1 := by decide
    intro a b h
    unfold siteIndicator at h
    split_ifs at h <;> simp_all
  rcases support_boolean_periodic (siteIndicator A) hs hb with h | h
  · left
    intro n
    exact hi _ _ (h n)
  · right
    intro n
    exact hi _ _ (h n)

end ClassicalSchur.ChargeCorrelationBridge
