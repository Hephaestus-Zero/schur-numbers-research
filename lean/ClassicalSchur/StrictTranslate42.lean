import Mathlib

/-!
The strict translation estimate in the main Schur numbers repository,
`docs/audits/s6-early-witness-2026-12-17/four-cap.md`, and the index-4 mask.
The only finite data needed for the rank check are a scaled inverse column.
No assignment enumeration or reduction to five supports is asserted here.
-/

namespace ClassicalSchur.StrictTranslate42

open Matrix
open Finset

/-- Shift the marked sites by `t` in the 42-cycle. -/
def translate (P : Finset (Fin 42)) (t : Fin 42) : Finset (Fin 42) :=
  univ.filter fun x => x - t ∈ P

/-- Rows are translates and columns are sites. -/
def incidence (P : Finset (Fin 42)) : Matrix (Fin 42) (Fin 42) ℚ :=
  circulant fun i => if -i ∈ P then 1 else 0

lemma incidence_apply (P : Finset (Fin 42)) (t x : Fin 42) :
    incidence P t x = if x - t ∈ P then 1 else 0 := by
  simp [incidence, neg_sub]

private lemma overlap_filter (P A : Finset (Fin 42)) (t : Fin 42) :
    A ∩ translate P t = A.filter (fun x => x - t ∈ P) := by
  ext
  simp [translate]

private lemma translate_card (P : Finset (Fin 42)) (t : Fin 42) :
    (translate P t).card = P.card := by
  unfold translate
  rw [card_filter]
  exact ((Equiv.subRight t).sum_comp (fun x => if x ∈ P then 1 else (0 : ℕ))).trans
    (by simp)

private lemma total_overlap (P A : Finset (Fin 42)) :
    ∑ t, (A ∩ translate P t).card = A.card * P.card := by
  simp_rw [overlap_filter, card_filter]
  rw [sum_comm]
  have h (x : Fin 42) : (∑ t, if x - t ∈ P then 1 else (0 : ℕ)) = P.card := by
    exact ((Equiv.subLeft x).sum_comp (fun y => if y ∈ P then 1 else (0 : ℕ))).trans
      (by simp)
  simp [h]

private def indicator (A : Finset (Fin 42)) (x : Fin 42) : ℚ :=
  if x ∈ A then 1 else 0

private lemma mul_indicator (P A : Finset (Fin 42)) (t : Fin 42) :
    (incidence P *ᵥ indicator A) t = ((A ∩ translate P t).card : ℚ) := by
  rw [mulVec, dotProduct, overlap_filter, ← sum_boole]
  conv_rhs => rw [← filter_mem_eq_of_subset (subset_univ A), sum_filter]
  apply sum_congr rfl
  intro x _
  simp [incidence_apply, indicator, mul_ite]

/-- A nonempty proper set exceeds its mean overlap at some shift. -/
theorem strict_overlap (P A : Finset (Fin 42)) (hp : P.card = 21)
    (hinv : IsUnit (incidence P)) (hne : A.Nonempty) (hproper : A ≠ univ) :
    ∃ t, A.card < 2 * (A ∩ translate P t).card := by
  by_contra! h
  have heq : ∀ t, 2 * (A ∩ translate P t).card = A.card := by
    have hsum : ∑ t, 2 * (A ∩ translate P t).card = ∑ _t : Fin 42, A.card := by
      rw [← mul_sum, total_overlap, hp, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      omega
    exact fun t => (sum_eq_sum_iff_of_le (fun i _ => h i)).mp hsum t (mem_univ t)
  have he : (2 : ℚ) • indicator A = ((A.card : ℚ) / 21) • indicator univ := by
    apply mulVec_injective_of_isUnit hinv
    rw [mulVec_smul, mulVec_smul]
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, mul_indicator, univ_inter, translate_card, hp]
    have ht : (2 : ℚ) * (A ∩ translate P t).card = A.card := by exact_mod_cast heq t
    rw [ht]
    norm_num
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ A := by
    by_contra! hc
    exact hproper (eq_univ_of_forall hc)
  have hx' := congrFun he x
  have hy' := congrFun he y
  simp [indicator, hx, hy] at hx' hy'
  linarith

/-- The integer form of the strict estimate for a uniform budget. -/
theorem card_le (P A : Finset (Fin 42)) (hp : P.card = 21)
    (hinv : IsUnit (incidence P)) (hne : A.Nonempty) (hproper : A ≠ univ)
    (j : ℕ) (hcap : ∀ t, (A ∩ translate P t).card ≤ j) :
    A.card ≤ 2 * j - 1 := by
  obtain ⟨t, ht⟩ := strict_overlap P A hp hinv hne hproper
  have := hcap t
  omega

/-- Index 4, with bit 0 marking site 0. -/
def index4 : Finset (Fin 42) :=
  univ.filter fun x => Nat.testBit 1274073764571 x.val

theorem index4_card : index4.card = 21 := by
  unfold index4
  rw [card_filter, ← List.sum_ofFn]
  decide +kernel

/-- Integer numerator of the first column of the inverse, with common
denominator 69840729. -/
private def coeff (j : Fin 42) : ℤ :=
  ([-2222433, 516989, -13568964, 4187684, 12819111, -1717936,
    14165001, 5650544, -2918940, -2018635, -11659602, -1552687,
    -9143739, -631627, 13478196, 516989, -2740944, 4187684,
    10653507, -1717936, 629976, 5650544, -211935, -2018635,
    -12201003, -1552687, 4932687, -631627, -3305235, 516989,
    14583888, 4187684, -20747751, -1717936, -21026064, 5650544,
    4119273, -2018635, 14869047, -1552687, -481323, -631627] : List ℤ)[j.val]?.getD 0

private theorem check_column : ∀ i : Fin 42,
    (List.ofFn fun j : Fin 42 =>
      if Nat.testBit 1274073764571 (j - i).val then coeff j else 0).sum =
    if i = 0 then 69840729 else 0 := by
  decide +kernel

/-- The column identity gives a right inverse by cyclic symmetry. -/
theorem index4_invertible : IsUnit (incidence index4) := by
  let v : Fin 42 → ℚ := fun j => coeff j
  have h : incidence index4 *ᵥ v = (69840729 : ℚ) • Pi.single 0 1 := by
    funext i
    have hc := check_column i
    rw [List.sum_ofFn] at hc
    have hc' := congrArg (Int.cast : ℤ → ℚ) hc
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_ofNat] at hc'
    simpa [mulVec, dotProduct, incidence_apply, index4, v, ite_mul, Pi.single_apply] using hc'
  apply isUnit_iff_exists_inv.mpr
  refine ⟨circulant ((69840729 : ℚ)⁻¹ • v), ?_⟩
  unfold incidence at h ⊢
  rw [circulant_mul, mulVec_smul, h, inv_smul_smul₀ (by norm_num), circulant_single_one]

/-- Strict overlap for the explicit mask, with no rank hypothesis. -/
theorem index4_strict_overlap (A : Finset (Fin 42)) (hne : A.Nonempty) (hproper : A ≠ univ) :
    ∃ t, A.card < 2 * (A ∩ translate index4 t).card :=
  strict_overlap index4 A index4_card index4_invertible hne hproper

/-- Strict budget bound for the explicit mask, with no rank hypothesis. -/
theorem index4_card_le (A : Finset (Fin 42)) (hne : A.Nonempty) (hproper : A ≠ univ)
    (j : ℕ) (hcap : ∀ t, (A ∩ translate index4 t).card ≤ j) :
    A.card ≤ 2 * j - 1 :=
  card_le index4 A index4_card index4_invertible hne hproper j hcap

end ClassicalSchur.StrictTranslate42
