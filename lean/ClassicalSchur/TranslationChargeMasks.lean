import ClassicalSchur.TranslationCharge

/-! Concrete marks used in the 78-cycle translation-charge argument.
These finite checks do not establish the clean-set or search hypotheses. -/
namespace ClassicalSchur.TranslationChargeMasks

def mask0 : Finset ℕ := {0,1,2,3,10,11,12,13,14,15,16,17,21,22,23,24,25,26,27,28,38,39,40,41,42,49,50,51,52,53,63,64,65,66,67,68,69,70,74,75,76,77}
def mask1 : Finset ℕ := {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,27,28,29,30,31,35,36,37,38,39,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,77}

def fullColumns (P : Finset ℕ) : Finset ℕ :=
  (Finset.range 26).filter fun i => i ∈ P ∧ i+26 ∈ P ∧ i+52 ∈ P

theorem mask0_card : mask0.card = 42 := by decide
theorem mask1_card : mask1.card = 42 := by decide
theorem mask0_full : (fullColumns mask0).card = 10 := by decide
theorem mask1_full : (fullColumns mask1).card = 10 := by decide

/-- For `i < 26` and `t < 78`, column `i` is full in the translated mask. -/
def fullShift (P : Finset ℕ) (i t : ℕ) : Prop :=
  (i + 78 - t) % 78 ∈ P ∧ (i + 26 + 78 - t) % 78 ∈ P ∧
    (i + 52 + 78 - t) % 78 ∈ P

instance (P : Finset ℕ) (i t : ℕ) : Decidable (fullShift P i t) := by
  unfold fullShift
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask0_alignment : ∀ i ∈ Finset.range 26,
    ((Finset.range 78).filter (fullShift mask0 i)).card = 30 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask1_alignment : ∀ i ∈ Finset.range 26,
    ((Finset.range 78).filter (fullShift mask1 i)).card = 30 := by decide

/-- Every full column of `A` contributes 30 times to the total count of
columns simultaneously full in `A` and a shifted copy of the mask. -/
theorem total_full_shifts (P A : Finset ℕ)
    (hcover : ∀ i ∈ Finset.range 26,
      ((Finset.range 78).filter (fullShift P i)).card = 30) :
    (∑ t ∈ Finset.range 78, ((fullColumns A).filter fun i => fullShift P i t).card) =
      30 * (fullColumns A).card := by
  classical
  have hc : ∀ i ∈ fullColumns A,
      ((Finset.range 78).filter (fullShift P i)).card = 30 := by
    intro i hi
    exact hcover i (Finset.mem_filter.mp hi).1
  calc
    _ = ∑ t ∈ Finset.range 78, ∑ i ∈ fullColumns A,
        if fullShift P i t then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.sum_filter]
      simp
    _ = ∑ i ∈ fullColumns A, ∑ t ∈ Finset.range 78,
        if fullShift P i t then 1 else 0 := Finset.sum_comm
    _ = ∑ _i ∈ fullColumns A, 30 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_filter]
      simpa using hc i hi
    _ = _ := by simp [Nat.mul_comm]

theorem mask0_total_full_shifts (A : Finset ℕ) :
    (∑ t ∈ Finset.range 78, ((fullColumns A).filter fun i => fullShift mask0 i t).card) =
      30 * (fullColumns A).card := total_full_shifts mask0 A mask0_alignment

theorem mask1_total_full_shifts (A : Finset ℕ) :
    (∑ t ∈ Finset.range 78, ((fullColumns A).filter fun i => fullShift mask1 i t).card) =
      30 * (fullColumns A).card := total_full_shifts mask1 A mask1_alignment

/-- Cyclic translation of `P` when `t < 78`; the natural subtraction
is not a cyclic translation for arbitrary larger `t`. -/
def shifted (P : Finset ℕ) (t : ℕ) : Finset ℕ :=
  (Finset.range 78).filter fun i => (i + 78 - t) % 78 ∈ P

/-- The charged columns are exactly the full columns of the intersection. -/
theorem intersection_fullColumns (P A : Finset ℕ) (t : ℕ) :
    fullColumns (A ∩ shifted P t) =
      (fullColumns A).filter fun i => fullShift P i t := by
  classical
  ext i
  simp only [Finset.mem_filter]
  unfold fullColumns shifted fullShift
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
  constructor
  · rintro ⟨hi, ⟨ha, _, hp⟩, ⟨hb, _, hq⟩, hc, _, hr⟩
    exact ⟨⟨hi, ha, hb, hc⟩, hp, hq, hr⟩
  · rintro ⟨⟨hi, ha, hb, hc⟩, hp, hq, hr⟩
    exact ⟨hi, ⟨ha, by omega, hp⟩, ⟨hb, by omega, hq⟩, hc, by omega, hr⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask0_coverage : ∀ i ∈ Finset.range 78,
    ((Finset.range 78).filter fun t => i ∈ shifted mask0 t).card = 42 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem mask1_coverage : ∀ i ∈ Finset.range 78,
    ((Finset.range 78).filter fun t => i ∈ shifted mask1 t).card = 42 := by decide

/-- The charge is the number of columns simultaneously full in `A` and
the translated mask. The clean-intersection hypothesis is a separate input. -/
theorem charge78 (P A : Finset ℕ) (j : ℕ) (hA : A ⊆ Finset.range 78)
    (hcover : ∀ i ∈ Finset.range 78,
      ((Finset.range 78).filter fun t => i ∈ shifted P t).card = 42)
    (halign : ∀ i ∈ Finset.range 26,
      ((Finset.range 78).filter (fullShift P i)).card = 30)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted P t).card ≤ j + ((fullColumns A).filter fun i => fullShift P i t).card) :
    7 * A.card ≤ 13 * j + 5 * (fullColumns A).card := by
  have h := ClassicalSchur.TranslationCharge.indexed_charge_bound
    (Finset.range 78) A (shifted P)
    (fun t => ((fullColumns A).filter fun i => fullShift P i t).card) 42 j
    (fun i hi => hcover i (hA hi)) hclean
  have hc := total_full_shifts P A halign
  rw [hc] at h
  simp only [Finset.card_range] at h
  omega

theorem mask0_charge78 (A : Finset ℕ) (j : ℕ) (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask0 t).card ≤ j + ((fullColumns A).filter fun i => fullShift mask0 i t).card) :
    7 * A.card ≤ 13 * j + 5 * (fullColumns A).card :=
  charge78 mask0 A j hA mask0_coverage mask0_alignment hclean

theorem mask1_charge78 (A : Finset ℕ) (j : ℕ) (hA : A ⊆ Finset.range 78)
    (hclean : ∀ t ∈ Finset.range 78,
      (A ∩ shifted mask1 t).card ≤ j + ((fullColumns A).filter fun i => fullShift mask1 i t).card) :
    7 * A.card ≤ 13 * j + 5 * (fullColumns A).card :=
  charge78 mask1 A j hA mask1_coverage mask1_alignment hclean

end ClassicalSchur.TranslationChargeMasks
