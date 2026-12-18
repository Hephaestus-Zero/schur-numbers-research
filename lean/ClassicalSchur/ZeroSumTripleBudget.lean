import ClassicalSchur.CleanRowBounds
import ClassicalSchur.StepBall
import ClassicalSchur.TranslationCharge

/-! Counting and endpoint inequalities for task 61 of
`docs/classical-schur-s6/universal-obstruction.md` in the main Schur numbers repository. -/

namespace ClassicalSchur.ZeroSumTripleBudget

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The first coordinates of pairs in `A × B` whose sum is `-t`. -/
def slice (A B : Finset G) (t : G) : Finset G :=
  A.filter fun a => -(a + t) ∈ B

@[simp] theorem mem_slice {A B : Finset G} {t a : G} :
    a ∈ slice A B t ↔ a ∈ A ∧ -(a + t) ∈ B := mem_filter

abbrev count (A B : Finset G) (t : G) : ℕ := (slice A B t).card

/-- Reflect a set through zero. -/
def reflect (B : Finset G) : Finset G := B.map (Equiv.neg G).toEmbedding

omit [DecidableEq G] in
@[simp] theorem mem_reflect {B : Finset G} {x : G} : x ∈ reflect B ↔ -x ∈ B := by
  simp [reflect, Equiv.neg_apply]

theorem slice_eq_inter (A B : Finset G) (t : G) :
    slice A B t = A ∩ StepBall.translate (reflect B) (-t) := by
  ext a
  simp

private theorem count_eq_sum (A B : Finset G) (t : G) :
    count A B t = ∑ a ∈ A, if -(a + t) ∈ B then 1 else 0 := card_filter _ _

/-- Exchanging the first two coordinates preserves the pair count. -/
theorem count_comm (A B : Finset G) (t : G) : count A B t = count B A t := by
  have involution (x : G) : -(-(x + t) + t) = x := by abel
  apply card_bij (fun a _ => -(a + t))
  · intro a ha
    exact mem_slice.mpr ⟨(mem_slice.mp ha).2, (involution a).symm ▸ (mem_slice.mp ha).1⟩
  · intro a _ b _ hab
    exact add_right_cancel (neg_injective hab)
  · intro b hb
    refine ⟨-(b + t), mem_slice.mpr ⟨(mem_slice.mp hb).2, ?_⟩, involution b⟩
    simpa only [involution] using (mem_slice.mp hb).1

/-- The count of zero-sum triples obtained by fixing the third coordinate
can also be obtained by fixing the first coordinate. -/
theorem sum_count_swap (A B S : Finset G) :
    (∑ t ∈ S, count A B t) = ∑ a ∈ A, count S B a := by
  simp only [count_eq_sum]
  rw [sum_comm]
  simp only [add_comm]

/-- All pairs are counted once, at the negative of their sum. -/
theorem sum_count [Fintype G] (A B : Finset G) :
    (∑ t : G, count A B t) = A.card * B.card := by
  rw [sum_count_swap]
  calc
    _ = ∑ _a ∈ A, B.card := by
      apply sum_congr rfl
      intro a _
      rw [count_eq_sum]
      simpa [sub_eq_add_neg, neg_add_rev, add_comm] using
        ((Equiv.subLeft (-a)).sum_comp (fun y => if y ∈ B then 1 else (0 : ℕ))).trans
          (by simp)
    _ = _ := by simp

/-- If the matched parts cannot pair at zero, the zero slice uses only
unmatched sites. The common set of matched sites is closed under negation. -/
theorem slice_zero_eq_unmatched (A B M : Finset G)
    (hM : ∀ x ∈ M, -x ∈ M)
    (hdis : ∀ x ∈ A, x ∈ M → -x ∉ B) :
    slice A B 0 = slice (A \ M) (B \ M) 0 := by
  ext x
  simp only [mem_slice, add_zero, mem_sdiff]
  constructor
  · rintro ⟨ha, hb⟩
    have hxm : x ∉ M := fun hm => hdis x ha hm hb
    have hnxm : -x ∉ M := fun hm => hxm (by simpa using hM (-x) hm)
    exact ⟨⟨ha, hxm⟩, ⟨hb, hnxm⟩⟩
  · rintro ⟨⟨ha, _⟩, ⟨hb, _⟩⟩
    exact ⟨ha, hb⟩

variable [Fintype G]
variable {Q : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]

/-- A column is a fibre of the additive projection. -/
def column (π : G →+ Q) (q : Q) : Finset G :=
  univ.filter fun x => π x = q

/-- Full columns of a finite set, indexed by the projection value. -/
abbrev full (π : G →+ Q) (A : Finset G) : Finset Q :=
  CleanRowBounds.fullColumns univ (column π) A

@[simp] theorem mem_full {π : G →+ Q} {A : Finset G} {q : Q} :
    q ∈ full π A ↔ ∀ x, π x = q → x ∈ A := by
  simp [full, CleanRowBounds.fullColumns, column, Finset.subset_iff]

private theorem full_slice (π : G →+ Q) (A B : Finset G) (t : G) :
    full π (slice A B t) = slice (full π A) (full π B) (π t) := by
  ext q
  simp only [mem_full, mem_slice]
  constructor
  · intro h
    refine ⟨fun x hx => (h x hx).1, fun y hy => ?_⟩
    have hpre : π (-(y + t)) = q := by
      simp only [map_neg, map_add, hy]
      abel
    have hback : -(-(y + t) + t) = y := by abel
    exact hback ▸ (h _ hpre).2
  · rintro ⟨ha, hb⟩ x hx
    exact ⟨ha x hx, hb _ (by simp [hx])⟩

/-- Each pair of full columns aligns in exactly three slices. -/
theorem sum_full_slice (π : G →+ Q) (hπ : ∀ q, (column π q).card = 3)
    (A B : Finset G) :
    (∑ t : G, (full π (slice A B t)).card) = 3 * (full π A).card * (full π B).card := by
  have halign (a b : Q) :
      (univ.filter fun t : G => -(a + π t) = b).card = 3 := by
    have h : (univ.filter fun t : G => -(a + π t) = b) = column π (-(a + b)) := by
      ext t
      simp only [mem_filter, mem_univ, true_and, column]
      constructor <;> intro ht
      · rw [← ht]
        abel
      · rw [ht]
        abel
    rw [h, hπ]
  calc
    _ = ∑ t : G, ∑ a ∈ full π A, ∑ b ∈ full π B, if -(a + π t) = b then 1 else 0 := by
      apply sum_congr rfl
      intro t _
      rw [full_slice]
      change count (full π A) (full π B) (π t) = _
      rw [count_eq_sum]
      apply sum_congr rfl
      intro a _
      simp
    _ = _ := TranslationCharge.alignment_count univ (full π A) (full π B)
      (fun t a b => -(a + π t) = b) 3 (fun a _ b _ => halign a b)

/-- Full fibres are disjoint, so every full column uses three sites. -/
theorem full_card_bound (π : G →+ Q) (hπ : ∀ q, (column π q).card = 3)
    (A : Finset G) : 3 * (full π A).card ≤ A.card := by
  have hdis : (↑(full π A) : Set Q).PairwiseDisjoint (column π) := by
    intro a _ b _ hab
    change Disjoint (column π a) (column π b)
    rw [Finset.disjoint_left]
    intro x ha hb
    simp only [column, mem_filter, mem_univ, true_and] at ha hb
    exact hab (ha.symm.trans hb)
  have hsub : (full π A).biUnion (column π) ⊆ A := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hx
    exact mem_full.mp hq x (by simpa [column] using hxq)
  have hc := card_le_card hsub
  rwa [card_biUnion hdis, sum_congr rfl (fun q _ => hπ q), sum_const, smul_eq_mul,
    mul_comm] at hc

omit [DecidableEq G] [Fintype Q] in
/-- For a surjective projection all columns have the size of its kernel. -/
theorem column_card_eq_zero (π : G →+ Q) (hπ : Function.Surjective π) (q : Q) :
    (column π q).card = (column π 0).card := by
  obtain ⟨t, rfl⟩ := hπ q
  have heq : column π (π t) = StepBall.translate (column π 0) t := by
    ext x
    simp [column, sub_eq_zero]
  rw [heq, StepBall.translate, card_map]

/-- The projection with column spacing 182 in the 546-cycle. -/
def projection546 : ZMod 546 →+ ZMod 182 :=
  (ZMod.castHom (show 182 ∣ 546 by decide) (ZMod 182)).toAddMonoidHom

theorem column546_card (q : ZMod 182) : (column projection546 q).card = 3 := by
  rw [column_card_eq_zero projection546]
  · have hzero : column projection546 0 = {0, 182, 364} := by
      ext x
      simp only [column, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      have hval : (projection546 x).val = x.val % 182 := by
        change (ZMod.cast x : ZMod 182).val = _
        rw [ZMod.cast_eq_val, ZMod.val_natCast]
      constructor
      · intro hx
        have hxmod : x.val % 182 = 0 :=
          hval.symm.trans (congrArg ZMod.val hx)
        have hxlt := x.val_lt
        have hxvalues : x.val = 0 ∨ x.val = 182 ∨ x.val = 364 := by omega
        rcases hxvalues with hxv | hxv | hxv
        · exact Or.inl (ZMod.val_injective 546 hxv)
        · exact Or.inr (Or.inl (ZMod.val_injective 546 hxv))
        · exact Or.inr (Or.inr (ZMod.val_injective 546 hxv))
      · rintro (rfl | rfl | rfl) <;> decide
    rw [hzero]
    decide
  · exact ZMod.castHom_surjective (show 182 ∣ 546 by decide)

/-- Summing the size-minus-full-column cap over every shift bounds both charged products. -/
theorem translation_charge_bound (π : G →+ Q) (hπ : ∀ q, (column π q).card = 3)
    (A B : Finset G) (R : ℕ)
    (hcap : ∀ t, count A B t - (full π (slice A B t)).card ≤ R) :
    A.card * B.card - 3 * (full π A).card * (full π B).card ≤ Fintype.card G * R ∧
      (A.card - (full π A).card) * B.card ≤ Fintype.card G * R ∧
      A.card * (B.card - (full π B).card) ≤ Fintype.card G * R := by
  have hsum : A.card * B.card ≤ Fintype.card G * R +
      3 * (full π A).card * (full π B).card := by
    calc
      _ = ∑ t : G, count A B t := (sum_count A B).symm
      _ ≤ ∑ t : G, (R + (full π (slice A B t)).card) :=
        sum_le_sum fun t _ => by specialize hcap t; omega
      _ = _ := by rw [sum_add_distrib, sum_full_slice π hπ]; simp
  refine ⟨Nat.sub_le_of_le_add (by simpa [add_comm] using hsum), ?_, ?_⟩
  · have h := (Nat.mul_le_mul_left (full π A).card (full_card_bound π hπ B))
    rw [← Nat.mul_assoc, Nat.mul_comm _ 3] at h
    rw [Nat.sub_mul]
    omega
  · have h := Nat.mul_le_mul_right (full π B).card (full_card_bound π hπ A)
    rw [Nat.mul_sub]
    omega

/-- Reflection negates the full column indices. -/
theorem full_reflect (π : G →+ Q) (B : Finset G) :
    full π (reflect B) = reflect (full π B) := by
  ext q
  simp only [mem_full, mem_reflect]
  constructor
  · intro h x hx
    simpa using h (-x) (by simp [hx])
  · intro h x hx
    exact h (-x) (by simp [hx])

omit [Fintype G] in
private theorem slice_reflect_eq_inter (A B : Finset G) (t : G) :
    slice A (reflect B) t = A ∩ StepBall.translate B (-t) := by
  ext x
  simp

/-- The exact total of full columns across every ordinary translate. -/
theorem sum_full_intersection (π : G →+ Q) (hπ : ∀ q, (column π q).card = 3)
    (A B : Finset G) :
    (∑ t : G, (full π (A ∩ StepBall.translate B t)).card) =
      3 * (full π A).card * (full π B).card := by
  calc
    _ = ∑ t : G, (full π (A ∩ StepBall.translate B (-t))).card :=
      (Equiv.sum_comp (Equiv.neg G) (fun t => (full π (A ∩ StepBall.translate B t)).card)).symm
    _ = ∑ t : G, (full π (slice A (reflect B) t)).card := by
      simp only [slice_reflect_eq_inter]
    _ = _ := by rw [sum_full_slice π hπ, full_reflect]; simp [reflect]

/-- The charged products for intersections with ordinary translates.
`F` may be any upper bound on the full columns of the translated set. -/
theorem translation_intersection_charge_bound (π : G →+ Q)
    (hπ : ∀ q, (column π q).card = 3) (A B : Finset G) (R F : ℕ)
    (hF : (full π B).card ≤ F)
    (hcap : ∀ t, (A ∩ StepBall.translate B t).card -
      (full π (A ∩ StepBall.translate B t)).card ≤ R) :
    A.card * B.card - 3 * (full π A).card * (full π B).card ≤ Fintype.card G * R ∧
      (A.card - (full π A).card) * B.card ≤ Fintype.card G * R ∧
      A.card * (B.card - F) ≤ Fintype.card G * R := by
  obtain ⟨hraw, hA, hB⟩ := translation_charge_bound π hπ A (reflect B) R
    (fun t => by simpa only [count, slice_reflect_eq_inter] using hcap (-t))
  rw [full_reflect π B] at hraw hB
  simp only [reflect, card_map] at hraw hA hB
  exact ⟨hraw, hA, (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hF _)).trans hB⟩

/-- Inputs for one outsider's contribution to the box bound. -/
structure Outsider where
  sites : ℕ
  sizeWithB : ℕ
  sizeWithA : ℕ
  chargeWithB : ℕ
  chargeWithA : ℕ
  columnsWithB : ℕ
  columnsWithA : ℕ

/-- The best of the bounds obtained by fixing a coordinate. -/
def Outsider.budget (o : Outsider) (R x y : ℕ) : ℕ :=
  min (o.sites * R) <|
  min (x * o.sizeWithB) <|
  min (y * o.sizeWithA) <|
  min (x * o.chargeWithB + o.columnsWithB) (y * o.chargeWithA + o.columnsWithA)

omit [Fintype G] in
private theorem count_mono_left {S E B : Finset G} (hSE : S ⊆ E) (t : G) :
    count S B t ≤ count E B t :=
  card_le_card fun _ ha => mem_slice.mpr ⟨hSE (mem_slice.mp ha).1, (mem_slice.mp ha).2⟩

omit [Fintype G] in
private theorem sum_count_le (S E B T : Finset G) (hSE : S ⊆ E) (K : ℕ)
    (hcap : ∀ t ∈ T, count E B t ≤ K) :
    (∑ t ∈ T, count S B t) ≤ T.card * K := by
  calc
    _ ≤ ∑ _t ∈ T, K := sum_le_sum fun t ht => (count_mono_left hSE t).trans (hcap t ht)
    _ = _ := by simp

private theorem sum_count_le_charge (π : G →+ Q) (hπ : ∀ q, (column π q).card = 3)
    (S E B T : Finset G) (hSE : S ⊆ E) (J F : ℕ)
    (hcap : ∀ t ∈ T, count E B t - (full π (slice E B t)).card ≤ J)
    (hF : 3 * (full π E).card * (full π B).card ≤ F) :
    (∑ t ∈ T, count S B t) ≤ T.card * J + F := by
  calc
    _ ≤ ∑ t ∈ T, (J + (full π (slice E B t)).card) := by
      refine sum_le_sum fun t ht => (count_mono_left hSE t).trans ?_
      specialize hcap t ht
      omega
    _ = T.card * J + ∑ t ∈ T, (full π (slice E B t)).card := by
      rw [sum_add_distrib]
      simp
    _ ≤ _ := by
      refine Nat.add_le_add_left (le_trans ?_ hF) _
      rw [← sum_full_slice π hπ]
      exact sum_le_sum_of_subset (subset_univ _)

/-- Bounds from fixing the outsider, the first class, or the second class.
The local size and charge caps apply to intersections with the enlarged
outsider class `E`; its selected sites `S` may be a smaller set. -/
theorem outsider_budget (π : G →+ Q) (hπ : ∀ q, (column π q).card = 3)
    (A B S E : Finset G) (hSE : S ⊆ E) (o : Outsider) (R : ℕ)
    (rate : G → ℕ) (hS : S.card = o.sites)
    (hlocal : ∀ t ∈ S, rate t ≤ R ∧ rate t ≤ count A B t)
    (hsizeB : ∀ t ∈ A, count E B t ≤ o.sizeWithB)
    (hsizeA : ∀ t ∈ B, count E A t ≤ o.sizeWithA)
    (hchargeB : ∀ t ∈ A, count E B t - (full π (slice E B t)).card ≤ o.chargeWithB)
    (hchargeA : ∀ t ∈ B, count E A t - (full π (slice E A t)).card ≤ o.chargeWithA)
    (hfullB : 3 * (full π E).card * (full π B).card ≤ o.columnsWithB)
    (hfullA : 3 * (full π E).card * (full π A).card ≤ o.columnsWithA) :
    (∑ t ∈ S, rate t) ≤ o.budget R A.card B.card := by
  have hB : (∑ t ∈ S, rate t) ≤ ∑ a ∈ A, count S B a := by
    rw [← sum_count_swap]
    exact sum_le_sum fun t ht => (hlocal t ht).2
  have hA : (∑ t ∈ S, rate t) ≤ ∑ b ∈ B, count S A b := by
    rw [← sum_count_swap]
    exact sum_le_sum fun t ht => (hlocal t ht).2.trans (count_comm A B t).le
  have hR : (∑ t ∈ S, rate t) ≤ o.sites * R := by
    simpa [← hS] using sum_le_sum (fun t ht => (hlocal t ht).1)
  exact le_min hR <|
    le_min (hB.trans (sum_count_le S E B A hSE _ hsizeB)) <|
    le_min (hA.trans (sum_count_le S E A B hSE _ hsizeA)) <|
    le_min (hB.trans (sum_count_le_charge π hπ S E B A hSE _ _ hchargeB hfullB))
      (hA.trans (sum_count_le_charge π hπ S E A B hSE _ _ hchargeA hfullA))

/-- The omitted nonzero shifts contribute their rate cap, while the
selected disjoint sets contribute their respective outsider bounds. -/
theorem disjoint_budget {ι : Type*} (A B : Finset G) (I : Finset ι)
    (S : ι → Finset G) (o : ι → Outsider) (R Z F : ℕ) (rate charge : G → ℕ)
    (hdis : (↑I : Set ι).PairwiseDisjoint S)
    (hS : ∀ i ∈ I, (S i).card = (o i).sites)
    (h0 : ∀ i ∈ I, 0 ∉ S i) (hzero : rate 0 ≤ Z)
    (hnz : ∀ t ≠ 0, rate t ≤ R) (hcharge : (∑ t : G, charge t) ≤ F)
    (hsplit : ∀ t, count A B t ≤ rate t + charge t)
    (hbudget : ∀ i ∈ I, (∑ t ∈ S i, rate t) ≤ (o i).budget R A.card B.card) :
    (∑ i ∈ I, (o i).sites) ≤ Fintype.card G - 1 ∧
      A.card * B.card ≤ (Fintype.card G - 1 - ∑ i ∈ I, (o i).sites) * R + Z + F +
        ∑ i ∈ I, (o i).budget R A.card B.card := by
  classical
  let U := I.biUnion S
  let T := (univ : Finset G).erase 0
  have hUT : U ⊆ T := by
    intro t ht
    obtain ⟨i, hi, ht⟩ := mem_biUnion.mp ht
    exact mem_erase.mpr ⟨fun h => h0 i hi (h ▸ ht), mem_univ _⟩
  have hT : T.card = Fintype.card G - 1 := by simp [T]
  have hU : U.card = ∑ i ∈ I, (o i).sites := by
    rw [card_biUnion hdis]
    exact sum_congr rfl hS
  refine ⟨by simpa [hU, hT] using card_le_card hUT, ?_⟩
  have hR : (∑ t ∈ T \ U, rate t) ≤ (T.card - U.card) * R := by
    rw [← card_sdiff_of_subset hUT]
    calc
      _ ≤ ∑ _t ∈ T \ U, R := sum_le_sum fun t ht => hnz t (mem_erase.mp (mem_sdiff.mp ht).1).1
      _ = _ := by simp
  have hV : (∑ t ∈ U, rate t) ≤ ∑ i ∈ I, (o i).budget R A.card B.card := by
    rw [sum_biUnion hdis]
    exact sum_le_sum hbudget
  have hsum : (∑ t : G, rate t) =
      (∑ t ∈ T \ U, rate t) + (∑ t ∈ U, rate t) + rate 0 := by
    rw [sum_sdiff hUT]
    exact (sum_erase_add _ _ (mem_univ _)).symm
  have hab := sum_le_sum (fun t (_ : t ∈ univ) => hsplit t)
  rw [sum_count, sum_add_distrib, hsum] at hab
  rw [hT, hU] at hR
  omega

private theorem scale_affine {n m : ℕ} (hnm : n ≤ m) (a b : ℕ) :
    n * (m * a + b) ≤ m * (n * a + b) := by
  simp only [mul_add, ← mul_assoc]
  rw [mul_comm n m]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right b hnm) _

private theorem Outsider.scale_left (o : Outsider) (R y : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    n * o.budget R m y ≤ m * o.budget R n y := by
  simp only [Outsider.budget, mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact min_le_min (Nat.mul_le_mul_right _ hnm) <|
    min_le_min (by rw [mul_left_comm n m]) <|
    min_le_min (Nat.mul_le_mul_right _ hnm) <|
    min_le_min (scale_affine hnm _ _) (Nat.mul_le_mul_right _ hnm)

private theorem Outsider.scale_right (o : Outsider) (R x : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    n * o.budget R x m ≤ m * o.budget R x n := by
  simp only [Outsider.budget, mul_min_of_nonneg _ _ (Nat.zero_le _)]
  exact min_le_min (Nat.mul_le_mul_right _ hnm) <|
    min_le_min (Nat.mul_le_mul_right _ hnm) <|
    min_le_min (by rw [mul_left_comm n m]) <|
    min_le_min (Nat.mul_le_mul_right _ hnm) (scale_affine hnm _ _)

private theorem scale_sum {ι : Type*} (I : Finset ι) {n m : ℕ} (hnm : n ≤ m)
    (C : ℕ) (f g : ι → ℕ) (hfg : ∀ i ∈ I, n * f i ≤ m * g i) :
    n * (C + ∑ i ∈ I, f i) ≤ m * (C + ∑ i ∈ I, g i) := by
  rw [mul_add, mul_add, mul_sum, mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_right C hnm) (sum_le_sum hfg)

private theorem le_of_scaled_bound {n m d M N : ℕ} (hnm : n ≤ m)
    (hM : m * d ≤ M) (hMN : n * M ≤ m * N) : n * d ≤ N := by
  by_cases hm : 0 < m
  · apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, mul_comm m n, mul_assoc]
    exact (Nat.mul_le_mul_left n hM).trans hMN
  · have hn : n = 0 := by omega
    simp [hn]

/-- For fixed outsider parameters and fixed nonnegative constant part `C`,
passing at larger endpoints implies passing at smaller endpoints. The
contrapositive permits rejection of a box at its lower endpoints. -/
theorem fits_of_fits {ι : Type*} (I : Finset ι) (o : ι → Outsider) (R C : ℕ)
    {x x' y y' : ℕ} (hx : x ≤ x') (hy : y ≤ y')
    (hfit : x' * y' ≤ C + ∑ i ∈ I, (o i).budget R x' y') :
    x * y ≤ C + ∑ i ∈ I, (o i).budget R x y := by
  have hleft : x * y' ≤ C + ∑ i ∈ I, (o i).budget R x y' :=
    le_of_scaled_bound hx hfit (scale_sum I hx C _ _ fun i _ => (o i).scale_left R y' hx)
  rw [mul_comm]
  rw [mul_comm] at hleft
  exact le_of_scaled_bound hy hleft (scale_sum I hy C _ _ fun i _ => (o i).scale_right R x hy)

end ClassicalSchur.ZeroSumTripleBudget
