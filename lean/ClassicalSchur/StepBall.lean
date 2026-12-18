import Mathlib

/-! Translate deficits and the walk bound of task 60 in the main repository's
`docs/classical-schur-s6/universal-obstruction.md`. -/

namespace ClassicalSchur.StepBall

open Finset
open scoped BigOperators

variable {G : Type*} [AddCommGroup G]

/-- Translate a finite set by adding a fixed step. -/
def translate (Y : Finset G) (t : G) : Finset G :=
  Y.map (Equiv.addRight t).toEmbedding

@[simp] theorem mem_translate {Y : Finset G} {t x : G} :
    x ∈ translate Y t ↔ x - t ∈ Y := by
  rw [translate, mem_map]
  change (∃ y ∈ Y, y + t = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa
  · intro hx
    exact ⟨x - t, hx, sub_add_cancel _ _⟩

@[simp] theorem translate_zero (Y : Finset G) : translate Y 0 = Y := by
  ext x
  simp

theorem translate_translate (Y : Finset G) (s t : G) :
    translate (translate Y s) t = translate Y (s + t) := by
  ext x
  simp only [mem_translate]
  rw [sub_sub, add_comm]

variable [DecidableEq G]

private theorem card_translate_sdiff (Y Z : Finset G) (t : G) :
    ((translate Y t) \ (translate Z t)).card = (Y \ Z).card := by
  rw [translate, translate, ← Finset.map_sdiff, card_map]

/-- Number of occupied sites whose predecessor by the step is absent. -/
def deficit (Y : Finset G) (t : G) : ℕ :=
  (Y \ translate Y t).card

theorem deficit_add_overlap (Y : Finset G) (t : G) :
    deficit Y t + (Y ∩ translate Y t).card = Y.card := by
  rw [deficit, card_sdiff, inter_comm]
  exact Nat.sub_add_cancel (card_le_card inter_subset_left)

@[simp] theorem deficit_zero (Y : Finset G) : deficit Y 0 = 0 := by
  simp [deficit]

@[simp] theorem deficit_neg (Y : Finset G) (t : G) :
    deficit Y (-t) = deficit Y t := by
  have hc : ((translate Y t) \ Y).card = deficit Y (-t) := by
    simpa [translate_translate, deficit] using card_translate_sdiff Y (translate Y (-t)) t
  rw [← hc, deficit, card_sdiff, card_sdiff, inter_comm Y]
  simp [translate]

/-- A missing predecessor over two steps is missing at one of the two legs. -/
theorem deficit_add_le (Y : Finset G) (s t : G) :
    deficit Y (s + t) ≤ deficit Y s + deficit Y t := by
  have hs : Y \ translate Y (s + t) ⊆
      (Y \ translate Y s) ∪ (translate Y s \ translate Y (s + t)) := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨hx, hst⟩
    by_cases h : x ∈ translate Y s
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, hst⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  have ht : (translate Y s \ translate Y (s + t)).card = deficit Y t := by
    simpa [translate_translate, add_comm t s, deficit] using
      card_translate_sdiff Y (translate Y t) s
  calc
    deficit Y (s + t) ≤
        ((Y \ translate Y s) ∪ (translate Y s \ translate Y (s + t))).card :=
      card_le_card hs
    _ ≤ deficit Y s + (translate Y s \ translate Y (s + t)).card := card_union_le _ _
    _ = deficit Y s + deficit Y t := by rw [ht]

variable {ι : Type*} [Fintype ι]

/-- The number of missing neighbours over the two directions of each generator. -/
def signedMisses (Y : Finset G) (d : ι → G) (x : G) : ℕ :=
  ∑ i, ((if x - d i ∈ Y then 0 else 1) + (if x + d i ∈ Y then 0 else 1))

/-- The number of occupied signed neighbour slots at a pivot. -/
def signedHits (Y : Finset G) (d : ι → G) (x : G) : ℕ :=
  ∑ i, ((if x - d i ∈ Y then 1 else 0) + (if x + d i ∈ Y then 1 else 0))

theorem signedMisses_add_signedHits (Y : Finset G) (d : ι → G) (x : G) :
    signedMisses Y d x + signedHits Y d x = 2 * Fintype.card ι := by
  unfold signedMisses signedHits
  rw [← sum_add_distrib]
  calc
    _ = ∑ _ : ι, (2 : ℕ) := by
      apply sum_congr rfl
      intro i _
      split_ifs <;> decide
    _ = _ := by simp [mul_comm]

/-- A pivot cover bounds the signed misses by its unused capacity. The
cover inequality accounts for the pivot itself and the matched children. -/
theorem signedMisses_le_pivot_slack (Y : Finset G) (d : ι → G) (x : G) (m cap : ℕ)
    (hcover : m ≤ 1 + signedHits Y d x + cap) :
    signedMisses Y d x ≤ 1 + 2 * Fintype.card ι + cap - m := by
  have := signedMisses_add_signedHits Y d x
  omega

/-- When testing charge with the column step omitted, a full pivot
column can be charged at most two sites. In an incomplete column there
are at most two sites including the pivot. The resulting allowance
for the omitted step and the pivot together is two. -/
theorem signedMisses_le_charge_slack (Y : Finset G) (d : ι → G) (x : G)
    (charge cap columnSites columnSaving : ℕ)
    (hcover : charge + columnSaving ≤ signedHits Y d x + cap + columnSites)
    (hcol : columnSites ≤ 2 + columnSaving) :
    signedMisses Y d x ≤ 2 + 2 * Fintype.card ι + cap - charge := by
  have := signedMisses_add_signedHits Y d x
  omega

private theorem deficit_eq_sum (Y : Finset G) (t : G) :
    deficit Y t = ∑ x ∈ Y, if x - t ∈ Y then 0 else 1 := by
  have hh : Y \ translate Y t = Y.filter (fun x => x - t ∉ Y) := by
    ext x
    simp
  rw [deficit, hh, card_filter]
  apply sum_congr rfl
  intro x _
  split_ifs <;> simp_all

/-- Count the same signed misses by generator and by pivot. -/
theorem sum_signedMisses (Y : Finset G) (d : ι → G) :
    (∑ x ∈ Y, signedMisses Y d x) = 2 * ∑ i, deficit Y (d i) := by
  unfold signedMisses
  rw [sum_comm]
  simp_rw [sum_add_distrib, ← sub_neg_eq_add, ← deficit_eq_sum, deficit_neg]
  rw [two_mul]

/-- A bound at each pivot bounds the total unsigned translate deficit. -/
theorem total_deficit_le (Y : Finset G) (d : ι → G) (δ : ℕ)
    (h : ∀ x ∈ Y, signedMisses Y d x ≤ δ) :
    2 * (∑ i, deficit Y (d i)) ≤ δ * Y.card := by
  rw [← sum_signedMisses]
  calc
    _ ≤ ∑ _x ∈ Y, δ := sum_le_sum h
    _ = δ * Y.card := by simp [mul_comm]

/-- End point of a walk from zero. The Boolean indicates a negative step. -/
def walkSum (d : ι → G) : List (ι × Bool) → G
  | [] => 0
  | (i, neg) :: w => (if neg then -d i else d i) + walkSum d w

variable [DecidableEq ι]

/-- Number of occurrences of a generator, summing over its two directions. -/
def uses (i : ι) : List (ι × Bool) → ℕ
  | [] => 0
  | (j, _) :: w => (if i = j then 1 else 0) + uses i w

theorem deficit_walk_le (Y : Finset G) (d : ι → G) (w : List (ι × Bool)) :
    deficit Y (walkSum d w) ≤ ∑ i, uses i w * deficit Y (d i) := by
  induction w with
  | nil => simp [walkSum, uses]
  | cons p w ih =>
    rcases p with ⟨j, neg⟩
    have hstep : deficit Y (if neg then -d j else d j) = deficit Y (d j) := by
      cases neg <;> simp
    calc
      deficit Y (walkSum d ((j, neg) :: w)) ≤
          deficit Y (if neg then -d j else d j) + deficit Y (walkSum d w) :=
        deficit_add_le _ _ _
      _ ≤ deficit Y (d j) + ∑ i, uses i w * deficit Y (d i) := by
        rw [hstep]
        exact Nat.add_le_add_left ih _
      _ = ∑ i, uses i ((j, neg) :: w) * deficit Y (d i) := by
        simp [uses, add_mul, sum_add_distrib, ite_mul]

private theorem overlap_filter (Y : Finset G) (t : G) :
    Y ∩ translate Y t = Y.filter (fun x => x - t ∈ Y) := by
  ext x
  simp

/-- Each ordered pair of occupied sites is counted at its difference. -/
theorem sum_overlap [Fintype G] (Y : Finset G) :
    (∑ t : G, (Y ∩ translate Y t).card) = Y.card * Y.card := by
  simp_rw [overlap_filter, card_filter]
  rw [sum_comm]
  have h (x : G) : (∑ t : G, if x - t ∈ Y then 1 else (0 : ℕ)) = Y.card :=
    ((Equiv.subLeft x).sum_comp (fun y => if y ∈ Y then 1 else (0 : ℕ))).trans (by simp)
  simp [h]

/-- Distinct end points yield the walk bound before cancelling the occupancy.
For every generator, its total unsigned use across the walks is at most `L`. -/
theorem walk_overlap_bound [Fintype G] (Y V : Finset G) (d : ι → G) (L : ℕ)
    (w : G → List (ι × Bool))
    (hend : ∀ t ∈ V, walkSum d (w t) = t)
    (huses : ∀ i, (∑ t ∈ V, uses i (w t)) ≤ L) :
    V.card * Y.card ≤ Y.card * Y.card + L * ∑ i, deficit Y (d i) := by
  have ho : ∑ t ∈ V, (Y ∩ translate Y t).card ≤ Y.card * Y.card := by
    rw [← sum_overlap]
    exact sum_le_sum_of_subset (subset_univ V)
  have hd : ∑ t ∈ V, deficit Y t ≤ L * ∑ i, deficit Y (d i) :=
    calc
      _ ≤ ∑ t ∈ V, ∑ i, uses i (w t) * deficit Y (d i) := by
        apply sum_le_sum
        intro t ht
        simpa only [hend t ht] using deficit_walk_le Y d (w t)
      _ = ∑ i, (∑ t ∈ V, uses i (w t)) * deficit Y (d i) := by
        rw [sum_comm]
        simp_rw [sum_mul]
      _ ≤ L * ∑ i, deficit Y (d i) := by
        rw [mul_sum]
        exact sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (huses i))
  calc
    V.card * Y.card = ∑ _t ∈ V, Y.card := by simp
    _ = (∑ t ∈ V, deficit Y t) + ∑ t ∈ V, (Y ∩ translate Y t).card := by
      rw [← sum_add_distrib]
      simp_rw [deficit_add_overlap]
    _ ≤ Y.card * Y.card + L * ∑ i, deficit Y (d i) := by omega

/-- An occupied set under the pointwise miss budget has at least
`V.card - (L * δ) / 2` sites. -/
theorem walk_card_lower_bound [Fintype G] (Y V : Finset G) (d : ι → G) (L δ : ℕ)
    (w : G → List (ι × Bool)) (hne : Y.Nonempty)
    (hend : ∀ t ∈ V, walkSum d (w t) = t)
    (huses : ∀ i, (∑ t ∈ V, uses i (w t)) ≤ L)
    (hmiss : ∀ x ∈ Y, signedMisses Y d x ≤ δ) :
    V.card - (L * δ) / 2 ≤ Y.card := by
  have hw := walk_overlap_bound Y V d L w hend huses
  have hm := Nat.mul_le_mul_left L (total_deficit_le Y d δ hmiss)
  have hw' := Nat.mul_le_mul_left 2 hw
  rw [mul_add, ← mul_assoc, ← mul_assoc] at hw'
  rw [← mul_assoc, Nat.mul_comm L 2, mul_assoc, ← mul_assoc L δ] at hm
  have hh : (2 * V.card) * Y.card ≤ (2 * Y.card + L * δ) * Y.card := by
    rw [add_mul]
    omega
  have := Nat.le_of_mul_le_mul_right hh (card_pos.mpr hne)
  omega

omit [DecidableEq ι] in
/-- Restricting to a fibre preserves the signed misses if all steps lie
in the kernel and the pivot belongs to the fibre. -/
theorem signedMisses_fiber {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (Y : Finset G) (d : ι → G) (p : G →+ Q) (q : Q) (x : G)
    (hx : p x = q) (hd : ∀ i, p (d i) = 0) :
    signedMisses (Y.filter fun y => p y = q) d x = signedMisses Y d x := by
  unfold signedMisses
  apply sum_congr rfl
  intro i _
  simp [mem_filter, hx, hd]

/-- The walk lower bound on each occupied coset, obtained by taking
`p` to be the quotient homomorphism. -/
theorem walk_card_fiber_lower_bound [Fintype G]
    {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (Y V : Finset G) (d : ι → G) (p : G →+ Q) (q : Q) (L δ : ℕ)
    (w : G → List (ι × Bool)) (hne : (Y.filter fun y => p y = q).Nonempty)
    (hd : ∀ i, p (d i) = 0)
    (hend : ∀ t ∈ V, walkSum d (w t) = t)
    (huses : ∀ i, (∑ t ∈ V, uses i (w t)) ≤ L)
    (hmiss : ∀ x ∈ Y, signedMisses Y d x ≤ δ) :
    V.card - (L * δ) / 2 ≤ (Y.filter fun y => p y = q).card := by
  apply walk_card_lower_bound _ V d L δ w hne hend huses
  intro x hx
  rw [signedMisses_fiber Y d p q x (mem_filter.mp hx).2 hd]
  exact hmiss x (mem_filter.mp hx).1

end ClassicalSchur.StepBall
