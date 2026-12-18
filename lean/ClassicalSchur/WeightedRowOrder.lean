import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Weighted ordering of placement rows

The ordering argument in task 14 of `docs/classical-schur-s6/universal-obstruction.md`
and the "Weighted row order" section of
`docs/audits/s6-early-witness-2026-12-17/placements42.md` in the main repository.
The weight used to compare rows is a weighted sum of their prices. Each colour's
budget is charged its original price.
-/

namespace ClassicalSchur.WeightedRowOrder

variable {Colour Row : Type*} [Fintype Colour]

/-- The score used to order a row with a price for each colour. -/
def rowWeight (weight : Colour → ℕ) (price : Row → Colour → ℕ) (row : Row) : ℕ :=
  ∑ c, weight c * price row c

/-- Sort a list of rows by nondecreasing weighted price. -/
def sortRows (weight : Colour → ℕ) (price : Row → Colour → ℕ) (rows : List Row) : List Row :=
  rows.mergeSort fun a b => decide (rowWeight weight price a ≤ rowWeight weight price b)

private theorem sum_rowWeight (weight : Colour → ℕ) (price : Row → Colour → ℕ)
    (rows : List Row) :
    (rows.map (rowWeight weight price)).sum =
      ∑ c, weight c * (rows.map fun row => price row c).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add, Finset.sum_add_distrib, rowWeight]

private theorem mul_length_le_sum_map (score : Row → ℕ) (m : ℕ) (rows : List Row)
    (hmin : ∀ row ∈ rows, m ≤ score row) : m * rows.length ≤ (rows.map score).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hrow := hmin row (List.mem_cons_self ..)
    have htail := ih (fun x hx => hmin x (List.mem_cons_of_mem _ hx))
    simpa only [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.add_comm] using
      Nat.add_le_add htail hrow

/-- A minimum-weight row at the head of a nonempty list obeys the average bound
from the per-colour budgets for that list. -/
theorem firstRowWeight_le_average (weight : Colour → ℕ) (price : Row → Colour → ℕ)
    (budget : Colour → ℕ) (row : Row) (tail : List Row)
    (hmin : ∀ next ∈ tail, rowWeight weight price row ≤ rowWeight weight price next)
    (hbudget : ∀ c, ((row :: tail).map fun x => price x c).sum ≤ budget c) :
    rowWeight weight price row ≤ (∑ c, weight c * budget c) / (row :: tail).length := by
  apply (Nat.le_div_iff_mul_le (by simp : 0 < (row :: tail).length)).mpr
  calc
    _ ≤ ((row :: tail).map (rowWeight weight price)).sum := by
      apply mul_length_le_sum_map
      intro next hnext
      rcases List.mem_cons.mp hnext with rfl | hnext
      · exact Nat.le_refl _
      · exact hmin next hnext
    _ = ∑ c, weight c * ((row :: tail).map fun x => price x c).sum :=
      sum_rowWeight weight price _
    _ ≤ ∑ c, weight c * budget c :=
      Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left (weight c) (hbudget c)

/-- Sorting preserves the rows, any permutation-invariant test, and each original
per-colour price total. The first row of every nonempty suffix is bounded by the
weighted remaining budget divided by the number of remaining rows. -/
theorem sortRows_spec (weight : Colour → ℕ) (price : Row → Colour → ℕ)
    (budget : Colour → ℕ) (rows : List Row) (valid : List Row → Prop)
    (hperm : ∀ {xs ys}, xs.Perm ys → valid xs → valid ys)
    (hvalid : valid rows) (hbudget : ∀ c, (rows.map fun row => price row c).sum ≤ budget c) :
    let sorted := sortRows weight price rows
    sorted.Perm rows ∧ valid sorted ∧
      sorted.Pairwise (fun a b => rowWeight weight price a ≤ rowWeight weight price b) ∧
      (∀ c, (sorted.map fun row => price row c).sum = (rows.map fun row => price row c).sum) ∧
      ∀ placed row tail, sorted = placed ++ row :: tail →
        rowWeight weight price row ≤
          (∑ c, weight c * (budget c - (placed.map fun x => price x c).sum)) /
            (row :: tail).length := by
  let sorted := sortRows weight price rows
  have hsorted_perm : sorted.Perm rows := List.mergeSort_perm _ _
  have hsorted_pairwise :
      sorted.Pairwise (fun a b => rowWeight weight price a ≤ rowWeight weight price b) := by
    dsimp only [sorted, sortRows]
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort
        (le := fun a b => decide (rowWeight weight price a ≤ rowWeight weight price b))
        (fun _ _ _ hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab)
          (of_decide_eq_true hbc)))
        (fun a b => by simpa using Nat.le_total (rowWeight weight price a) (rowWeight weight price b))
        rows)
  have hsum (c : Colour) :
      (sorted.map fun row => price row c).sum = (rows.map fun row => price row c).sum :=
    (hsorted_perm.map fun row => price row c).sum_eq
  refine ⟨hsorted_perm, hperm hsorted_perm.symm hvalid, hsorted_pairwise, hsum, ?_⟩
  intro placed row tail hsplit
  change sorted = placed ++ row :: tail at hsplit
  have hsuffix := (List.pairwise_append.mp (hsplit ▸ hsorted_pairwise)).2.1
  apply firstRowWeight_le_average weight price _ row tail (List.pairwise_cons.mp hsuffix).1
  intro c
  have htotal := (hsum c).le.trans (hbudget c)
  rw [hsplit, List.map_append, List.sum_append] at htotal
  omega

end ClassicalSchur.WeightedRowOrder
