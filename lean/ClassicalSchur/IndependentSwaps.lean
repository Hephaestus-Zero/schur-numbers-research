import ClassicalSchur.TranslationCharge

/-! Counting for independent replacement certificates. The global theorem
keeps local gain, incidence, and admissibility as explicit hypotheses. -/

namespace ClassicalSchur.IndependentSwaps

open scoped BigOperators

/-- On a three-cycle, a nonempty proper subset has one transition from
outside to inside when traversed in either fixed direction. -/
theorem three_cycle_transition (A : Finset (Fin 3)) :
    ((Finset.univ : Finset (Fin 3)).filter
      (fun i => i ∉ A ∧ i + 1 ∈ A)).card =
        if A.Nonempty ∧ A ≠ Finset.univ then 1 else 0 := by
  revert A
  decide

/-- Replacing distinct marks outside the row by equally many new row sites
increases the row intersection by the number of replacements. -/
theorem replacement_gain {β : Type*} [DecidableEq β] (A P X Y : Finset β)
    (hX : Disjoint A X) (hY : Y ⊆ A) (hYP : Disjoint P Y) :
    (A ∩ ((P \ X) ∪ Y)).card = (A ∩ P).card + Y.card := by
  have hset : A ∩ ((P \ X) ∪ Y) = (A ∩ P) ∪ Y := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    have hnx : x ∈ A → x ∉ X := fun ha hx => Finset.disjoint_left.mp hX ha hx
    have hy : x ∈ Y → x ∈ A := fun h => hY h
    tauto
  rw [hset, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr (fun x hx hy =>
    Finset.disjoint_left.mp hYP (Finset.mem_inter.mp hx).2 hy)

/-- If the overlap gained by independently chosen replacements is bounded by
the clean-set cap in each translate, summing yields the swap inequality.
The caller must establish coverage, the gain count, and local admissibility. -/
theorem indexed_swap_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (gain : α → ℕ) (markCount swapCount partialCount cap : ℕ)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = markCount)
    (hlocal : ∀ t ∈ translations, (sites ∩ marks t).card + gain t ≤ cap)
    (hgains : ∑ t ∈ translations, gain t = swapCount * partialCount) :
    markCount * sites.card + swapCount * partialCount ≤ translations.card * cap := by
  classical
  have hcount : (∑ t ∈ translations, (sites ∩ marks t).card) = sites.card * markCount := by
    have hi : ∀ t, (sites ∩ marks t).card =
        ∑ x ∈ sites, if x ∈ marks t then 1 else 0 := by
      intro t
      rw [← Finset.sum_filter]
      have hs : sites.filter (fun x => x ∈ marks t) = sites ∩ marks t := by
        ext x
        simp
      rw [hs]
      simp
    simp_rw [hi]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _x ∈ sites, markCount := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← Finset.sum_filter]
        simpa using hcover x hx
      _ = sites.card * markCount := by simp
  have h := Finset.sum_le_sum hlocal
  simpa [Finset.sum_add_distrib, hcount, hgains, Nat.mul_comm] using h

/-- Summing the capacities of full and partially occupied three-site columns. -/
theorem partial_columns_bound {ι : Type*} [DecidableEq ι] (columns : Finset ι)
    (occupancy : ι → ℕ) (hmax : ∀ i ∈ columns, occupancy i ≤ 3) :
    (∑ i ∈ columns, occupancy i) ≤
      3 * (columns.filter fun i => occupancy i = 3).card +
      2 * (columns.filter fun i => 0 < occupancy i ∧ occupancy i < 3).card := by
  classical
  have h := Finset.sum_le_sum (s := columns) (fun i hi => show occupancy i ≤
      (if occupancy i = 3 then 3 else 0) +
      (if 0 < occupancy i ∧ occupancy i < 3 then 2 else 0) by
        have := hmax i hi
        split_ifs <;> omega)
  simpa [Finset.sum_add_distrib, ← Finset.sum_filter, Nat.mul_comm] using h

theorem swaps42_two {n f p cap : ℕ} (hswap : 18 * n + 2 * p ≤ 42 * cap)
    (hcols : n ≤ 3 * f + 2 * p) : 19 * n ≤ 42 * cap + 3 * f := by omega

theorem swaps42_one {n f p cap : ℕ} (hswap : 18 * n + p ≤ 42 * cap)
    (hcols : n ≤ 3 * f + 2 * p) : 37 * n ≤ 84 * cap + 3 * f := by omega

end ClassicalSchur.IndependentSwaps
