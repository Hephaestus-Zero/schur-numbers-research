/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.StrongData545
import ClassicalSchur.MaskClash

/-!
# A packing of unequal products of six-colour lists

Each pair of products has two sites which are necessarily in the same
class on one side and in different classes on the other. Hence the sum
of the volumes counts distinct partitions even across different labellings.

See research/independent-site-family/stronger545/.
-/

namespace ClassicalSchur.Stronger545

open Finset IndependentSites

private theorem below_spec {p : ℕ → Bool} {n : ℕ} (h : below p n = true)
    {i : ℕ} (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [below, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact ih h.2 lt
    · exact h.1

private theorem sum_eq (n : ℕ) :
    ∑ j ∈ range n, maskVolume (masks j) 545 = volume n := by
  induction n with
  | zero => simp [volume]
  | succ n ih => rw [sum_range_succ, ih, volume]

set_option maxRecDepth 4096 in
private theorem anchors : ∀ c, below (fun j => fixedMask (masks j) c 545 != 0) count = true := by
  decide +kernel

private def rowSeparated (l : ℕ) : Bool :=
  below (fun j => clashes (masks j) (masks l) 545 || clashes (masks l) (masks j) 545) l

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem sep0 : below rowSeparated 0 = true := rfl

private theorem sep32 : below rowSeparated 32 = true :=
  append_below rowSeparated 0 32 sep0 (by decide +kernel)

private theorem sep64 : below rowSeparated 64 = true :=
  append_below rowSeparated 32 32 sep32 (by decide +kernel)

private theorem sep96 : below rowSeparated 96 = true :=
  append_below rowSeparated 64 32 sep64 (by decide +kernel)

private theorem sep128 : below rowSeparated 128 = true :=
  append_below rowSeparated 96 32 sep96 (by decide +kernel)

private theorem sep160 : below rowSeparated 160 = true :=
  append_below rowSeparated 128 32 sep128 (by decide +kernel)

private theorem sep192 : below rowSeparated 192 = true :=
  append_below rowSeparated 160 32 sep160 (by decide +kernel)

private theorem sep224 : below rowSeparated 224 = true :=
  append_below rowSeparated 192 32 sep192 (by decide +kernel)

private theorem sep256 : below rowSeparated 256 = true :=
  append_below rowSeparated 224 32 sep224 (by decide +kernel)

/-- Distinct partitions of the interval into six nonempty sum-free classes. -/
theorem many_partitions :
    ∃ P : Finset (Set ((Icc 1 545 : Finset ℕ) × (Icc 1 545 : Finset ℕ))),
      P.card = 11117 * 2^83 ∧ ∀ p ∈ P, ∃ f : ℕ → Fin 6, SchurColoring 545 f ∧
        (∀ c, ∃ i ∈ Icc 1 545, f i = c) ∧ partition (N := 545) (fun i => f i.val) = p := by
  have hsum : (∑ j : Fin count, maskVolume (masks j.val) 545) = total := by
    rw [Finset.sum_fin_eq_sum_range, ← size, ← sum_eq]
    apply sum_congr rfl
    intro i hi
    rw [dite_eq_left (mem_range.mp hi)]
  rw [show (11117 * 2^83 : ℕ) = total from rfl, ← hsum]
  refine sum_disjoint_bound (fun j : Fin count => maskLists (masks j.val)) ?_ ?_ ?_
    (fun j => maskVolume (masks j.val) 545) (fun j => maskVolume_eq _ _) 0
  · intro j
    apply fixed_anchors
    intro c
    simpa using below_spec (anchors c) j.isLt
  · intro j l hjl
    have row := below_spec sep256 l.isLt
    unfold rowSeparated at row
    have h := below_spec row (show j.val < l.val from hjl)
    exact (Bool.or_eq_true_iff.mp h).imp clashes_sound clashes_sound
  · intro j
    refine bit_test _ (masks j.val) (fun _ _ _ hc => (mem_filter.mp hc).2) ?_
    have h := below_spec safe j.isLt
    simp only [good, Bool.and_eq_true] at h
    intro c
    fin_cases c
    · exact h.1.1.1.1.1
    · exact h.1.1.1.1.2
    · exact h.1.1.1.2
    · exact h.1.1.2
    · exact h.1.2
    · exact h.2

end ClassicalSchur.Stronger545
