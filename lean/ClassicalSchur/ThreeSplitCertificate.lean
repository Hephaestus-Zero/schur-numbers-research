/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ThreeSplitCoverage
import ClassicalSchur.ThreeSplitData
import ClassicalSchur.ThreeSplitOrbit

/-!
# Conditional four-split bound from exact cyclic graph exclusions

The kernel checks each exceptional row of
`research/five-split-strengthening/exceptions.csv`. The separate work of
reducing arbitrary support and core rows by symmetry and rejecting the other
graph cases remains an explicit hypothesis, `GraphExclusions`.
-/

namespace ClassicalSchur.ThreeSplit
open ObstructionClosure546 GreedyEndpoint

private def valid (r : ExceptionRow) : Bool :=
  let a := r.coset.headD 0
  decide (1 ≤ a ∧ a ≤ 91 ∧ a ∈ r.coset ∧ 182-a ∈ r.coset ∧ 182+a ∈ r.coset) &&
    r.groups.any (fun P => decide (182 ∈ P) && r.coset.all (fun x => decide (x ∈ P)))

theorem exception_counts :
    exceptions.length = 88 ∧
    (exceptions.filter (fun r => r.coset.length == 2)).length = 82 ∧
    (exceptions.filter (fun r => r.coset.length == 3)).length = 6 := by
  decide +kernel

private theorem verified : exceptions.all valid = true := by decide +kernel

/-- Each open row supplies a coset inside a single colour core containing 182. -/
theorem exception_witness {r : ExceptionRow} (hr : r ∈ exceptions) :
    ∃ B ∈ r.groups, 182 ∈ B ∧ ∃ a, 1 ≤ a ∧ a ≤ 91 ∧ a ∈ B ∧ 182-a ∈ B ∧ 182+a ∈ B := by
  have h := List.all_eq_true.mp verified r hr
  unfold valid at h
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb,hx,hy,hz⟩ := of_decide_eq_true h₁
  obtain ⟨B,hB,h⟩ := List.any_eq_true.mp h₂
  obtain ⟨hq, hs⟩ := Bool.and_eq_true_iff.mp h
  have incl (x : Nat) (hx : x ∈ r.coset) : x ∈ B :=
    of_decide_eq_true (List.all_eq_true.mp hs x hx)
  exact ⟨B, hB, of_decide_eq_true hq, _, ha, hb, incl _ hx, incl _ hy, incl _ hz⟩

/-- The row may have been normalised by a unit and by relabelling colours.
Only inclusion of the group containing 182 is required here. -/
def ContainsException (C : Fin 5 → List Nat) (i : Fin 5) : Prop :=
  ∃ r ∈ exceptions, ∃ u, Unit546 u ∧
    ∀ B ∈ r.groups, 182 ∈ B → ∀ x ∈ B, MixedPairCore.pull 546 u x ∈ C i

theorem four_le_of_exception {w : Nat → Fin 6} (hc : Proper w)
    {C : Fin 5 → List Nat} (he : Exact (colour w) C)
    (h : ContainsException C (colour w 182)) : 4 ≤ (mixedLabels w).length := by
  obtain ⟨r, hr, u, hu, hin⟩ := h
  obtain ⟨B, hB, h182, a, ha, hb, hx, hy, hz⟩ := exception_witness hr
  have same (x : Nat) (h : x ∈ B) : colour w (MixedPairCore.pull 546 u x) = colour w 182 :=
    ((he _ _).mp (hin B hB h182 x h)).2.1
  exact four_le_of_unit_coset hc hu ha hb (same _ hx) (same _ hy) (same _ hz)

/-- Remaining graph problem. The five-colouring here is arbitrary. The input
contains no word, greedy endpoint rule, or Schur-number bound. -/
def GraphExclusions : Prop :=
  ∀ S ∈ supports, ∀ (d : Nat → Fin 5) (C : Fin 5 → List Nat),
    Covers d S → Row S d C → Exact d C → ContainsException C (d 182)

/-- The four-split conclusion conditional on the remaining graph calculation. -/
theorem four_le_of_graph_exclusions (hg : GraphExclusions)
    {w : Nat → Fin 6} (hc : Proper w) : 4 ≤ (mixedLabels w).length := by
  by_cases h : (mixedLabels w).length ≤ 3
  · obtain ⟨S,hS,hs,C,hC,he⟩ := coverage hc h
    exact four_le_of_exception hc he (hg S hS _ C (greedy_covers hc hs) hC he)
  · omega

end ClassicalSchur.ThreeSplit
