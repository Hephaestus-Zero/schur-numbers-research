/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ThreeSplitOrientation
import ClassicalSchur.TwoExceptionBridge

/-!
# Removing cores that admit a two-label cover

For each k other than 182, some monochromatic triangle must have two
occurrences outside {182,k}. Otherwise the cyclic colouring has a
two-label cover, which `TwoException.no_two` excludes. This test depends
only on the five cores and is applied after the orientation filter.
-/

namespace ClassicalSchur.ThreeSplit
open ObstructionClosure546 GreedyEndpoint TwoExceptionBridge

/-- Detect a triangle whose first two labels both avoid 182 and k.
The first two labels can coincide. -/
def outsideTriangle (P : List Nat) (k : Nat) : Bool :=
  let Q := P.filter fun x => decide (x ∉ [182,k])
  (thirds Q).any (fun z => P.contains z)

/-- No pair of ordinary labels containing 182 suffices for the two-occurrence
covering condition. The midpoint is never a split label. -/
def needsThree (C : Fin 5 → List Nat) : Bool :=
  (List.range' 1 272).all fun k =>
    k == 182 || (List.finRange 5).any (fun i => outsideTriangle (C i) k)

theorem needsThree_of_exact {d : Nat → Fin 5} {C : Fin 5 → List Nat}
    (he : Exact d C) : needsThree C = true := by
  apply List.all_eq_true.mpr
  intro k hk
  obtain ⟨j, hj, hjk⟩ := List.mem_range'.mp hk
  have hk₁ : 0 < k := by omega
  have hk₂ : k < 273 := by omega
  have hmod : k < 546 := by omega
  apply Bool.or_eq_true_iff.mpr
  by_cases h : k = 182
  · left; simp [h]
  right
  by_contra hbad
  have hval : (k : ZMod 546).val = k := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmod]
  have hne : (k : ZMod 546) ≠ 182 := by
    intro heq
    rw [heq] at hval
    exact h (hval.symm.trans (by decide))
  apply TwoException.no_two (d := (k : ZMod 546)) (c := fun x => d (folded x))
    (by rwa [hval]) (by rwa [hval]) hne (by intro x; rw [folded_neg])
  intro x y hx hy hxy hcol hcol'
  obtain ⟨lx, ly, lz, ht⟩ := folded_triangle x y hx hy hxy
  by_cases h₁ : folded x ∈ [182,k]
  · exact .inl (folded_mem_offsets x k hk₁ hmod h₁)
  by_cases h₂ : folded y ∈ [182,k]
  · exact .inr (folded_mem_offsets y k hk₁ hmod h₂)
  have hx' : folded x ∈ C (d (folded x)) :=
    (he _ _).mpr ⟨lx, rfl, _, _, ly, lz, hcol.symm, hcol', ht⟩
  have hy' : folded y ∈ C (d (folded x)) :=
    (he _ _).mpr ⟨ly, hcol.symm, _, _, lz, lx, hcol', rfl, by unfold Tri at *; omega⟩
  have hz' : folded (y-x) ∈ C (d (folded x)) :=
    (he _ _).mpr ⟨lz, hcol', _, _, lx, ly, rfl, hcol.symm, by unfold Tri at *; omega⟩
  exfalso
  apply hbad
  apply List.any_eq_true.mpr
  refine ⟨d (folded x), List.mem_finRange _, ?_⟩
  apply List.any_eq_true.mpr
  exact ⟨folded (y-x), mem_thirds.mpr ⟨lz, _, List.mem_filter.mpr ⟨hx', decide_eq_true h₁⟩,
    _, List.mem_filter.mpr ⟨hy', decide_eq_true h₂⟩, by unfold Tri at *; omega⟩,
    List.contains_iff_mem.mpr hz'⟩

/-- Remaining graph premise on unreduced support rows. It suffices to show
that every realization of a row passing both filters contains a unit image
of the 182-colour part of one of the exception rows. -/
def ResidualExclusions : Prop :=
  ∀ S ∈ supports, ∀ (d : Nat → Fin 5) (C : Fin 5 → List Nat),
    Covers d S → Row S d C → Exact d C → Oriented S d C → needsThree C = true →
      ContainsException C (d 182)

theorem four_le_of_residual_exclusions (hg : ResidualExclusions)
    {w : Nat → Fin 6} (hc : Proper w) : 4 ≤ (mixedLabels w).length :=
  four_le_of_oriented_exclusions
    (fun S hS d C hcov hr he ho => hg S hS d C hcov hr he ho (needsThree_of_exact he)) hc

end ClassicalSchur.ThreeSplit
