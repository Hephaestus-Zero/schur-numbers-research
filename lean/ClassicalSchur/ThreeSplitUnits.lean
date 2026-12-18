/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitParts

/-!
# Rescaling a directed support

Fix the direction 182. A unit fixing it can send any other eligible
directed label to one of twenty values. Both the coverage of this short
list and the inverses of the multipliers are checked in the kernel.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

def extra (d : Nat) : Prop :=
  pos d ∧ d ≠ 182 ∧ d ≠ 364 ∧ d ≠ 273

instance (d : Nat) : Decidable (extra d) := by unfold extra pos; infer_instance

def reps : List Nat :=
  [1,14,78,91,92,105,169,183,196,260,274,287,351,365,378,442,455,456,469,533]

def scale (u d : Nat) := u*d % 546

structure Unit (u : Nat) : Prop where
  inverse : ∃ v, scale v u = 1
  third : scale u 182 = 182

-- The three coefficients are the CRT idempotents for 6, 7 and 13.
-- Keep the residue modulo 6 and normalize each nonzero field component to 1.
private def nz (p a : Nat) := if a % p == 0 then 1 else a % p
private def multiplier (a : Nat) :=
  (91 + 78 * (nz 7 a)^5 + 378 * (nz 13 a)^11) % 546
private def undo (a : Nat) := (91 + 78 * nz 7 a + 378 * nz 13 a) % 546

set_option maxHeartbeats 1000000 in
private theorem coverage : (List.range 546).all (fun a =>
    let u := multiplier a
    !decide (extra a) ||
      (scale (undo a) u == 1 && scale u 182 == 182 && reps.contains (scale u a))) = true := by
  decide +kernel

theorem normalize {a : Nat} (ha : extra a) : ∃ u, Unit u ∧ scale u a ∈ reps := by
  have hv := List.all_eq_true.mp coverage a (List.mem_range.mpr ha.1.2)
  simp only [ha,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff,
    beq_iff_eq,List.contains_iff_mem] at hv
  exact ⟨multiplier a,⟨⟨undo a,hv.1.1⟩,hv.1.2⟩,hv.2⟩

variable {u x y : Nat}

theorem scale_lt (u x : Nat) : scale u x < 546 := Nat.mod_lt _ (by decide)

@[simp] theorem scale_zero (u : Nat) : scale u 0 = 0 := by simp [scale]

theorem scale_shift (u x y : Nat) :
    scale u (shift x y) = shift (scale u x) (scale u y) := by
  unfold scale shift
  rw [Nat.mul_mod_mod, Nat.mul_add, ← Nat.add_mod]

theorem Unit.inj (hu : Unit u) (hx : x < 546) (hy : y < 546)
    (e : scale u x = scale u y) : x = y := by
  obtain ⟨v,hv⟩ := hu.inverse
  have back (z : Nat) (hz : z < 546) : scale v (scale u z) = z := by
    unfold scale at *
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hz]
  rw [← back x hx, e, back y hy]

theorem Unit.positive (hu : Unit u) (hx : pos x) : pos (scale u x) := by
  refine ⟨Nat.pos_of_ne_zero ?_, scale_lt _ _⟩
  intro e
  exact (Nat.ne_of_gt hx.1) (hu.inj hx.2 (by decide) (e.trans (scale_zero _).symm))

theorem scale_gap (u : Nat) (hx : x < 546) (hy : y < 546) :
    scale u (gap x y) = gap (scale u x) (scale u y) := by
  have e := scale_shift u x (gap x y)
  rw [shift_gap hx hy] at e
  conv => rhs; rw [e]
  exact (gap_shift (scale_lt u x) (scale_lt _ _)).symm

theorem Unit.opp (hu : Unit u) (hx : pos x) :
    scale u (opposite x) = opposite (scale u x) := by
  have aux {z : Nat} (hz : pos z) : opposite z = gap z 0 := by
    unfold opposite gap pos at *
    omega
  rw [aux hx, scale_gap u hx.2 (by decide), scale_zero, ← aux (hu.positive hx)]

theorem Unit.fixed (hu : Unit u) :
    scale u 364 = 364 ∧ scale u 273 = 273 := by
  have h := hu.opp (x := 182) (by unfold pos; decide)
  rw [hu.third] at h
  have m := hu.opp (x := 273) (by unfold pos; decide)
  change scale u 273 = 546 - scale u 273 at m
  exact ⟨h,by omega⟩

theorem Unit.extra (hu : Unit u) (hx : extra x) : extra (scale u x) := by
  refine ⟨hu.positive hx.1,?_,?_,?_⟩
  · exact fun e => hx.2.1 (hu.inj hx.1.2 (by decide) (e.trans hu.third.symm))
  · exact fun e => hx.2.2.1 (hu.inj hx.1.2 (by decide) (e.trans hu.fixed.1.symm))
  · exact fun e => hx.2.2.2 (hu.inj hx.1.2 (by decide) (e.trans hu.fixed.2.symm))

end ClassicalSchur.ThreeSplit.Cycle
