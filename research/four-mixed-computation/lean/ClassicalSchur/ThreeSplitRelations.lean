/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitLink

/-!
# Short additive relations in the directed support

Failure of the natural bipartition gives a pair sum that is a step or two
opposite pair sums. Since the third step is 182, either relation expresses
one of the two remaining steps in just seven ways, up to swapping them.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

def variants (a : Nat) : List Nat :=
  [91, shift a a, shift 182 a, gap a 182, gap (shift a (shift a a)) 0,
   gap a 273, gap (shift 182 (shift a a)) 0]

variable {a b u : Nat}

private theorem Unit.ninety_one (hu : Unit u) : scale u 91 = 91 := by
  have h := scale_shift u 91 91
  rw [show shift 91 91 = 182 by rfl,hu.third] at h
  have e := (hu.extra (x := 91) (by decide)).2.2.1
  have := scale_lt u 91
  unfold shift at h
  omega

theorem scale_variants (hu : Unit u) (ha : extra a) (h : b ∈ variants a) :
    scale u b ∈ variants (scale u a) := by
  have eq : (variants a).map (scale u) = variants (scale u a) := by
    have r : ∀ x y, shift x y < 546 := fun _ _ => Nat.mod_lt _ (by decide)
    simp only [variants,List.map_cons,List.map_nil,hu.ninety_one,
      scale_gap u ha.1.2 (by decide : 182 < 546),scale_gap u ha.1.2 (by decide : 273 < 546),
      scale_gap u (r _ _) (by decide : 0 < 546),scale_shift,scale_zero,hu.third,hu.fixed.2]
  rw [← eq]
  exact List.mem_map.mpr ⟨_,h,rfl⟩

-- The possible sums with one or two distinct variable steps, in both orders.
private theorem avoid (ha : extra a) (hb : extra b) (no : a + b ≠ 546) (ab : b ∉ variants a)
    (ba : a ∉ variants b) :
    (182+182)%546 ≠ a ∧ (a+a)%546 ≠ 182 ∧ (a+a)%546 ≠ a ∧ (a+a)%546 ≠ b ∧
    (182+a)%546 ≠ 182 ∧ (182+a)%546 ≠ a ∧ (182+a)%546 ≠ b ∧
    (a+b)%546 ≠ 182 ∧ (a+b)%546 ≠ a ∧
    (a+a+a+a)%546 ≠ 0 ∧ (a+a+a+b)%546 ≠ 0 ∧ (a+a+b+b)%546 ≠ 0 ∧
    (a+a+a+182)%546 ≠ 0 ∧ (a+a+b+182)%546 ≠ 0 ∧ (a+a+182+182)%546 ≠ 0 ∧
    (a+b+182+182)%546 ≠ 0 ∧ (a+182+182+182)%546 ≠ 0 := by
  have small := ha.1.2
  have low := ha.1.1
  have high := hb.1.2
  have posb := hb.1.1
  have na : a ≠ 91 := fun e => ba (by simp [variants,e])
  have ne := ha.2.2.2
  have ne' := ha.2.2.1
  refine ⟨by omega, by omega, by omega, fun e => ab (by simp [variants,shift,e]),
    by omega,by omega,fun e => ab (by simp [variants,shift,e]),?_,by omega,by omega,
    ?_,?_,by omega,?_,by omega,?_,by omega⟩
  all_goals intro e; apply ab
  · have h : b = gap a 182 := by unfold gap; omega
    simp [variants,h]
  · have h : b = gap (shift a (shift a a)) 0 := by unfold gap shift; omega
    simp [variants,h]
  · have h : b = gap a 273 := by unfold gap; omega
    simp [variants,h]
  · have h : b = gap (shift 182 (shift a a)) 0 := by unfold gap shift; omega
    simp [variants,h]
  · have h : b = gap a 182 := by unfold gap; omega
    simp [variants,h]

set_option maxHeartbeats 800000 in
theorem separated (ha : extra a) (hb : extra b)
    (no : a ≠ opposite b) (ab : b ∉ variants a) (ba : a ∉ variants b) :
    Separate [182,a,b] := by
  have := hb.1.2
  unfold opposite at no
  have left := avoid ha hb (by omega) ab ba
  have right := avoid hb ha (by omega) ba ab
  clear ha hb ab ba no
  intro x hx y hy
  constructor
  · intro hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hm
    unfold shift at hm
    grind
  intro z hz t ht he
  have rel : (x + y + z + t) % 546 = 0 := by
    unfold shift opposite at he
    omega
  clear he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy hz ht
  grind

end ClassicalSchur.ThreeSplit.Cycle
