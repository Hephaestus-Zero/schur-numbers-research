/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitPalette

/-!
# Attaching the numerical estimates to the directed blocks
-/

namespace ClassicalSchur.ThreeSplit.Cycle

variable {c : Colouring} {i : Colour} {a b n : Nat}

private theorem move_zero (u : Nat) (h : n*a % 546 = 0) :
    n * scale u a % 546 = 0 := by
  unfold scale
  rw [Nat.mul_mod_mod,← Nat.mul_assoc,Nat.mul_comm n u,Nat.mul_assoc,Nat.mul_mod u,h]
  simp

private theorem one_fits (ha : extra a) (h : n*a % 546 = 0) : Tag.fits n .single = true := by
  obtain ⟨u,_,hm⟩ := normalize ha
  exact List.any_eq_true.mpr ⟨_,hm,beq_iff_eq.mpr (move_zero u h)⟩

private theorem two_fits (ha : extra a) (large : 6*a % 546 ≠ 0) (h : n*a % 546 = 0) :
    Tag.fits n .double = true := by
  obtain ⟨u,hu,hm⟩ := normalize ha
  obtain ⟨v,_,back⟩ := hu.back
  have neq : 6 * scale u a % 546 ≠ 0 := by
    intro e
    have k := move_zero v e
    rw [back _ ha.1.2] at k
    exact large k
  exact List.any_eq_true.mpr ⟨_,hm,Bool.and_eq_true_iff.mpr
    ⟨by simpa using neq,beq_iff_eq.mpr (move_zero u h)⟩⟩

theorem profile_clean (h : Clean c i) : Profile c i .clean :=
  ⟨⟨[],rfl,h,fun _ _ => rfl⟩,one_bound h,by simp,by simp⟩

theorem profile_third (f : Frame c i [182]) : Profile c i .third :=
  ⟨⟨[182],rfl,third_cover f,fun _ z => beq_iff_eq.mpr (z 182 (by simp))⟩,
    one_bound (third_cover f),by simp,by simp⟩

theorem profile_single (f : Frame c i [a]) (ha : extra a) : Profile c i .single :=
  ⟨⟨signed [a],rfl,f.cover,fun _ z => one_fits ha (z a (by simp [signed]))⟩,
    single_block f ha,by simp,by simp⟩

theorem profile_joined (f : Frame c i [182,a]) (ha : extra a) : Profile c i .joined :=
  ⟨⟨signed [182,a],rfl,f.cover,fun _ z => beq_iff_eq.mpr (z 182 (by simp [signed]))⟩,
    (third_block f ha).1,fun _ => (third_block f ha).2,by simp⟩

theorem profile_double (f : Frame c i [a,b]) (ha : extra a) (hb : extra b) :
    Profile c i .double := by
  refine ⟨⟨signed [a,b],rfl,f.cover,?_⟩,(two_block f ha hb).mono,by simp,by simp⟩
  intro n z
  by_cases big : 6*a % 546 ≠ 0
  · exact two_fits ha big (z a (by simp [signed]))
  have ne : a ≠ b := fun h =>
    (List.nodup_cons.mp (List.nodup_append.mp f.distinct).1).1 (by simp [h])
  have no := (List.nodup_append.mp f.distinct).2.2 a (by simp) (opposite b) (by simp)
  have other : 6*b % 546 ≠ 0 := by
    unfold extra pos at ha hb
    unfold opposite at no
    omega
  exact two_fits hb other (z b (by simp [signed]))

theorem profile_triple (f : Frame c i [182,a,b]) (ha : extra a) (hb : extra b) :
    Profile c i .triple :=
  ⟨⟨signed [182,a,b],rfl,f.cover,fun _ z => beq_iff_eq.mpr (z 182 (by simp [signed]))⟩,
    (three_block f ha hb).mono,by simp,fun _ => (three_block f ha hb).pair⟩

end ClassicalSchur.ThreeSplit.Cycle
