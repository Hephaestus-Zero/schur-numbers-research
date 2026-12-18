/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.MixedPairCore

namespace ClassicalSchur.MixedPair546
open MixedPairCore

def multipliers : List (Nat × Nat) :=
  [(1,1), (5,437), (25,415), (109,541), (125,83), (163,67), (181,181),
    (31,229), (269,341), (229,31), (19,115), (41,293), (71,323), (11,149),
    (17,257), (23,95), (29,113)]

def otherCases : List (Nat × Nat) := [(39,234), (78,195), (117,156)]

def clean (v a b : Nat) : Bool :=
  decide (80 < pull 546 v a ∧ 80 < pull 546 v b ∧
    (a = b ∨ 161 < pull 546 v a ∨ 161 < pull 546 v b))

def covers (a b : Nat) : Bool :=
  if a ≤ b then otherCases.contains (a,b) || multipliers.any (fun uv => clean uv.1 a b)
  else true

def checkBlock (start count : Nat) : Bool :=
  (List.range' start count).all fun a => (List.range' a (273-a)).all fun b => covers a b



set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block0 : checkBlock 1 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block1 : checkBlock 17 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block2 : checkBlock 33 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block3 : checkBlock 49 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block4 : checkBlock 65 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block5 : checkBlock 81 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block6 : checkBlock 97 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block7 : checkBlock 113 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block8 : checkBlock 129 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block9 : checkBlock 145 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block10 : checkBlock 161 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block11 : checkBlock 177 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block12 : checkBlock 193 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block13 : checkBlock 209 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block14 : checkBlock 225 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block15 : checkBlock 241 16 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 20000000 in
private theorem block16 : checkBlock 257 16 = true := by decide +kernel

theorem verified_block (k : Nat) (hk : k < 17) : checkBlock (1+16*k) 16 = true := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16

theorem verified_cover {a b : Nat} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 272) :
    covers a b = true := by
  let k := (a-1)/16
  have hk : k < 17 := by dsimp [k]; omega
  have ha' : a ∈ List.range' (1+16*k) 16 := by
    apply List.mem_range'.mpr
    refine ⟨a-(1+16*k), ?_, ?_⟩ <;> (dsimp [k]; omega)
  have hb' : b ∈ List.range' a (273-a) := by
    apply List.mem_range'.mpr
    exact ⟨b-a, by omega, by omega⟩
  exact List.all_eq_true.mp (List.all_eq_true.mp (verified_block k hk) a ha') b hb'

def pullCheck (u v : Nat) : Bool :=
  (List.range' 1 161).all (fun i =>
    decide (0 < u*i % 546 ∧ pull 546 v (pull 546 u i) = i ∧ pull 546 u i ≠ 182))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem multipliers_checked :
    multipliers.all (fun uv => pullCheck uv.2 uv.1) = true := by decide +kernel

theorem reciprocal {u v i : Nat} (huv : (v,u) ∈ multipliers) (hi : 0 < i) (hi' : i ≤ 161) :
    0 < u*i % 546 ∧ pull 546 v (pull 546 u i) = i ∧ pull 546 u i ≠ 182 := by
  have hm : i ∈ List.range' 1 161 := List.mem_range'.mpr ⟨i-1, by omega, by omega⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp multipliers_checked (v,u) huv) i hm)

end ClassicalSchur.MixedPair546
