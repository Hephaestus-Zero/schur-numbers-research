/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/

/-!
# Zero-Mathlib Finite Kernel Certificates for `OtherSignaturesExclusion`

All finite `decide +kernel` checks for excluding `otherSignatures = [26, 182, 195, 208]`
live here with zero Mathlib imports, nested O(1) lookup tables, and explicit
zero-search Stage-3 inductive closure witnesses.
-/

namespace ClassicalSchur.OtherSignaturesExclusionCert

def otherSupport : List Nat := [26, 182, 195, 208]
def rep546 (x : Nat) : Nat := min (x % 546) (546 - x % 546)
def pull546 (u i : Nat) : Nat := rep546 (u * i)
def rep42 (x : Nat) : Nat := min (x % 42) (42 - x % 42)

-- 0) Multiplier positivity & support-hit certificates for u in {1, 15, 29}
theorem cert_pos_1 : (List.range' 1 161).all (fun i => decide (0 < 1 * i % 546)) = true := by decide +kernel
theorem cert_pos_15 : (List.range' 1 161).all (fun i => decide (0 < 15 * i % 546)) = true := by decide +kernel
theorem cert_pos_29 : (List.range' 1 161).all (fun i => decide (0 < 29 * i % 546)) = true := by decide +kernel

theorem cert_idx_1 :
    (List.range' 1 161).all (fun i => !(decide (pull546 1 i ∈ otherSupport)) || decide (i ∈ [26])) = true := by
  decide +kernel
theorem cert_idx_15 :
    (List.range' 1 161).all (fun i => !(decide (pull546 15 i ∈ otherSupport)) || decide (i ∈ [13])) = true := by
  decide +kernel
theorem cert_idx_29 :
    (List.range' 1 161).all (fun i => !(decide (pull546 29 i ∈ otherSupport)) || decide (i ∈ [26])) = true := by
  decide +kernel

def all42 : List (Fin 42) := List.finRange 42
def all5 : List (Fin 5) := List.finRange 5
def all8 : List (Fin 8) := List.finRange 8

def specDLabels (pid : Fin 8) (i : Fin 5) : List Nat :=
  match pid.val with
  | 0 => match i.val with
    | 0 => [26, 195]
    | 1 => [182, 208]
    | _ => []
  | 1 => match i.val with
    | 0 => [26]
    | 1 => [195]
    | 2 => [182, 208]
    | _ => []
  | 2 => match i.val with
    | 0 => [26]
    | 1 => [195, 208]
    | 2 => [182]
    | _ => []
  | 3 => match i.val with
    | 0 => [26, 208]
    | 1 => [182, 195]
    | _ => []
  | 4 => match i.val with
    | 0 => [26, 182, 195]
    | 1 => [208]
    | _ => []
  | 5 => match i.val with
    | 0 => [26]
    | 1 => [182, 195]
    | 2 => [208]
    | _ => []
  | 6 => match i.val with
    | 0 => [26, 208]
    | 1 => [195]
    | 2 => [182]
    | _ => []
  | 7 => match i.val with
    | 0 => [26]
    | 1 => [195]
    | 2 => [208]
    | 3 => [182]
    | _ => []
  | _ => []

def specForbid (pid : Fin 8) (i : Fin 5) : List Nat :=
  match pid.val with
  | 0 => match i.val with
    | 0 => [169]
    | 1 => [156]
    | _ => []
  | 1 => match i.val with
    | 2 => [156]
    | _ => []
  | 2 => match i.val with
    | 1 => [13]
    | _ => []
  | 3 => match i.val with
    | 1 => [13, 169]
    | _ => []
  | 4 => match i.val with
    | 0 => [13, 169]
    | _ => []
  | 5 => match i.val with
    | 1 => [13, 169]
    | _ => []
  | 6 => []
  | 7 => []
  | _ => []

def specSignedD (pid : Fin 8) (i : Fin 5) : List Nat :=
  (specDLabels pid i).flatMap fun d => [d, 546 - d]

def specVerts42 (pid : Fin 8) (i : Fin 5) : List (Fin 42) :=
  match pid.val with
  | 0 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨30, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨10, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨32, by decide⟩]
    | _ => []
  | 1 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨30, by decide⟩]
    | 2 => [⟨10, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨32, by decide⟩]
    | _ => []
  | 2 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩, ⟨30, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩]
    | 2 => [⟨14, by decide⟩, ⟨28, by decide⟩]
    | _ => []
  | 3 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩]
    | _ => []
  | 4 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨10, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩]
    | _ => []
  | 5 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩]
    | 2 => [⟨10, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩]
    | _ => []
  | 6 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨10, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨30, by decide⟩]
    | 2 => [⟨14, by decide⟩, ⟨28, by decide⟩]
    | _ => []
  | 7 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨38, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨30, by decide⟩]
    | 2 => [⟨10, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨32, by decide⟩]
    | 3 => [⟨14, by decide⟩, ⟨28, by decide⟩]
    | _ => []
  | _ => []

def specVC42 (pid : Fin 8) (i : Fin 5) : List (Fin 42) :=
  match pid.val with
  | 0 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨15, by decide⟩, ⟨27, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨10, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩]
    | _ => []
  | 1 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨38, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨15, by decide⟩]
    | 2 => [⟨10, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩]
    | _ => []
  | 2 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨38, by decide⟩]
    | 1 => [⟨15, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨27, by decide⟩]
    | 2 => [⟨14, by decide⟩]
    | _ => []
  | 3 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
    | _ => []
  | 4 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨12, by decide⟩, ⟨15, by decide⟩, ⟨25, by decide⟩, ⟨28, by decide⟩, ⟨38, by decide⟩]
    | 1 => [⟨10, by decide⟩, ⟨16, by decide⟩]
    | _ => []
  | 5 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨38, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨15, by decide⟩]
    | 2 => [⟨10, by decide⟩, ⟨16, by decide⟩]
    | _ => []
  | 6 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨16, by decide⟩, ⟨26, by decide⟩, ⟨40, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨15, by decide⟩]
    | 2 => [⟨14, by decide⟩]
    | _ => []
  | 7 => match i.val with
    | 0 => [⟨2, by decide⟩, ⟨38, by decide⟩]
    | 1 => [⟨12, by decide⟩, ⟨15, by decide⟩]
    | 2 => [⟨10, by decide⟩, ⟨16, by decide⟩]
    | 3 => [⟨14, by decide⟩]
    | _ => []
  | _ => []

def specForced (pid : Fin 8) (d : Fin 42) : Option (Fin 5) :=
  match pid.val with
  | 0 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨1, by decide⟩
    | 12 => some ⟨0, by decide⟩
    | 14 => some ⟨1, by decide⟩
    | 15 => some ⟨0, by decide⟩
    | 16 => some ⟨1, by decide⟩
    | 26 => some ⟨1, by decide⟩
    | 27 => some ⟨0, by decide⟩
    | 28 => some ⟨1, by decide⟩
    | 30 => some ⟨0, by decide⟩
    | 32 => some ⟨1, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 1 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨2, by decide⟩
    | 12 => some ⟨1, by decide⟩
    | 14 => some ⟨2, by decide⟩
    | 15 => some ⟨1, by decide⟩
    | 16 => some ⟨2, by decide⟩
    | 26 => some ⟨2, by decide⟩
    | 27 => some ⟨1, by decide⟩
    | 28 => some ⟨2, by decide⟩
    | 30 => some ⟨1, by decide⟩
    | 32 => some ⟨2, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 2 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨1, by decide⟩
    | 12 => some ⟨1, by decide⟩
    | 14 => some ⟨2, by decide⟩
    | 15 => some ⟨1, by decide⟩
    | 16 => some ⟨1, by decide⟩
    | 26 => some ⟨1, by decide⟩
    | 27 => some ⟨1, by decide⟩
    | 28 => some ⟨2, by decide⟩
    | 30 => some ⟨1, by decide⟩
    | 32 => some ⟨1, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 3 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨0, by decide⟩
    | 12 => some ⟨1, by decide⟩
    | 14 => some ⟨1, by decide⟩
    | 15 => some ⟨1, by decide⟩
    | 16 => some ⟨0, by decide⟩
    | 26 => some ⟨0, by decide⟩
    | 27 => some ⟨1, by decide⟩
    | 28 => some ⟨1, by decide⟩
    | 30 => some ⟨1, by decide⟩
    | 32 => some ⟨0, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 4 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨1, by decide⟩
    | 12 => some ⟨0, by decide⟩
    | 14 => some ⟨0, by decide⟩
    | 15 => some ⟨0, by decide⟩
    | 16 => some ⟨1, by decide⟩
    | 26 => some ⟨1, by decide⟩
    | 27 => some ⟨0, by decide⟩
    | 28 => some ⟨0, by decide⟩
    | 30 => some ⟨0, by decide⟩
    | 32 => some ⟨1, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 5 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨2, by decide⟩
    | 12 => some ⟨1, by decide⟩
    | 14 => some ⟨1, by decide⟩
    | 15 => some ⟨1, by decide⟩
    | 16 => some ⟨2, by decide⟩
    | 26 => some ⟨2, by decide⟩
    | 27 => some ⟨1, by decide⟩
    | 28 => some ⟨1, by decide⟩
    | 30 => some ⟨1, by decide⟩
    | 32 => some ⟨2, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 6 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨0, by decide⟩
    | 12 => some ⟨1, by decide⟩
    | 14 => some ⟨2, by decide⟩
    | 15 => some ⟨1, by decide⟩
    | 16 => some ⟨0, by decide⟩
    | 26 => some ⟨0, by decide⟩
    | 27 => some ⟨1, by decide⟩
    | 28 => some ⟨2, by decide⟩
    | 30 => some ⟨1, by decide⟩
    | 32 => some ⟨0, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | 7 => match d.val with
    | 2 => some ⟨0, by decide⟩
    | 4 => some ⟨0, by decide⟩
    | 10 => some ⟨2, by decide⟩
    | 12 => some ⟨1, by decide⟩
    | 14 => some ⟨3, by decide⟩
    | 15 => some ⟨1, by decide⟩
    | 16 => some ⟨2, by decide⟩
    | 26 => some ⟨2, by decide⟩
    | 27 => some ⟨1, by decide⟩
    | 28 => some ⟨3, by decide⟩
    | 30 => some ⟨1, by decide⟩
    | 32 => some ⟨2, by decide⟩
    | 38 => some ⟨0, by decide⟩
    | 40 => some ⟨0, by decide⟩
    | _ => none
  | _ => none

def specTri42 (pid : Fin 8) (i : Fin 5) (u v : Fin 42) : Bool :=
  match pid.val with
  | 0 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 17 || v.val == 27 || v.val == 40
      | 4 => v.val == 2
      | 12 => v.val == 27
      | 15 => v.val == 17 || v.val == 27 || v.val == 30 || v.val == 40
      | 17 => v.val == 2 || v.val == 15
      | 25 => v.val == 27 || v.val == 40
      | 27 => v.val == 2 || v.val == 12 || v.val == 15 || v.val == 25
      | 30 => v.val == 15
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 15 || v.val == 25 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 10 => v.val == 26
      | 14 => v.val == 28
      | 16 => v.val == 26 || v.val == 32
      | 26 => v.val == 10 || v.val == 16
      | 28 => v.val == 14
      | 32 => v.val == 16
      | _ => false
    | _ => false
  | 1 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 40
      | 4 => v.val == 2
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 12 => v.val == 27
      | 15 => v.val == 27 || v.val == 30
      | 27 => v.val == 12 || v.val == 15
      | 30 => v.val == 15
      | _ => false
    | 2 => match u.val with
      | 10 => v.val == 26
      | 14 => v.val == 28
      | 16 => v.val == 26 || v.val == 32
      | 26 => v.val == 10 || v.val == 16
      | 28 => v.val == 14
      | 32 => v.val == 16
      | _ => false
    | _ => false
  | 2 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 40
      | 4 => v.val == 2
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 10 => v.val == 26
      | 11 => v.val == 26 || v.val == 27
      | 12 => v.val == 27
      | 15 => v.val == 26 || v.val == 27 || v.val == 30 || v.val == 31
      | 16 => v.val == 26 || v.val == 27 || v.val == 31 || v.val == 32
      | 26 => v.val == 10 || v.val == 11 || v.val == 15 || v.val == 16
      | 27 => v.val == 11 || v.val == 12 || v.val == 15 || v.val == 16
      | 30 => v.val == 15
      | 31 => v.val == 15 || v.val == 16
      | 32 => v.val == 16
      | _ => false
    | 2 => match u.val with
      | 14 => v.val == 28
      | 28 => v.val == 14
      | _ => false
    | _ => false
  | 3 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 18 || v.val == 26 || v.val == 40
      | 4 => v.val == 2
      | 10 => v.val == 26
      | 16 => v.val == 18 || v.val == 26 || v.val == 32 || v.val == 40
      | 18 => v.val == 2 || v.val == 16
      | 24 => v.val == 26 || v.val == 40
      | 26 => v.val == 2 || v.val == 10 || v.val == 16 || v.val == 24
      | 32 => v.val == 16
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 16 || v.val == 24 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 12 => v.val == 27
      | 14 => v.val == 28
      | 15 => v.val == 27 || v.val == 30
      | 27 => v.val == 12 || v.val == 15
      | 28 => v.val == 14
      | 30 => v.val == 15
      | _ => false
    | _ => false
  | 4 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 14 || v.val == 17 || v.val == 27 || v.val == 30 || v.val == 40
      | 4 => v.val == 2
      | 12 => v.val == 14 || v.val == 27 || v.val == 40
      | 14 => v.val == 2 || v.val == 12 || v.val == 28
      | 15 => v.val == 17 || v.val == 27 || v.val == 30 || v.val == 40
      | 17 => v.val == 2 || v.val == 15
      | 25 => v.val == 27 || v.val == 40
      | 27 => v.val == 2 || v.val == 12 || v.val == 15 || v.val == 25
      | 28 => v.val == 14 || v.val == 30 || v.val == 40
      | 30 => v.val == 2 || v.val == 15 || v.val == 28
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 12 || v.val == 15 || v.val == 25 || v.val == 28 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 10 => v.val == 26
      | 16 => v.val == 26 || v.val == 32
      | 26 => v.val == 10 || v.val == 16
      | 32 => v.val == 16
      | _ => false
    | _ => false
  | 5 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 40
      | 4 => v.val == 2
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 12 => v.val == 27
      | 14 => v.val == 28
      | 15 => v.val == 27 || v.val == 30
      | 27 => v.val == 12 || v.val == 15
      | 28 => v.val == 14
      | 30 => v.val == 15
      | _ => false
    | 2 => match u.val with
      | 10 => v.val == 26
      | 16 => v.val == 26 || v.val == 32
      | 26 => v.val == 10 || v.val == 16
      | 32 => v.val == 16
      | _ => false
    | _ => false
  | 6 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 18 || v.val == 26 || v.val == 40
      | 4 => v.val == 2
      | 10 => v.val == 26
      | 16 => v.val == 18 || v.val == 26 || v.val == 32 || v.val == 40
      | 18 => v.val == 2 || v.val == 16
      | 24 => v.val == 26 || v.val == 40
      | 26 => v.val == 2 || v.val == 10 || v.val == 16 || v.val == 24
      | 32 => v.val == 16
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 16 || v.val == 24 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 12 => v.val == 27
      | 15 => v.val == 27 || v.val == 30
      | 27 => v.val == 12 || v.val == 15
      | 30 => v.val == 15
      | _ => false
    | 2 => match u.val with
      | 14 => v.val == 28
      | 28 => v.val == 14
      | _ => false
    | _ => false
  | 7 => match i.val with
    | 0 => match u.val with
      | 2 => v.val == 4 || v.val == 40
      | 4 => v.val == 2
      | 38 => v.val == 40
      | 40 => v.val == 2 || v.val == 38
      | _ => false
    | 1 => match u.val with
      | 12 => v.val == 27
      | 15 => v.val == 27 || v.val == 30
      | 27 => v.val == 12 || v.val == 15
      | 30 => v.val == 15
      | _ => false
    | 2 => match u.val with
      | 10 => v.val == 26
      | 16 => v.val == 26 || v.val == 32
      | 26 => v.val == 10 || v.val == 16
      | 32 => v.val == 16
      | _ => false
    | 3 => match u.val with
      | 14 => v.val == 28
      | 28 => v.val == 14
      | _ => false
    | _ => false
  | _ => false

def isTri42 (pid : Fin 8) (i : Fin 5) (u v w : Fin 42) : Bool :=
  let d1 : Fin 42 := ⟨(v.val + 42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩
  let d2 : Fin 42 := ⟨(w.val + 42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩
  specTri42 pid i d1 d2

def specMono (pid : Fin 8) (i : Fin 5) : Nat :=
  if (specVerts42 pid i).isEmpty then 2 else 3

def specB2 (pid : Fin 8) (a b : Fin 5) : Nat :=
  match pid.val with
  | 0 => match a.val, b.val with
    | 0, 1 => 9
    | 0, 2 => 8
    | 0, 3 => 8
    | 0, 4 => 8
    | 1, 0 => 9
    | 1, 2 => 6
    | 1, 3 => 6
    | 1, 4 => 6
    | 2, 0 => 8
    | 2, 1 => 6
    | 2, 3 => 5
    | 2, 4 => 5
    | 3, 0 => 8
    | 3, 1 => 6
    | 3, 2 => 5
    | 3, 4 => 5
    | 4, 0 => 8
    | 4, 1 => 6
    | 4, 2 => 5
    | 4, 3 => 5
    | _, _ => 0
  | 1 => match a.val, b.val with
    | 0, 1 => 9
    | 0, 2 => 9
    | 0, 3 => 6
    | 0, 4 => 6
    | 1, 0 => 9
    | 1, 2 => 9
    | 1, 3 => 7
    | 1, 4 => 7
    | 2, 0 => 9
    | 2, 1 => 9
    | 2, 3 => 6
    | 2, 4 => 6
    | 3, 0 => 6
    | 3, 1 => 7
    | 3, 2 => 6
    | 3, 4 => 5
    | 4, 0 => 6
    | 4, 1 => 7
    | 4, 2 => 6
    | 4, 3 => 5
    | _, _ => 0
  | 2 => match a.val, b.val with
    | 0, 1 => 9
    | 0, 2 => 6
    | 0, 3 => 6
    | 0, 4 => 6
    | 1, 0 => 9
    | 1, 2 => 8
    | 1, 3 => 8
    | 1, 4 => 8
    | 2, 0 => 6
    | 2, 1 => 8
    | 2, 3 => 6
    | 2, 4 => 6
    | 3, 0 => 6
    | 3, 1 => 8
    | 3, 2 => 6
    | 3, 4 => 5
    | 4, 0 => 6
    | 4, 1 => 8
    | 4, 2 => 6
    | 4, 3 => 5
    | _, _ => 0
  | 3 => match a.val, b.val with
    | 0, 1 => 10
    | 0, 2 => 8
    | 0, 3 => 8
    | 0, 4 => 8
    | 1, 0 => 10
    | 1, 2 => 7
    | 1, 3 => 7
    | 1, 4 => 7
    | 2, 0 => 8
    | 2, 1 => 7
    | 2, 3 => 5
    | 2, 4 => 5
    | 3, 0 => 8
    | 3, 1 => 7
    | 3, 2 => 5
    | 3, 4 => 5
    | 4, 0 => 8
    | 4, 1 => 7
    | 4, 2 => 5
    | 4, 3 => 5
    | _, _ => 0
  | 4 => match a.val, b.val with
    | 0, 1 => 11
    | 0, 2 => 8
    | 0, 3 => 8
    | 0, 4 => 8
    | 1, 0 => 11
    | 1, 2 => 6
    | 1, 3 => 6
    | 1, 4 => 6
    | 2, 0 => 8
    | 2, 1 => 6
    | 2, 3 => 5
    | 2, 4 => 5
    | 3, 0 => 8
    | 3, 1 => 6
    | 3, 2 => 5
    | 3, 4 => 5
    | 4, 0 => 8
    | 4, 1 => 6
    | 4, 2 => 5
    | 4, 3 => 5
    | _, _ => 0
  | 5 => match a.val, b.val with
    | 0, 1 => 9
    | 0, 2 => 9
    | 0, 3 => 6
    | 0, 4 => 6
    | 1, 0 => 9
    | 1, 2 => 9
    | 1, 3 => 7
    | 1, 4 => 7
    | 2, 0 => 9
    | 2, 1 => 9
    | 2, 3 => 6
    | 2, 4 => 6
    | 3, 0 => 6
    | 3, 1 => 7
    | 3, 2 => 6
    | 3, 4 => 5
    | 4, 0 => 6
    | 4, 1 => 7
    | 4, 2 => 6
    | 4, 3 => 5
    | _, _ => 0
  | 6 => match a.val, b.val with
    | 0, 1 => 9
    | 0, 2 => 8
    | 0, 3 => 7
    | 0, 4 => 7
    | 1, 0 => 9
    | 1, 2 => 7
    | 1, 3 => 7
    | 1, 4 => 7
    | 2, 0 => 8
    | 2, 1 => 7
    | 2, 3 => 6
    | 2, 4 => 6
    | 3, 0 => 7
    | 3, 1 => 7
    | 3, 2 => 6
    | 3, 4 => 5
    | 4, 0 => 7
    | 4, 1 => 7
    | 4, 2 => 6
    | 4, 3 => 5
    | _, _ => 0
  | 7 => match a.val, b.val with
    | 0, 1 => 7
    | 0, 2 => 6
    | 0, 3 => 6
    | 0, 4 => 6
    | 1, 0 => 7
    | 1, 2 => 9
    | 1, 3 => 7
    | 1, 4 => 7
    | 2, 0 => 6
    | 2, 1 => 9
    | 2, 3 => 6
    | 2, 4 => 6
    | 3, 0 => 6
    | 3, 1 => 7
    | 3, 2 => 6
    | 3, 4 => 6
    | 4, 0 => 6
    | 4, 1 => 7
    | 4, 2 => 6
    | 4, 3 => 6
    | _, _ => 0
  | _ => 0

def specDegBasic (pid : Fin 8) (a b : Fin 5) : Nat :=
  match pid.val with
  | 0 => match a.val, b.val with
    | 0, 1 => 4
    | 0, 2 => 4
    | 0, 3 => 4
    | 0, 4 => 4
    | 1, 0 => 4
    | 2, 0 => 3
    | 3, 0 => 3
    | 4, 0 => 3
    | _, _ => 0
  | 1 => match a.val, b.val with
    | 0, 1 => 4
    | 0, 2 => 4
    | 1, 0 => 4
    | 1, 2 => 4
    | 2, 0 => 4
    | 2, 1 => 4
    | _, _ => 0
  | 2 => match a.val, b.val with
    | 0, 1 => 4
    | 1, 0 => 4
    | 1, 2 => 4
    | 1, 3 => 4
    | 1, 4 => 4
    | 2, 1 => 3
    | 2, 3 => 3
    | 2, 4 => 3
    | 3, 1 => 3
    | 3, 2 => 3
    | 4, 1 => 3
    | 4, 2 => 3
    | _, _ => 0
  | 3 => match a.val, b.val with
    | 0, 1 => 5
    | 0, 2 => 4
    | 0, 3 => 4
    | 0, 4 => 4
    | 1, 0 => 4
    | 2, 0 => 3
    | 3, 0 => 3
    | 4, 0 => 3
    | _, _ => 0
  | 4 => match a.val, b.val with
    | 0, 1 => 6
    | 0, 2 => 4
    | 0, 3 => 4
    | 0, 4 => 4
    | 1, 0 => 4
    | 2, 0 => 3
    | 3, 0 => 3
    | 4, 0 => 3
    | _, _ => 0
  | 5 => match a.val, b.val with
    | 0, 1 => 4
    | 0, 2 => 4
    | 1, 0 => 4
    | 1, 2 => 4
    | 2, 0 => 4
    | 2, 1 => 4
    | _, _ => 0
  | 6 => match a.val, b.val with
    | 0, 1 => 4
    | 0, 2 => 4
    | 1, 0 => 4
    | 2, 0 => 3
    | 2, 3 => 3
    | 2, 4 => 3
    | 3, 2 => 3
    | 4, 2 => 3
    | _, _ => 0
  | 7 => match a.val, b.val with
    | 1, 2 => 4
    | 2, 1 => 4
    | 3, 4 => 3
    | 4, 3 => 3
    | _, _ => 0
  | _ => 0

def specLT3 (pid : Fin 8) (i a b : Fin 5) : Nat :=
  match pid.val with
  | 0 => match i.val, a.val, b.val with
    | 0, 2, 3 => 3
    | 0, 2, 4 => 3
    | 0, 3, 2 => 3
    | 0, 3, 4 => 3
    | 0, 4, 2 => 3
    | 0, 4, 3 => 3
    | 1, 2, 3 => 2
    | 1, 2, 4 => 2
    | 1, 3, 2 => 2
    | 1, 3, 4 => 2
    | 1, 4, 2 => 2
    | 1, 4, 3 => 2
    | _, _, _ => (specVC42 pid i).length
  | 1 => match i.val, a.val, b.val with
    | 2, 0, 3 => 2
    | 2, 0, 4 => 2
    | 2, 1, 3 => 2
    | 2, 1, 4 => 2
    | 2, 3, 0 => 2
    | 2, 3, 1 => 2
    | 2, 3, 4 => 2
    | 2, 4, 0 => 2
    | 2, 4, 1 => 2
    | 2, 4, 3 => 2
    | _, _, _ => (specVC42 pid i).length
  | 2 => match i.val, a.val, b.val with
    | 1, 2, 3 => 3
    | 1, 2, 4 => 3
    | 1, 3, 2 => 3
    | 1, 3, 4 => 3
    | 1, 4, 2 => 3
    | 1, 4, 3 => 3
    | _, _, _ => (specVC42 pid i).length
  | 3 => match i.val, a.val, b.val with
    | 0, 2, 3 => 2
    | 0, 2, 4 => 2
    | 0, 3, 2 => 2
    | 0, 3, 4 => 2
    | 0, 4, 2 => 2
    | 0, 4, 3 => 2
    | 1, 2, 3 => 2
    | 1, 2, 4 => 2
    | 1, 3, 2 => 2
    | 1, 3, 4 => 2
    | 1, 4, 2 => 2
    | 1, 4, 3 => 2
    | _, _, _ => (specVC42 pid i).length
  | 4 => match i.val, a.val, b.val with
    | 0, 1, 2 => 5
    | 0, 1, 3 => 5
    | 0, 1, 4 => 5
    | 0, 2, 1 => 5
    | 0, 2, 3 => 3
    | 0, 2, 4 => 3
    | 0, 3, 1 => 5
    | 0, 3, 2 => 3
    | 0, 3, 4 => 3
    | 0, 4, 1 => 5
    | 0, 4, 2 => 3
    | 0, 4, 3 => 3
    | _, _, _ => (specVC42 pid i).length
  | 5 => match i.val, a.val, b.val with
    | 1, 0, 3 => 2
    | 1, 0, 4 => 2
    | 1, 2, 3 => 2
    | 1, 2, 4 => 2
    | 1, 3, 0 => 2
    | 1, 3, 2 => 2
    | 1, 3, 4 => 2
    | 1, 4, 0 => 2
    | 1, 4, 2 => 2
    | 1, 4, 3 => 2
    | _, _, _ => (specVC42 pid i).length
  | 6 => match i.val, a.val, b.val with
    | 0, 1, 3 => 2
    | 0, 1, 4 => 2
    | 0, 2, 3 => 3
    | 0, 2, 4 => 3
    | 0, 3, 1 => 2
    | 0, 3, 2 => 3
    | 0, 3, 4 => 2
    | 0, 4, 1 => 2
    | 0, 4, 2 => 3
    | 0, 4, 3 => 2
    | _, _, _ => (specVC42 pid i).length
  | 7 => (specVC42 pid i).length
  | _ => 0

-- 1) Structural properties of specTri42, specVerts42, specVC42, specForced
def checkTriProps (pid : Fin 8) : Bool :=
  all5.all fun i =>
    let vs := specVerts42 pid i
    let vc := specVC42 pid i
    vs.Nodup && !(⟨0, by decide⟩ ∈ vs) &&
    all42.all (fun u => all42.all (fun v =>
      !(specTri42 pid i u v) ||
      (u != v && u ∈ vs && v ∈ vs && specTri42 pid i v u && (u ∈ vc || v ∈ vc) &&
       specTri42 pid i ⟨(42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩
                       ⟨(42 - v.val) % 42, Nat.mod_lt _ (by decide)⟩ &&
       specTri42 pid i ⟨(42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩
                       ⟨(v.val + 42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩))) &&
    vs.all (fun u => vs.all (fun v => vs.all (fun w =>
      !(specTri42 pid i u v && specTri42 pid i u w && specTri42 pid i v w))))

theorem cert_tri_props_P0 : checkTriProps ⟨0, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P1 : checkTriProps ⟨1, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P2 : checkTriProps ⟨2, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P3 : checkTriProps ⟨3, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P4 : checkTriProps ⟨4, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P5 : checkTriProps ⟨5, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P6 : checkTriProps ⟨6, by decide⟩ = true := by decide +kernel
theorem cert_tri_props_P7 : checkTriProps ⟨7, by decide⟩ = true := by decide +kernel

theorem cert_forced_neg :
    ∀ pid : Fin 8, ∀ d : Fin 42,
      specForced pid ⟨(42 - d.val) % 42, Nat.mod_lt _ (by decide)⟩ = specForced pid d := by
  decide +kernel

-- Completeness of specTri42 from 2-of-3 edges in specSignedD
def checkSurv (pid : Fin 8) : Bool :=
  all5.all fun i =>
    let sd := specSignedD pid i
    let dl := specDLabels pid i
    let fb := specForbid pid i
    let vs := specVerts42 pid i
    let okPair (a b : Nat) : Bool :=
      vs.any fun u => vs.any fun v => a == 13 * u.val && b == 13 * v.val && specTri42 pid i u v
    let okLab (x : Nat) : Bool :=
      let rx := rep546 x
      !(rx ∈ otherSupport && !(rx ∈ dl)) && !(rx ∈ fb)
    sd.all (fun a => sd.all (fun b => a == b || !okLab ((b + 546 - a) % 546) || okPair a b)) &&
    sd.all (fun a => sd.all (fun z => let b := (a + z) % 546; b == 0 || !okLab b || okPair a b)) &&
    sd.all (fun b => sd.all (fun z => let a := (b + 546 - z) % 546; a == 0 || !okLab a || okPair a b))

theorem cert_surv_all : all8.all checkSurv = true := by decide +kernel

-- 2) Stage-1 Basic 2-Colour Degree Bound Checker (pruned DFS on F_a)
def diff42 (u v : Fin 42) : Fin 42 :=
  ⟨(v.val + 42 - u.val) % 42, Nat.mod_lt _ (by decide)⟩

def forcedIsOther (pid : Fin 8) (a b : Fin 5) (d : Fin 42) : Bool :=
  match specForced pid d with
  | none => false
  | some c => c != a && c != b

def mustBeB (pid : Fin 8) (a b : Fin 5) (u v : Fin 42) : Bool :=
  !(specTri42 pid a u v) || specForced pid (diff42 u v) == some b

def pairOkQ (pid : Fin 8) (a b : Fin 5) (u v : Fin 42) : Bool :=
  let d := diff42 u v
  if specTri42 pid a u v then !(forcedIsOther pid a b d)
  else match specForced pid d with
       | none => true
       | some c => c == b

def triOkQ (pid : Fin 8) (a b : Fin 5) (u v w : Fin 42) : Bool :=
  !(mustBeB pid a b u v && mustBeB pid a b u w && mustBeB pid a b v w) || isTri42 pid b u v w

def hasGoodQ (pid : Fin 8) (a b : Fin 5) (extraOk : List (Fin 42) → Fin 42 → Bool) :
    Nat → List (Fin 42) → List (Fin 42) → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | k + 1, chosen, x :: rest =>
      let okPairs := chosen.all (fun u => pairOkQ pid a b u x)
      let okTris := chosen.all (fun u => chosen.all (fun v => u == v || triOkQ pid a b u v x))
      let okExt := extraOk chosen x
      (okPairs && okTris && okExt && hasGoodQ pid a b extraOk k (x :: chosen) rest) ||
      hasGoodQ pid a b extraOk (k + 1) chosen rest

def checkDegBasic (pid : Fin 8) (a b : Fin 5) (d : Nat) : Bool :=
  if d == 0 then true
  else
    let Fa := specVerts42 pid a
    let Fb := specVerts42 pid b
    if Fa.isEmpty then decide (specMono pid b ≤ d)
    else
      let okR0 := !(hasGoodQ pid a b (fun _ _ => true) (d + 1) [] Fa)
      -- R1: single r outside Fa; if Fb is empty, any mustBeB pair immediately fails isTri42 b!
      let okR1 := decide (3 ≤ d) &&
        (if Fb.isEmpty then true
         else all42.all (fun r =>
          r.val == 0 || r ∈ Fa ||
          (match specForced pid r with | some c => c != a | none => false) ||
          !(hasGoodQ pid a b (fun chosen x => chosen.all (fun u => !(mustBeB pid a b u x) || isTri42 pid b r u x)) d [] Fa)))
      -- R2: only possible if Fb nonempty (mono b = 3); r1, r2 must form b-tri with every x in Q
      let okR2 := decide (3 ≤ d) &&
        (if Fb.isEmpty || d < 2 then true
         else Fa.all (fun x0 =>
          Fb.all (fun d1 => Fb.all (fun d2 =>
            !(d1.val < d2.val && specTri42 pid b d1 d2) ||
            let r1 : Fin 42 := ⟨(x0.val + d1.val) % 42, Nat.mod_lt _ (by decide)⟩
            let r2 : Fin 42 := ⟨(x0.val + d2.val) % 42, Nat.mod_lt _ (by decide)⟩
            r1.val == 0 || r2.val == 0 || r1 == r2 || r1 ∈ Fa || r2 ∈ Fa ||
            (match specForced pid r1 with | some c => c != a | none => false) ||
            (match specForced pid r2 with | some c => c != a | none => false) ||
            !(hasGoodQ pid a b (fun chosen x =>
              isTri42 pid b x r1 r2 &&
              chosen.all (fun u => !(mustBeB pid a b u x) || (isTri42 pid b r1 u x && isTri42 pid b r2 u x)))
              (d - 1) [] Fa)))))
      okR0 && okR1 && okR2

theorem cert_degB_0 : checkDegBasic ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_1 : checkDegBasic ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_2 : checkDegBasic ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_3 : checkDegBasic ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_4 : checkDegBasic ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_5 : checkDegBasic ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_6 : checkDegBasic ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_7 : checkDegBasic ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_8 : checkDegBasic ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_9 : checkDegBasic ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_10 : checkDegBasic ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_11 : checkDegBasic ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_12 : checkDegBasic ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_13 : checkDegBasic ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ 3 = true := by decide +kernel
theorem cert_degB_14 : checkDegBasic ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 3 = true := by decide +kernel
theorem cert_degB_15 : checkDegBasic ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 5 = true := by decide +kernel
theorem cert_degB_16 : checkDegBasic ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_17 : checkDegBasic ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_18 : checkDegBasic ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 6 = true := by decide +kernel
theorem cert_degB_19 : checkDegBasic ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_20 : checkDegBasic ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_21 : checkDegBasic ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_22 : checkDegBasic ⟨5, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_23 : checkDegBasic ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_24 : checkDegBasic ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_25 : checkDegBasic ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_26 : checkDegBasic ⟨5, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_27 : checkDegBasic ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_28 : checkDegBasic ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_29 : checkDegBasic ⟨6, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_30 : checkDegBasic ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ 3 = true := by decide +kernel
theorem cert_degB_31 : checkDegBasic ⟨6, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 3 = true := by decide +kernel
theorem cert_degB_32 : checkDegBasic ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_33 : checkDegBasic ⟨7, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ 4 = true := by decide +kernel
theorem cert_degB_34 : checkDegBasic ⟨7, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 3 = true := by decide +kernel

-- 3) Stage-2 3-Colour Local Neighbourhood Tau Checker (fast precomputed triples)
def hasIndep (pid : Fin 8) (i : Fin 5) : Nat → List (Fin 42) → List (Fin 42) → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | k + 1, chosen, x :: rest =>
      (chosen.all (fun u => !(specTri42 pid i u x)) && hasIndep pid i k (x :: chosen) rest) ||
      hasIndep pid i (k + 1) chosen rest

structure NTri where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  okA : Bool
  okB : Bool

def lookupBool (asg : List (Nat × Bool)) (d : Nat) : Option Bool :=
  match asg.find? (fun p => p.1 == d) with
  | some (_, v) => some v
  | none => none

def trisPartialOk (tris : List NTri) (asg : List (Nat × Bool)) : Bool :=
  tris.all fun t =>
    match lookupBool asg t.d1, lookupBool asg t.d2, lookupBool asg t.d3 with
    | some true, some true, some true => t.okA
    | some false, some false, some false => t.okB
    | _, _, _ => true

def can2ColNTri (tris : List NTri) : List Nat → List (Nat × Bool) → Bool
  | [], asg => trisPartialOk tris asg
  | d :: ds, asg =>
      let a1 := (d, true) :: asg
      let a2 := (d, false) :: asg
      (trisPartialOk tris a1 && can2ColNTri tris ds a1) ||
      (trisPartialOk tris a2 && can2ColNTri tris ds a2)

def qRealizable3 (pid : Fin 8) (i a b : Fin 5) (Q : List (Fin 42)) : Bool :=
  let forcedDiffs := Q.flatMap fun u => Q.filterMap fun v =>
    if u.val < v.val && !(specTri42 pid i u v) then
      let d := diff42 u v
      match specForced pid d with
      | some c => some (rep42 d.val, c == a)
      | none => none
    else none
  let allDiffs := (Q.flatMap fun u => Q.filterMap fun v =>
    if u.val < v.val && !(specTri42 pid i u v) then some (rep42 (v.val + 42 - u.val)) else none).eraseDups
  let unk := allDiffs.filter fun d => !(forcedDiffs.any (fun p => p.1 == d))
  let tris : List NTri := Q.flatMap fun u => Q.flatMap fun v =>
    if u.val < v.val && !(specTri42 pid i u v) then
      Q.filterMap fun w =>
        if v.val < w.val && !(specTri42 pid i u w) && !(specTri42 pid i v w) then
          let okA := isTri42 pid a u v w
          let okB := isTri42 pid b u v w
          if okA && okB then none
          else some ⟨rep42 (v.val + 42 - u.val), rep42 (w.val + 42 - u.val), rep42 (w.val + 42 - v.val), okA, okB⟩
        else none
    else []
  trisPartialOk tris forcedDiffs && can2ColNTri tris unk forcedDiffs

def tauPairOk3 (pid : Fin 8) (i a b : Fin 5) (u v : Fin 42) : Bool :=
  let d := diff42 u v
  match specForced pid d with
  | none => true
  | some c => if specTri42 pid i u v then (c == i || c == a || c == b) else (c == a || c == b)

def checkLocalTauDFS (pid : Fin 8) (i a b : Fin 5) (k : Nat) :
    List (Fin 42) → List (Fin 42) → Bool
  | chosen, [] =>
      if chosen.length ≤ k + 1 then true
      else hasIndep pid i (chosen.length - k) [] chosen || !(qRealizable3 pid i a b chosen)
  | chosen, x :: rest =>
      let take := !(chosen.all (fun u => tauPairOk3 pid i a b u x)) ||
                  checkLocalTauDFS pid i a b k (x :: chosen) rest
      take && checkLocalTauDFS pid i a b k chosen rest

def checkLocalTau (pid : Fin 8) (i a b : Fin 5) (k : Nat) : Bool :=
  checkLocalTauDFS pid i a b k [] (specVerts42 pid i)

theorem cert_lt3_0 : checkLocalTau ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 3 = true := by decide +kernel
theorem cert_lt3_1 : checkLocalTau ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_2 : checkLocalTau ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_3 : checkLocalTau ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_4 : checkLocalTau ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_5 : checkLocalTau ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 3 = true := by decide +kernel
theorem cert_lt3_6 : checkLocalTau ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 3 = true := by decide +kernel
theorem cert_lt3_7 : checkLocalTau ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_8 : checkLocalTau ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_9 : checkLocalTau ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ 5 = true := by decide +kernel
theorem cert_lt3_10 : checkLocalTau ⟨4, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 3 = true := by decide +kernel
theorem cert_lt3_11 : checkLocalTau ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_12 : checkLocalTau ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_13 : checkLocalTau ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_14 : checkLocalTau ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ 2 = true := by decide +kernel
theorem cert_lt3_15 : checkLocalTau ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ 3 = true := by decide +kernel
theorem cert_lt3_16 : checkLocalTau ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ 2 = true := by decide +kernel

-- 4) Stage-3 Explicit-Witness Connected 2-Colour Closure Certificates (ZERO search!)
inductive Refute where
  | badDiff (u v : Nat)
  | badTri (u v x : Nat) (colA : Bool)
  | prop (p q r : Nat) (colA : Bool) (next : Refute)
  | branch (d : Nat) (leftA rightB : Refute)
  deriving Repr, DecidableEq

inductive ExtWit where
  | inReach (idx h : Nat) (neg : Bool)
  | refute (r : Refute)
  deriving Repr, DecidableEq

structure Stage3Cert where
  pid : Fin 8
  a : Fin 5
  b : Fin 5
  bound : Nat
  links : List (Nat × Nat)
  reach : List (List Nat)
  baseWits : List ExtWit
  extWits : List (List ExtWit)

def isTri42Nat (pid : Fin 8) (i : Fin 5) (u v w : Nat) : Bool :=
  let d1 : Fin 42 := ⟨(v + 42 - u) % 42, Nat.mod_lt _ (by decide)⟩
  let d2 : Fin 42 := ⟨(w + 42 - u) % 42, Nat.mod_lt _ (by decide)⟩
  specTri42 pid i d1 d2

def forcedNat (pid : Fin 8) (d : Nat) : Option (Fin 5) :=
  specForced pid ⟨d % 42, Nat.mod_lt _ (by decide)⟩

def lookupAsg (pid : Fin 8) (a b : Fin 5) (extra : List (Nat × Bool)) (d : Nat) : Option Bool :=
  let r := rep42 d
  match extra.find? (fun p => p.1 == r) with
  | some (_, v) => some v
  | none =>
      match forcedNat pid r with
      | some c => if c == a then some true else if c == b then some false else none
      | none => none

def checkRefute (pid : Fin 8) (a b : Fin 5) (w : List Nat) (extra : List (Nat × Bool)) : Refute → Bool
  | .badDiff u v =>
      u ∈ w && v ∈ w && u != v &&
      match forcedNat pid (rep42 (v + 42 - u)) with
      | some c => c != a && c != b
      | none => false
  | .badTri u v x colA =>
      u ∈ w && v ∈ w && x ∈ w && u != v && v != x && u != x &&
      lookupAsg pid a b extra (v + 42 - u) == some colA &&
      lookupAsg pid a b extra (x + 42 - u) == some colA &&
      lookupAsg pid a b extra (x + 42 - v) == some colA &&
      !(isTri42Nat pid (if colA then a else b) u v x)
  | .prop p q r colA next =>
      p ∈ w && q ∈ w && r ∈ w && p != q && q != r && p != r &&
      lookupAsg pid a b extra (q + 42 - p) == some colA &&
      lookupAsg pid a b extra (r + 42 - p) == some colA &&
      !(isTri42Nat pid (if colA then a else b) p q r) &&
      checkRefute pid a b w ((rep42 (r + 42 - q), !colA) :: extra) next
  | .branch d lt rt =>
      checkRefute pid a b w ((rep42 d, true) :: extra) lt &&
      checkRefute pid a b w ((rep42 d, false) :: extra) rt

def affImg (h : Nat) (neg : Bool) (z : Nat) : Nat :=
  if neg then (h + 42 - z % 42) % 42 else (z + 42 - h % 42) % 42

def checkExtWit (cert : Stage3Cert) (w : List Nat) : ExtWit → Bool
  | .refute r => checkRefute cert.pid cert.a cert.b w [] r
  | .inReach idx h neg =>
      match cert.reach[idx]? with
      | none => false
      | some target =>
          target.length == w.length &&
          w.all (fun z => affImg h neg z ∈ target)

def mkExt (w : List Nat) (p x y : Nat) : Option (List Nat) :=
  let v1 := (p + x) % 42
  let v2 := (p + y) % 42
  let w1 := if v1 ∈ w then w else v1 :: w
  let w2 := if v2 ∈ w1 then w1 else v2 :: w1
  if w2.length > w.length then some w2 else none

def listExts (links : List (Nat × Nat)) (w : List Nat) : List (List Nat) :=
  w.flatMap fun p => links.filterMap fun (x, y) => mkExt w p x y

def checkZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && checkZip f xs ys
  | _, _ => false

def hasOpp6 (pid : Fin 8) (a b : Fin 5) (w : List Nat) : Bool :=
  match w with
  | [u0, u1, u2, u3, u4, u5] =>
      let splits := [
        ((u0, u1, u2), (u3, u4, u5)), ((u0, u1, u3), (u2, u4, u5)),
        ((u0, u1, u4), (u2, u3, u5)), ((u0, u1, u5), (u2, u3, u4)),
        ((u0, u2, u3), (u1, u4, u5)), ((u0, u2, u4), (u1, u3, u5)),
        ((u0, u2, u5), (u1, u3, u4)), ((u0, u3, u4), (u1, u2, u5)),
        ((u0, u3, u5), (u1, u2, u4)), ((u0, u4, u5), (u1, u2, u3))]
      splits.any fun ((p1, p2, p3), (q1, q2, q3)) =>
        (isTri42Nat pid a p1 p2 p3 && isTri42Nat pid b q1 q2 q3) ||
        (isTri42Nat pid b p1 p2 p3 && isTri42Nat pid a q1 q2 q3)
  | _ => false

def checkStage3Cert (cert : Stage3Cert) : Bool :=
  let linksComplete :=
    (specVerts42 cert.pid cert.a).all (fun x => (specVerts42 cert.pid cert.a).all (fun y =>
      !(x.val < y.val && specTri42 cert.pid cert.a x y) || (x.val, y.val) ∈ cert.links)) &&
    (specVerts42 cert.pid cert.b).all (fun x => (specVerts42 cert.pid cert.b).all (fun y =>
      !(x.val < y.val && specTri42 cert.pid cert.b x y) || (x.val, y.val) ∈ cert.links))
  let reachOk := cert.reach.all fun w =>
    w.Nodup && w.all (fun z => z < 42) && decide (w.length ≤ cert.bound) &&
    (cert.bound > 6 || !(hasOpp6 cert.pid cert.a cert.b w))
  let baseOk := checkZip (fun (x, y) wit => checkExtWit cert [0, x, y] wit) cert.links cert.baseWits
  let extsOk := checkZip (fun w wits => checkZip (checkExtWit cert) (listExts cert.links w) wits) cert.reach cert.extWits
  linksComplete && reachOk && baseOk && extsOk

def s3Cert_0 : Stage3Cert := {
  pid := ⟨0, by decide⟩, a := ⟨1, by decide⟩, b := ⟨2, by decide⟩, bound := 6,
  links := [(10, 26), (14, 28), (16, 26), (16, 32)],
  reach := [[0, 10, 26], [0, 14, 28], [0, 6, 16, 32], [0, 6, 16, 22, 32]],
  baseWits := [.inReach 0 0 false, .inReach 1 0 false, .inReach 0 16 false, .inReach 0 0 true],
  extWits := [
    [.refute (.badDiff 10 14), .inReach 2 10 false, .inReach 3 10 false, .inReach 3 0 true, .refute (.badDiff 0 38), .inReach 2 0 true, .inReach 2 0 true, .refute (.badDiff 0 12), .inReach 2 10 false],
    [.refute (.badDiff 10 14), .refute (.badDiff 14 16), .refute (.badDiff 14 16), .refute (.badDiff 0 40), .refute (.badDiff 0 30), .refute (.badDiff 0 4), .refute (.badDiff 0 12), .refute (.badDiff 0 2), .refute (.badDiff 0 2)],
    [.refute (.badDiff 6 10), .refute (.badDiff 14 16), .inReach 3 6 true, .refute (.badDiff 16 20), .inReach 3 0 false, .refute (.badDiff 0 38), .inReach 3 6 true, .refute (.badDiff 0 2), .refute (.badDiff 0 4), .inReach 3 0 false],
    [.refute (.badDiff 6 10), .refute (.badDiff 14 16), .refute (.badDiff 22 26), .refute (.badDiff 16 20), .refute (.badDiff 0 38), .refute (.badDiff 22 26), .refute (.badDiff 0 2), .refute (.badDiff 6 8), .refute (.badDiff 0 38), .refute (.badDiff 0 12), .refute (.badDiff 0 4)]
  ]
}
theorem cert_s3_0 : checkStage3Cert s3Cert_0 = true := by decide +kernel

def s3Cert_1 : Stage3Cert := {
  pid := ⟨1, by decide⟩, a := ⟨0, by decide⟩, b := ⟨3, by decide⟩, bound := 6,
  links := [(2, 4), (2, 40), (38, 40)],
  reach := [[0, 2, 4], [0, 2, 4, 6], [0, 2, 4, 6, 8]],
  baseWits := [.inReach 0 0 false, .inReach 0 2 true, .inReach 0 0 true],
  extWits := [
    [.inReach 1 4 true, .inReach 2 4 true, .inReach 1 0 false, .inReach 1 4 true, .inReach 2 0 false, .inReach 1 0 false],
    [.inReach 2 6 true, .refute (.badDiff 6 38), .inReach 2 6 true, .inReach 2 0 false, .refute (.badDiff 0 10), .inReach 2 0 false],
    [.refute (.badDiff 8 40), .refute (.badDiff 6 38), .refute (.badDiff 8 40), .refute (.badDiff 0 10), .refute (.badDiff 0 10), .refute (.badDiff 0 10)]
  ]
}
theorem cert_s3_1 : checkStage3Cert s3Cert_1 = true := by decide +kernel

def s3Cert_2 : Stage3Cert := {
  pid := ⟨1, by decide⟩, a := ⟨1, by decide⟩, b := ⟨3, by decide⟩, bound := 7,
  links := [(12, 27), (15, 27), (15, 30)],
  reach := [[0, 12, 27], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 3, 12, 15, 27, 30], [0, 3, 6, 15, 18, 30, 33]],
  baseWits := [.inReach 0 0 false, .inReach 0 15 false, .inReach 0 0 true],
  extWits := [
    [.inReach 1 12 false, .inReach 2 12 false, .inReach 2 0 true, .inReach 1 0 true, .inReach 1 0 true, .inReach 1 12 false],
    [.inReach 3 0 false, .inReach 2 3 true, .inReach 2 0 false, .inReach 3 3 true, .inReach 2 3 true, .inReach 2 0 false],
    [.inReach 4 12 false, .inReach 3 15 false, .inReach 3 3 true, .inReach 3 15 false, .inReach 3 3 true, .inReach 4 0 false],
    [.inReach 4 12 false, .refute (.prop 15 0 3 true (.prop 0 12 30 true (.prop 15 12 18 false (.prop 27 0 33 true (.prop 15 12 33 false (.badTri 12 18 33 true)))))), .refute (.prop 15 0 3 true (.prop 0 3 39 false (.prop 12 0 24 true (.prop 0 3 24 false (.badTri 3 24 30 true))))), .inReach 4 3 true, .inReach 4 3 true, .inReach 4 12 false],
    [.refute (.prop 15 0 3 true (.prop 3 0 6 false (.badTri 0 6 12 true))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 0 6 27 true (.badTri 3 6 27 false)))))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 3 0 21 false (.badTri 0 6 21 true)))))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.badTri 0 6 36 true))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 0 6 27 true (.badTri 3 6 27 false)))))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 3 0 21 false (.badTri 0 6 21 true))))))]
  ]
}
theorem cert_s3_2 : checkStage3Cert s3Cert_2 = true := by decide +kernel

def s3Cert_3 : Stage3Cert := {
  pid := ⟨2, by decide⟩, a := ⟨0, by decide⟩, b := ⟨2, by decide⟩, bound := 6,
  links := [(2, 4), (2, 40), (14, 28), (38, 40)],
  reach := [[0, 2, 4], [0, 14, 28], [0, 2, 4, 6], [0, 2, 4, 6, 8]],
  baseWits := [.inReach 0 0 false, .inReach 0 2 true, .inReach 1 0 false, .inReach 0 0 true],
  extWits := [
    [.inReach 2 4 true, .refute (.badDiff 2 14), .inReach 3 4 true, .inReach 2 0 false, .refute (.badDiff 0 16), .inReach 2 4 true, .inReach 3 0 false, .inReach 2 0 false, .refute (.badDiff 0 32)],
    [.refute (.badDiff 2 14), .refute (.badDiff 2 14), .refute (.badDiff 14 40), .refute (.badDiff 0 16), .refute (.badDiff 0 12), .refute (.badDiff 0 10), .refute (.badDiff 0 30), .refute (.badDiff 0 26), .refute (.badDiff 0 26)],
    [.inReach 3 6 true, .refute (.badDiff 2 14), .refute (.badDiff 6 38), .refute (.badDiff 0 16), .inReach 3 6 true, .inReach 3 0 false, .refute (.badDiff 0 32), .refute (.badDiff 0 10), .inReach 3 0 false, .refute (.badDiff 2 34)],
    [.refute (.badDiff 8 40), .refute (.badDiff 2 14), .refute (.badDiff 6 38), .refute (.badDiff 0 16), .refute (.badDiff 8 40), .refute (.badDiff 0 32), .refute (.badDiff 0 10), .refute (.badDiff 2 34), .refute (.badDiff 0 10), .refute (.badDiff 0 10), .refute (.badDiff 4 36)]
  ]
}
theorem cert_s3_3 : checkStage3Cert s3Cert_3 = true := by decide +kernel

def s3Cert_4 : Stage3Cert := {
  pid := ⟨3, by decide⟩, a := ⟨1, by decide⟩, b := ⟨2, by decide⟩, bound := 7,
  links := [(12, 27), (14, 28), (15, 27), (15, 30)],
  reach := [[0, 12, 27], [0, 14, 28], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 1, 13, 14, 28], [0, 3, 12, 15, 27, 30], [0, 3, 6, 15, 18, 30, 33]],
  baseWits := [.inReach 0 0 false, .inReach 1 0 false, .inReach 0 15 false, .inReach 0 0 true],
  extWits := [
    [.refute (.badDiff 12 14), .inReach 2 12 false, .inReach 3 12 false, .inReach 3 0 true, .refute (.badDiff 0 26), .inReach 2 0 true, .inReach 2 0 true, .inReach 4 13 true, .inReach 2 12 false],
    [.refute (.badDiff 12 14), .inReach 4 14 false, .refute (.badDiff 14 30), .refute (.badDiff 0 26), .inReach 4 0 true, .refute (.badDiff 0 2), .refute (.badDiff 0 40), .inReach 4 0 false, .refute (.badDiff 0 16)],
    [.inReach 5 0 false, .refute (.badDiff 14 30), .inReach 3 3 true, .refute (.badDiff 15 17), .inReach 3 0 false, .inReach 5 3 true, .inReach 3 3 true, .refute (.badDiff 1 3), .refute (.badDiff 0 2), .inReach 3 0 false],
    [.inReach 6 12 false, .refute (.badDiff 14 18), .inReach 5 15 false, .refute (.badDiff 15 17), .inReach 5 3 true, .inReach 5 15 false, .refute (.badDiff 1 3), .refute (.badDiff 0 4), .inReach 5 3 true, .inReach 6 0 false, .refute (.badDiff 0 2)],
    [.refute (.badDiff 1 27), .refute (.badDiff 1 27), .refute (.badDiff 13 15), .refute (.badDiff 13 15), .refute (.badDiff 0 16), .refute (.badDiff 0 16), .refute (.badDiff 0 40), .refute (.badDiff 1 27), .refute (.badDiff 0 40), .refute (.badDiff 0 26), .refute (.badDiff 1 41), .refute (.badDiff 0 2), .refute (.badDiff 0 40), .refute (.badDiff 0 16)],
    [.refute (.badDiff 12 14), .refute (.badDiff 15 17), .inReach 6 12 false, .refute (.prop 15 0 3 true (.prop 0 12 30 true (.prop 15 12 18 false (.prop 27 0 33 true (.prop 15 12 33 false (.badTri 12 18 33 true)))))), .refute (.prop 15 0 3 true (.prop 0 3 39 false (.prop 12 0 24 true (.prop 0 3 24 false (.badTri 3 24 30 true))))), .refute (.badDiff 0 26), .inReach 6 3 true, .refute (.badDiff 1 3), .inReach 6 3 true, .refute (.badDiff 3 13), .refute (.badDiff 0 2), .inReach 6 12 false],
    [.refute (.prop 15 0 3 true (.prop 3 0 6 false (.badTri 0 6 12 true))), .refute (.badDiff 14 18), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 0 6 27 true (.badTri 3 6 27 false)))))), .refute (.badDiff 15 17), .refute (.badDiff 18 20), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 3 0 21 false (.badTri 0 6 21 true)))))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.badTri 0 6 36 true))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 0 6 27 true (.badTri 3 6 27 false)))))), .refute (.badDiff 1 3), .refute (.badDiff 0 4), .refute (.badDiff 0 2), .refute (.badDiff 3 5), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 3 0 21 false (.badTri 0 6 21 true))))))]
  ]
}
theorem cert_s3_4 : checkStage3Cert s3Cert_4 = true := by decide +kernel

def s3Cert_5 : Stage3Cert := {
  pid := ⟨4, by decide⟩, a := ⟨1, by decide⟩, b := ⟨2, by decide⟩, bound := 6,
  links := [(10, 26), (16, 26), (16, 32)],
  reach := [[0, 10, 26], [0, 6, 16, 32], [0, 6, 16, 22, 32]],
  baseWits := [.inReach 0 0 false, .inReach 0 16 false, .inReach 0 0 true],
  extWits := [
    [.inReach 1 10 false, .inReach 2 10 false, .inReach 2 0 true, .inReach 1 0 true, .inReach 1 0 true, .inReach 1 10 false],
    [.refute (.badDiff 6 10), .inReach 2 6 true, .inReach 2 0 false, .refute (.badDiff 0 38), .inReach 2 6 true, .inReach 2 0 false],
    [.refute (.badDiff 6 10), .refute (.badDiff 22 26), .refute (.badDiff 0 38), .refute (.badDiff 22 26), .refute (.badDiff 0 38), .refute (.badDiff 0 12)]
  ]
}
theorem cert_s3_5 : checkStage3Cert s3Cert_5 = true := by decide +kernel

def s3Cert_6 : Stage3Cert := {
  pid := ⟨6, by decide⟩, a := ⟨0, by decide⟩, b := ⟨3, by decide⟩, bound := 7,
  links := [(2, 4), (2, 18), (2, 26), (2, 40), (10, 26), (16, 18), (16, 26), (16, 32), (16, 40), (24, 26), (24, 40), (38, 40)],
  reach := [[0, 2, 4], [0, 2, 18], [0, 10, 26], [0, 2, 4, 20], [0, 2, 4, 6], [0, 2, 4, 10, 26], [0, 2, 4, 20, 22], [0, 2, 4, 6, 22], [0, 2, 4, 6, 8], [0, 2, 18, 26], [0, 2, 10, 18, 26], [0, 2, 8, 24, 26], [0, 2, 4, 20, 26], [0, 2, 18, 20], [0, 2, 10, 26], [0, 2, 8, 10, 26], [0, 2, 8, 18, 34], [0, 6, 16, 32], [0, 6, 16, 22, 32], [0, 2, 4, 10, 20, 26], [0, 2, 4, 20, 22, 26], [0, 2, 4, 6, 22, 26], [0, 2, 4, 6, 8, 24], [0, 2, 4, 20, 22, 24], [0, 2, 4, 8, 24, 26], [0, 2, 4, 8, 10, 26], [0, 2, 4, 10, 20, 36], [0, 2, 4, 6, 10, 26], [0, 2, 4, 6, 22, 24], [0, 2, 4, 6, 8, 10], [0, 2, 4, 6, 8, 10, 26], [0, 2, 4, 10, 20, 26, 36], [0, 2, 4, 6, 22, 24, 26], [0, 2, 4, 6, 8, 24, 26], [0, 2, 8, 18, 24, 26], [0, 2, 8, 10, 18, 26], [0, 2, 8, 18, 26, 34], [0, 2, 8, 24, 26, 34], [0, 2, 10, 18, 26, 34], [0, 2, 8, 18, 24, 26, 34], [0, 2, 8, 10, 18, 26, 34], [0, 2, 6, 8, 24, 26], [0, 2, 8, 18, 24, 34], [0, 2, 8, 10, 18, 34], [0, 4, 10, 20, 26, 36]],
  baseWits := [.inReach 0 0 false, .inReach 1 0 false, .inReach 1 2 true, .inReach 0 2 true, .inReach 2 0 false, .inReach 1 18 true, .inReach 2 16 false, .inReach 2 0 true, .inReach 1 40 false, .inReach 1 24 false, .inReach 1 0 true, .inReach 0 0 true],
  extWits := [
    [.refute (.badDiff 4 18), .inReach 3 4 true, .inReach 4 4 true, .inReach 5 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 6 4 true, .inReach 7 4 true, .inReach 8 4 true, .inReach 4 0 false, .inReach 3 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 3 4 true, .inReach 4 4 true, .inReach 8 0 false, .inReach 7 0 false, .refute (.badDiff 0 30), .inReach 4 0 false, .refute (.badDiff 0 14), .inReach 6 0 false, .refute (.badDiff 0 30), .inReach 5 4 true, .inReach 3 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28)],
    [.refute (.badDiff 4 18), .inReach 9 0 false, .inReach 3 40 false, .inReach 10 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 11 26 true, .inReach 12 2 true, .inReach 7 38 false, .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .inReach 13 0 false, .refute (.badDiff 0 28), .inReach 14 2 true, .refute (.badDiff 0 28), .inReach 9 0 false, .inReach 3 40 false, .inReach 6 22 true, .inReach 11 2 true, .inReach 13 0 false, .refute (.badDiff 2 16), .refute (.badDiff 0 28), .inReach 15 2 true, .inReach 14 2 true, .inReach 16 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14)],
    [.inReach 5 0 false, .inReach 10 0 false, .inReach 14 0 false, .refute (.badDiff 10 40), .inReach 16 18 true, .inReach 17 10 false, .inReach 18 10 false, .refute (.badDiff 10 40), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .inReach 18 0 true, .refute (.badDiff 0 28), .inReach 17 0 true, .inReach 14 10 true, .inReach 16 34 false, .inReach 10 10 true, .inReach 5 10 true, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 17 0 true, .inReach 14 0 false, .inReach 17 10 false, .refute (.badDiff 10 24), .inReach 14 10 true, .refute (.badDiff 10 24), .refute (.badDiff 10 22)],
    [.refute (.badDiff 4 18), .inReach 12 0 false, .inReach 7 40 false, .inReach 19 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 20 4 true, .inReach 21 4 true, .inReach 22 38 false, .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 12 0 false, .inReach 7 40 false, .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .inReach 6 0 false, .refute (.badDiff 0 30), .inReach 5 4 true, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 23 0 false, .inReach 24 4 true, .inReach 6 0 false, .refute (.badDiff 4 18), .refute (.badDiff 0 30), .inReach 25 4 true, .inReach 5 4 true, .inReach 26 0 false, .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16)],
    [.refute (.badDiff 4 18), .inReach 7 6 true, .inReach 8 6 true, .inReach 27 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 28 6 true, .inReach 22 6 true, .inReach 29 6 true, .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 7 6 true, .inReach 8 6 true, .inReach 8 0 false, .inReach 7 0 false, .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 29 0 false, .inReach 22 0 false, .refute (.badDiff 2 32), .inReach 8 0 false, .refute (.badDiff 2 16), .inReach 28 0 false, .refute (.badDiff 2 32), .inReach 27 6 true, .inReach 7 0 false, .refute (.badDiff 0 30), .refute (.badDiff 0 30)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .inReach 27 0 false, .inReach 19 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .inReach 30 0 false, .refute (.badDiff 10 22), .refute (.badDiff 0 30), .inReach 27 0 false, .refute (.badDiff 0 14), .refute (.badDiff 10 22), .refute (.badDiff 0 30), .inReach 31 0 false, .inReach 19 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .inReach 31 0 false, .refute (.badDiff 0 28), .inReach 26 4 true, .inReach 25 0 false, .refute (.badDiff 4 34), .refute (.badDiff 4 34), .inReach 30 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 26 4 true, .refute (.badDiff 2 16), .refute (.badDiff 10 24), .inReach 25 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 22)],
    [.refute (.badDiff 4 18), .inReach 20 0 false, .inReach 28 40 false, .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 32 20 false, .inReach 32 4 true, .inReach 33 4 true, .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 20 0 false, .inReach 28 40 false, .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.badDiff 22 36), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 23 0 false, .inReach 24 4 true, .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 22 36), .refute (.badDiff 22 36), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .inReach 32 20 false, .inReach 32 4 true, .refute (.badDiff 6 20), .inReach 23 0 false, .refute (.badDiff 2 32), .inReach 33 4 true, .refute (.badDiff 6 20), .refute (.badDiff 0 12), .inReach 24 4 true, .refute (.badDiff 6 20), .refute (.badDiff 4 18)],
    [.refute (.badDiff 4 18), .inReach 21 0 false, .inReach 22 40 false, .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 32 0 false, .inReach 33 6 true, .inReach 30 6 true, .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 21 0 false, .inReach 22 40 false, .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 2 16), .inReach 28 0 false, .refute (.badDiff 2 32), .inReach 27 6 true, .refute (.badDiff 0 30), .refute (.badDiff 0 30), .inReach 32 0 false, .inReach 33 6 true, .inReach 28 0 false, .refute (.badDiff 6 20), .refute (.badDiff 2 32), .inReach 30 6 true, .inReach 27 6 true, .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 4 18)],
    [.refute (.badDiff 4 18), .inReach 22 8 true, .inReach 29 8 true, .inReach 30 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 33 0 false, .inReach 30 8 true, .refute (.badDiff 8 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 22 8 true, .inReach 29 8 true, .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 29 0 false, .inReach 22 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 0 12), .inReach 30 0 false, .refute (.badDiff 4 34), .inReach 29 0 false, .refute (.badDiff 4 18), .inReach 33 0 false, .refute (.badDiff 4 34), .inReach 30 8 true, .inReach 22 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 32)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .inReach 10 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 11 26 true, .refute (.badDiff 26 40), .refute (.badDiff 26 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .inReach 11 18 false, .refute (.badDiff 0 28), .inReach 10 2 true, .refute (.badDiff 0 28), .refute (.badDiff 26 40), .inReach 24 18 false, .inReach 34 2 true, .inReach 11 18 false, .refute (.badDiff 2 16), .refute (.badDiff 0 28), .inReach 35 2 true, .inReach 10 2 true, .inReach 36 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 36 2 true, .inReach 10 0 false, .refute (.badDiff 2 16), .inReach 11 26 true, .inReach 35 0 false, .inReach 34 0 false, .inReach 24 26 true],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .inReach 37 18 false, .refute (.badDiff 0 28), .inReach 38 0 false, .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .inReach 39 2 true, .refute (.badDiff 0 28), .inReach 36 2 true, .inReach 35 0 false, .inReach 40 2 true, .inReach 40 0 false, .refute (.badDiff 6 18), .refute (.badDiff 10 22), .inReach 39 2 true, .inReach 37 18 false, .refute (.badDiff 2 16), .refute (.badDiff 0 28), .inReach 40 2 true, .inReach 38 0 false, .inReach 40 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 36 2 true, .refute (.badDiff 2 16), .refute (.badDiff 10 24), .inReach 35 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 22)],
    [.inReach 24 0 false, .inReach 34 0 false, .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .inReach 33 0 false, .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 24 0 false, .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 39 0 false, .inReach 34 0 false, .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .inReach 39 0 false, .inReach 37 0 false, .refute (.badDiff 26 40), .inReach 41 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 32), .inReach 33 0 false, .refute (.badDiff 0 28), .refute (.badDiff 8 22), .inReach 37 0 false, .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .inReach 41 0 false, .refute (.badDiff 8 22), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .inReach 19 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 20 4 true, .refute (.badDiff 26 40), .refute (.badDiff 26 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .inReach 20 0 false, .refute (.badDiff 0 30), .inReach 19 4 true, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 32 20 false, .refute (.badDiff 26 38), .inReach 20 0 false, .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 26 38), .inReach 19 4 true, .inReach 31 0 false, .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 31 0 false, .inReach 19 0 false, .refute (.badDiff 2 16), .inReach 20 4 true, .refute (.badDiff 8 20), .refute (.badDiff 8 20), .inReach 32 20 false],
    [.refute (.badDiff 4 18), .inReach 11 18 false, .inReach 6 40 false, .inReach 37 18 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 41 18 false, .inReach 20 40 false, .inReach 28 38 false, .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 20 34), .refute (.badDiff 0 28), .inReach 11 18 false, .inReach 6 40 false, .inReach 6 22 true, .inReach 11 2 true, .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 20 34), .refute (.badDiff 20 34), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .inReach 28 24 true, .inReach 20 22 true, .refute (.badDiff 4 18), .inReach 6 22 true, .refute (.badDiff 0 30), .inReach 41 2 true, .refute (.badDiff 4 18), .inReach 37 2 true, .inReach 11 2 true, .refute (.badDiff 4 18), .refute (.badDiff 2 16)],
    [.inReach 5 0 false, .inReach 10 0 false, .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .inReach 27 0 false, .inReach 19 0 false, .refute (.badDiff 0 28), .inReach 5 0 false, .refute (.badDiff 0 12), .inReach 37 18 false, .refute (.badDiff 0 28), .inReach 38 0 false, .inReach 10 0 false, .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .inReach 42 2 true, .refute (.badDiff 0 28), .inReach 16 2 true, .inReach 15 0 false, .inReach 43 2 true, .inReach 35 10 true, .inReach 25 10 true, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 16 2 true, .refute (.badDiff 2 16), .refute (.badDiff 10 24), .inReach 15 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 22)],
    [.inReach 25 0 false, .inReach 35 0 false, .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .inReach 30 0 false, .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 25 0 false, .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 40 0 false, .inReach 35 0 false, .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 0 12), .inReach 35 10 true, .inReach 25 10 true, .inReach 40 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .inReach 30 0 false, .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .inReach 35 10 true, .inReach 25 10 true, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .inReach 36 0 false, .inReach 26 40 false, .inReach 40 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 39 0 false, .inReach 31 2 true, .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 36 0 false, .inReach 26 40 false, .refute (.badDiff 0 12), .inReach 40 0 false, .inReach 43 0 false, .refute (.badDiff 6 18), .inReach 39 0 false, .inReach 42 0 false, .inReach 31 2 true, .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .inReach 43 0 false, .inReach 42 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 44 6 false, .refute (.badDiff 6 18), .inReach 18 6 true, .inReach 16 40 false, .inReach 42 24 false, .inReach 36 40 false, .inReach 26 38 false, .inReach 26 10 true, .inReach 36 8 true, .inReach 16 8 true, .refute (.badDiff 4 16), .inReach 42 24 true, .inReach 18 0 false, .inReach 44 0 true, .refute (.badDiff 4 16), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 2 16), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 0 14), .inReach 18 6 true, .refute (.badDiff 6 34), .refute (.badDiff 0 14), .inReach 16 40 false, .refute (.badDiff 0 14), .refute (.badDiff 0 12), .refute (.badDiff 6 34), .refute (.badDiff 6 34), .refute (.badDiff 6 34), .refute (.badDiff 0 30), .inReach 16 8 true, .inReach 18 0 false, .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 0 14), .refute (.badDiff 0 28)],
    [.refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 22), .refute (.badDiff 6 18), .inReach 44 22 false, .inReach 42 40 false, .inReach 31 22 false, .inReach 39 24 true, .inReach 31 0 true, .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 4 16), .inReach 42 24 true, .inReach 44 0 true, .refute (.badDiff 4 16), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 2 16), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 0 14), .inReach 44 22 false, .refute (.badDiff 6 34), .refute (.badDiff 0 14), .inReach 42 40 false, .refute (.badDiff 0 14), .refute (.badDiff 0 12), .inReach 31 22 false, .inReach 39 24 true, .inReach 42 24 true, .refute (.badDiff 6 20), .inReach 31 0 true, .inReach 44 0 true, .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 4 16), .refute (.badDiff 4 16), .refute (.badDiff 6 18), .refute (.badDiff 6 34), .refute (.badDiff 6 34), .refute (.badDiff 6 34), .refute (.badDiff 0 30), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 0 14), .refute (.badDiff 0 28)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 10 22), .refute (.badDiff 0 30), .inReach 31 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .inReach 31 0 false, .refute (.badDiff 0 28), .inReach 31 0 false, .refute (.badDiff 8 20), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .refute (.badDiff 6 20), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 10 38), .inReach 31 0 false, .inReach 31 0 false, .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 31 0 false, .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 10 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 32 20 false, .refute (.badDiff 26 40), .refute (.badDiff 26 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.badDiff 22 36), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 32 20 false, .refute (.badDiff 26 38), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 22 36), .refute (.badDiff 22 36), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .inReach 32 20 false, .refute (.badDiff 26 40), .refute (.badDiff 6 20), .inReach 32 20 false, .refute (.badDiff 2 32), .refute (.badDiff 26 38), .refute (.badDiff 6 20), .refute (.badDiff 0 12), .refute (.badDiff 26 38), .refute (.badDiff 6 20), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 2 16), .inReach 32 20 false, .refute (.badDiff 8 20), .refute (.badDiff 8 20), .inReach 32 20 false],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 32 0 false, .refute (.badDiff 26 40), .refute (.badDiff 26 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 2 16), .inReach 32 0 false, .refute (.badDiff 2 32), .refute (.badDiff 26 38), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .inReach 32 0 false, .refute (.badDiff 26 40), .inReach 32 0 false, .refute (.badDiff 6 20), .refute (.badDiff 2 32), .refute (.badDiff 26 38), .refute (.badDiff 26 38), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 10 22), .refute (.badDiff 2 16), .inReach 32 0 false, .refute (.badDiff 8 22), .refute (.badDiff 8 22), .inReach 32 0 false],
    [.refute (.badDiff 4 18), .inReach 33 0 false, .inReach 30 8 true, .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 33 0 false, .inReach 30 8 true, .refute (.badDiff 8 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 33 0 false, .inReach 30 8 true, .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 4 18), .inReach 33 0 false, .refute (.badDiff 4 34), .inReach 30 8 true, .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 0 28), .inReach 33 0 false, .inReach 33 0 false, .refute (.badDiff 8 22), .refute (.badDiff 4 34), .inReach 30 8 true, .inReach 30 8 true, .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 6 20)],
    [.refute (.badDiff 4 18), .inReach 32 20 false, .inReach 32 4 true, .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 32 20 false, .inReach 32 4 true, .refute (.badDiff 24 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 32 20 false, .inReach 32 4 true, .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.badDiff 22 36), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 24 38), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 22 36), .refute (.badDiff 22 36), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .inReach 32 20 false, .inReach 32 4 true, .refute (.badDiff 6 20), .refute (.badDiff 2 32), .refute (.badDiff 24 38), .refute (.badDiff 6 20), .refute (.badDiff 0 12), .refute (.badDiff 24 38), .refute (.badDiff 6 20), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 32 20 false, .refute (.badDiff 8 20), .inReach 32 20 false, .refute (.badDiff 4 34), .inReach 32 4 true, .refute (.badDiff 8 20), .refute (.badDiff 0 14), .inReach 32 4 true, .refute (.badDiff 6 20), .refute (.badDiff 6 20)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .inReach 33 0 false, .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .inReach 33 0 false, .refute (.badDiff 8 22), .refute (.badDiff 0 30), .inReach 33 0 false, .refute (.badDiff 0 14), .refute (.badDiff 8 20), .refute (.badDiff 0 30), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 4 18), .refute (.badDiff 4 34), .refute (.badDiff 26 40), .inReach 33 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 32), .inReach 33 0 false, .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 4 34), .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .inReach 33 0 false, .refute (.badDiff 8 22), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .inReach 30 0 false, .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .inReach 30 0 false, .refute (.badDiff 8 22), .refute (.badDiff 0 30), .inReach 30 0 false, .refute (.badDiff 0 14), .refute (.badDiff 8 20), .refute (.badDiff 0 30), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 34), .inReach 30 0 false, .refute (.badDiff 4 18), .refute (.badDiff 10 24), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .inReach 30 0 false, .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .inReach 30 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .inReach 31 0 false, .refute (.badDiff 10 40), .inReach 31 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 31 0 false, .refute (.badDiff 10 40), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 10 22), .refute (.badDiff 0 30), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .inReach 31 0 false, .inReach 31 0 false, .refute (.badDiff 8 20), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .refute (.badDiff 6 20), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 10 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .refute (.badDiff 10 38), .refute (.badDiff 0 12), .refute (.badDiff 10 38), .refute (.badDiff 4 34), .refute (.badDiff 0 12), .inReach 31 0 false, .refute (.badDiff 4 34), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 32)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .inReach 30 0 false, .refute (.badDiff 10 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 30 0 false, .refute (.badDiff 10 24), .refute (.badDiff 2 32), .inReach 30 0 false, .refute (.badDiff 2 16), .refute (.badDiff 10 22), .refute (.badDiff 2 32), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .inReach 30 0 false, .refute (.badDiff 4 34), .refute (.badDiff 4 34), .inReach 30 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .inReach 30 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 22)],
    [.refute (.badDiff 4 18), .inReach 32 0 false, .inReach 33 6 true, .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 32 0 false, .inReach 33 6 true, .refute (.badDiff 24 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 32 0 false, .inReach 33 6 true, .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 2 16), .refute (.badDiff 2 32), .refute (.badDiff 24 38), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .inReach 32 0 false, .inReach 33 6 true, .refute (.badDiff 6 20), .refute (.badDiff 2 32), .refute (.badDiff 24 38), .refute (.badDiff 24 38), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 32 0 false, .refute (.badDiff 8 22), .inReach 32 0 false, .refute (.badDiff 4 34), .inReach 33 6 true, .refute (.badDiff 8 22), .refute (.badDiff 0 14), .inReach 33 6 true, .refute (.badDiff 8 22), .refute (.badDiff 6 20)],
    [.refute (.badDiff 4 18), .inReach 30 0 false, .refute (.badDiff 10 40), .inReach 30 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .inReach 30 0 false, .refute (.badDiff 10 40), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 0 12), .inReach 30 0 false, .refute (.badDiff 4 34), .refute (.badDiff 4 18), .refute (.badDiff 10 24), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .inReach 30 0 false, .inReach 30 0 false, .refute (.badDiff 4 34), .refute (.badDiff 4 34)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 0 12), .refute (.badDiff 4 34), .refute (.badDiff 4 18), .refute (.badDiff 10 24), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 10 22), .refute (.badDiff 0 30), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 8 20), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .refute (.badDiff 6 20), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 10 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 10 22), .refute (.badDiff 10 38), .refute (.badDiff 0 12), .refute (.badDiff 10 38), .refute (.badDiff 4 34), .refute (.badDiff 0 12), .refute (.badDiff 4 34), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 2 32)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 24 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 2 16), .refute (.badDiff 2 32), .refute (.badDiff 24 38), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 26 40), .refute (.badDiff 6 20), .refute (.badDiff 2 32), .refute (.badDiff 24 38), .refute (.badDiff 24 38), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 4 34), .refute (.badDiff 26 40), .refute (.badDiff 8 22), .refute (.badDiff 0 14), .refute (.badDiff 26 40), .refute (.badDiff 8 22), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 10 22), .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 14), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 4 18), .refute (.badDiff 4 34), .refute (.badDiff 26 40), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 4 34), .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 39 0 false, .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .inReach 39 0 false, .inReach 39 0 false, .refute (.badDiff 26 40), .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .inReach 39 0 false, .inReach 39 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .inReach 39 0 false, .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 40 0 false, .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 0 12), .inReach 40 0 false, .refute (.badDiff 6 18), .inReach 40 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .inReach 40 0 false, .refute (.badDiff 6 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .inReach 40 0 false, .inReach 40 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .inReach 40 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 39 0 false, .refute (.badDiff 26 40), .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 0 12), .inReach 40 0 false, .inReach 40 0 false, .refute (.badDiff 6 18), .inReach 39 0 false, .inReach 39 0 false, .refute (.badDiff 26 40), .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .inReach 40 0 false, .refute (.badDiff 2 16), .inReach 39 0 false, .inReach 40 0 false, .inReach 39 0 false, .refute (.badDiff 8 22), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .inReach 40 0 false, .inReach 39 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.refute (.badDiff 4 34), .inReach 39 0 false, .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .refute (.badDiff 0 28), .refute (.badDiff 4 34), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .inReach 39 0 false, .inReach 39 0 false, .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 34), .inReach 39 0 false, .refute (.badDiff 26 40), .refute (.badDiff 6 34), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 34), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 6 34), .refute (.badDiff 6 34), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .inReach 39 0 false, .refute (.badDiff 10 24), .inReach 39 0 false, .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 20 34), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 20 34), .refute (.badDiff 0 28), .inReach 40 2 true, .inReach 40 0 false, .inReach 40 2 true, .inReach 40 0 false, .refute (.badDiff 6 18), .refute (.badDiff 10 22), .refute (.badDiff 20 34), .refute (.badDiff 20 34), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .inReach 40 2 true, .inReach 40 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 40 2 true, .refute (.badDiff 2 16), .refute (.badDiff 10 24), .inReach 40 0 false, .refute (.badDiff 10 24), .refute (.badDiff 10 22), .refute (.badDiff 10 38), .inReach 40 2 true, .inReach 40 2 true, .refute (.badDiff 2 32), .inReach 40 0 false, .inReach 40 0 false, .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.refute (.badDiff 4 18), .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .refute (.badDiff 26 40), .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 10 40), .refute (.badDiff 0 12), .refute (.badDiff 6 18), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 6 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 22), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.inReach 33 0 false, .refute (.badDiff 6 18), .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 26 40), .refute (.badDiff 8 38), .inReach 33 0 false, .refute (.badDiff 6 20), .refute (.badDiff 0 28), .inReach 33 0 false, .refute (.badDiff 0 12), .refute (.badDiff 6 18), .refute (.badDiff 0 28), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 0 28), .refute (.badDiff 26 40), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .inReach 33 0 false, .refute (.badDiff 2 16), .refute (.badDiff 8 22), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 0 30), .refute (.badDiff 0 30), .inReach 33 0 false, .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 6 34), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .refute (.badDiff 6 34), .refute (.badDiff 26 40), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .inReach 33 0 false, .refute (.badDiff 0 28), .refute (.badDiff 8 22), .refute (.badDiff 6 34), .refute (.badDiff 26 40), .refute (.badDiff 26 40), .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 8 22), .refute (.badDiff 6 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 6 36), .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 8 22)],
    [.refute (.badDiff 4 18), .inReach 39 0 false, .inReach 31 2 true, .refute (.badDiff 10 24), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 39 0 false, .inReach 31 2 true, .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 39 0 false, .inReach 31 2 true, .refute (.badDiff 0 12), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .inReach 39 0 false, .inReach 31 2 true, .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 0 28), .inReach 39 0 false, .inReach 39 0 false, .refute (.badDiff 8 22), .inReach 31 2 true, .inReach 31 2 true, .refute (.badDiff 0 14), .refute (.badDiff 8 22), .refute (.badDiff 6 18), .refute (.badDiff 6 18), .refute (.badDiff 8 20), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.refute (.badDiff 4 18), .inReach 40 0 false, .refute (.badDiff 10 40), .inReach 40 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 8 38), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 40 0 false, .refute (.badDiff 10 40), .refute (.badDiff 0 12), .inReach 40 0 false, .refute (.badDiff 6 18), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 6 18), .refute (.badDiff 2 32), .refute (.badDiff 2 32), .refute (.badDiff 4 18), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 8 20), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .inReach 40 0 false, .inReach 40 0 false, .refute (.badDiff 8 36), .refute (.badDiff 6 18), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 2 16), .refute (.badDiff 0 28), .refute (.badDiff 8 36), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 14), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 8 36), .refute (.badDiff 2 32), .refute (.badDiff 10 24), .refute (.badDiff 2 32), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 0 30)],
    [.inReach 31 0 false, .refute (.badDiff 4 18), .inReach 31 0 false, .refute (.badDiff 10 40), .refute (.badDiff 4 16), .refute (.badDiff 4 16), .refute (.badDiff 4 16), .refute (.badDiff 4 16), .refute (.badDiff 10 24), .refute (.badDiff 10 24), .refute (.badDiff 10 38), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 10 22), .refute (.badDiff 0 30), .inReach 31 0 false, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 31 0 false, .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 8 20), .refute (.badDiff 4 34), .refute (.badDiff 4 34), .refute (.badDiff 6 20), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 10 38), .refute (.badDiff 4 18), .inReach 31 0 false, .refute (.badDiff 4 18), .refute (.badDiff 4 16), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 31 0 false, .refute (.badDiff 4 16), .refute (.badDiff 10 24), .refute (.badDiff 8 20), .refute (.badDiff 8 20), .refute (.badDiff 10 22), .refute (.badDiff 10 38), .refute (.badDiff 0 12), .refute (.badDiff 10 38), .refute (.badDiff 4 34), .refute (.badDiff 0 12), .refute (.badDiff 4 34), .refute (.badDiff 4 18), .refute (.badDiff 4 18), .refute (.badDiff 4 32)]
  ]
}
theorem cert_s3_6 : checkStage3Cert s3Cert_6 = true := by decide +kernel

def s3Cert_7 : Stage3Cert := {
  pid := ⟨6, by decide⟩, a := ⟨1, by decide⟩, b := ⟨2, by decide⟩, bound := 7,
  links := [(12, 27), (14, 28), (15, 27), (15, 30)],
  reach := [[0, 12, 27], [0, 14, 28], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 1, 13, 14, 28], [0, 3, 12, 15, 27, 30], [0, 3, 6, 15, 18, 30, 33]],
  baseWits := [.inReach 0 0 false, .inReach 1 0 false, .inReach 0 15 false, .inReach 0 0 true],
  extWits := [
    [.refute (.badDiff 12 14), .inReach 2 12 false, .inReach 3 12 false, .inReach 3 0 true, .refute (.badDiff 0 26), .inReach 2 0 true, .inReach 2 0 true, .inReach 4 13 true, .inReach 2 12 false],
    [.refute (.badDiff 12 14), .inReach 4 14 false, .refute (.badDiff 14 30), .refute (.badDiff 0 26), .inReach 4 0 true, .refute (.badDiff 0 2), .refute (.badDiff 0 40), .inReach 4 0 false, .refute (.badDiff 0 16)],
    [.inReach 5 0 false, .refute (.badDiff 14 30), .inReach 3 3 true, .refute (.badDiff 15 17), .inReach 3 0 false, .inReach 5 3 true, .inReach 3 3 true, .refute (.badDiff 1 3), .refute (.badDiff 0 2), .inReach 3 0 false],
    [.inReach 6 12 false, .refute (.badDiff 14 18), .inReach 5 15 false, .refute (.badDiff 15 17), .inReach 5 3 true, .inReach 5 15 false, .refute (.badDiff 1 3), .refute (.badDiff 0 4), .inReach 5 3 true, .inReach 6 0 false, .refute (.badDiff 0 2)],
    [.refute (.badDiff 1 27), .refute (.badDiff 1 27), .refute (.badDiff 13 15), .refute (.badDiff 13 15), .refute (.badDiff 0 16), .refute (.badDiff 0 16), .refute (.badDiff 0 40), .refute (.badDiff 1 27), .refute (.badDiff 0 40), .refute (.badDiff 0 26), .refute (.badDiff 1 41), .refute (.badDiff 0 2), .refute (.badDiff 0 40), .refute (.badDiff 0 16)],
    [.refute (.badDiff 12 14), .refute (.badDiff 15 17), .inReach 6 12 false, .refute (.prop 15 0 3 true (.prop 0 12 30 true (.prop 15 12 18 false (.prop 27 0 33 true (.prop 15 12 33 false (.badTri 12 18 33 true)))))), .refute (.prop 15 0 3 true (.prop 0 3 39 false (.prop 12 0 24 true (.prop 0 3 24 false (.badTri 3 24 30 true))))), .refute (.badDiff 0 26), .inReach 6 3 true, .refute (.badDiff 1 3), .inReach 6 3 true, .refute (.badDiff 3 13), .refute (.badDiff 0 2), .inReach 6 12 false],
    [.refute (.prop 15 0 3 true (.prop 3 0 6 false (.badTri 0 6 12 true))), .refute (.badDiff 14 18), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 0 6 27 true (.badTri 3 6 27 false)))))), .refute (.badDiff 15 17), .refute (.badDiff 18 20), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 3 0 21 false (.badTri 0 6 21 true)))))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.badTri 0 6 36 true))), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 0 6 27 true (.badTri 3 6 27 false)))))), .refute (.badDiff 1 3), .refute (.badDiff 0 4), .refute (.badDiff 0 2), .refute (.badDiff 3 5), .refute (.prop 15 0 3 true (.prop 3 0 6 false (.prop 0 6 15 true (.prop 6 0 18 true (.prop 3 0 21 false (.badTri 0 6 21 true))))))]
  ]
}
theorem cert_s3_7 : checkStage3Cert s3Cert_7 = true := by decide +kernel

def s3Cert_8 : Stage3Cert := {
  pid := ⟨7, by decide⟩, a := ⟨2, by decide⟩, b := ⟨3, by decide⟩, bound := 6,
  links := [(10, 26), (14, 28), (16, 26), (16, 32)],
  reach := [[0, 10, 26], [0, 14, 28], [0, 6, 16, 32], [0, 6, 16, 22, 32]],
  baseWits := [.inReach 0 0 false, .inReach 1 0 false, .inReach 0 16 false, .inReach 0 0 true],
  extWits := [
    [.refute (.badDiff 10 14), .inReach 2 10 false, .inReach 3 10 false, .inReach 3 0 true, .refute (.badDiff 0 38), .inReach 2 0 true, .inReach 2 0 true, .refute (.badDiff 0 12), .inReach 2 10 false],
    [.refute (.badDiff 10 14), .refute (.badDiff 14 16), .refute (.badDiff 14 16), .refute (.badDiff 0 40), .refute (.badDiff 0 30), .refute (.badDiff 0 4), .refute (.badDiff 0 12), .refute (.badDiff 0 2), .refute (.badDiff 0 2)],
    [.refute (.badDiff 6 10), .refute (.badDiff 14 16), .inReach 3 6 true, .refute (.badDiff 16 20), .inReach 3 0 false, .refute (.badDiff 0 38), .inReach 3 6 true, .refute (.badDiff 0 2), .refute (.badDiff 0 4), .inReach 3 0 false],
    [.refute (.badDiff 6 10), .refute (.badDiff 14 16), .refute (.badDiff 22 26), .refute (.badDiff 16 20), .refute (.badDiff 0 38), .refute (.badDiff 22 26), .refute (.badDiff 0 2), .refute (.badDiff 6 8), .refute (.badDiff 0 38), .refute (.badDiff 0 12), .refute (.badDiff 0 4)]
  ]
}
theorem cert_s3_8 : checkStage3Cert s3Cert_8 = true := by decide +kernel

def s3Cert_9 : Stage3Cert := {
  pid := ⟨7, by decide⟩, a := ⟨0, by decide⟩, b := ⟨2, by decide⟩, bound := 6,
  links := [(2, 4), (2, 40), (10, 26), (16, 26), (16, 32), (38, 40)],
  reach := [[0, 2, 4], [0, 10, 26], [0, 2, 4, 6], [0, 2, 4, 10, 26], [0, 2, 4, 6, 8], [0, 6, 16, 32], [0, 6, 16, 22, 32], [0, 2, 4, 6, 8, 10], [0, 4, 10, 20, 26, 36]],
  baseWits := [.inReach 0 0 false, .inReach 0 2 true, .inReach 1 0 false, .inReach 1 16 false, .inReach 1 0 true, .inReach 0 0 true],
  extWits := [
    [.inReach 2 4 true, .inReach 3 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 4 4 true, .inReach 2 0 false, .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .inReach 2 4 true, .inReach 4 0 false, .inReach 2 0 false, .refute (.badDiff 0 14), .refute (.badDiff 0 30), .inReach 3 4 true],
    [.inReach 3 0 false, .refute (.badDiff 10 40), .inReach 5 10 false, .inReach 6 10 false, .refute (.badDiff 10 38), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .inReach 6 0 true, .inReach 5 0 true, .inReach 3 10 true, .refute (.badDiff 0 28), .refute (.badDiff 0 28), .inReach 5 0 true, .inReach 5 10 false, .refute (.badDiff 10 22)],
    [.inReach 4 6 true, .refute (.prop 2 0 6 true (.prop 0 6 26 false (.badTri 4 6 26 true))), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 7 6 true, .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .inReach 4 6 true, .inReach 4 0 false, .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .inReach 7 0 false, .inReach 4 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 32), .refute (.prop 2 0 6 true (.prop 0 4 38 true (.prop 6 0 22 false (.badTri 0 2 22 true))))],
    [.refute (.badDiff 10 40), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 38), .refute (.prop 2 0 6 true (.prop 0 6 26 false (.badTri 4 6 26 true))), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 26 false (.badTri 4 6 26 true)))), .refute (.prop 2 0 6 true (.prop 0 6 26 false (.badTri 4 6 26 true))), .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.prop 10 0 20 false (.prop 0 2 20 true (.prop 10 0 36 false (.prop 0 2 36 true (.badTri 2 10 20 false))))), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.prop 10 0 20 false (.prop 0 2 20 true (.prop 10 0 36 false (.prop 0 2 36 true (.badTri 2 10 20 false))))), .refute (.prop 10 0 36 false (.prop 0 2 36 true (.badTri 2 10 36 false))), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 26 false (.badTri 4 6 26 true)))), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.prop 10 0 36 false (.prop 0 2 36 true (.badTri 2 10 36 false))), .refute (.badDiff 2 16), .refute (.badDiff 10 22)],
    [.inReach 7 8 true, .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 26 false (.badTri 4 6 26 true)))), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 8 38), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .inReach 7 8 true, .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .inReach 7 0 false, .refute (.badDiff 2 16), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 0 12), .inReach 7 0 false, .refute (.badDiff 4 18), .refute (.badDiff 4 34), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 8 0 24 false (.prop 0 2 24 true (.badTri 2 8 24 false)))))],
    [.refute (.badDiff 2 16), .refute (.badDiff 2 16), .inReach 8 6 false, .inReach 6 6 true, .refute (.prop 16 0 6 false (.prop 0 6 40 true (.badTri 6 32 40 false))), .refute (.prop 16 0 6 false (.prop 6 0 8 true (.badTri 0 8 16 false))), .refute (.badDiff 4 16), .inReach 6 0 false, .inReach 8 0 true, .refute (.badDiff 2 16), .refute (.badDiff 6 18), .refute (.badDiff 0 14), .inReach 6 6 true, .refute (.badDiff 0 12), .refute (.badDiff 6 34), .refute (.badDiff 0 30), .inReach 6 0 false, .refute (.badDiff 0 28)],
    [.refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 10 22), .inReach 8 22 false, .refute (.prop 16 0 6 false (.prop 0 6 40 true (.badTri 6 32 40 false))), .refute (.badDiff 8 22), .refute (.badDiff 4 16), .inReach 8 0 true, .refute (.badDiff 2 16), .refute (.badDiff 6 18), .refute (.badDiff 0 14), .inReach 8 22 false, .refute (.badDiff 0 12), .refute (.prop 16 0 6 false (.prop 32 0 22 false (.prop 22 0 24 true (.prop 0 16 24 false (.badTri 16 22 24 true))))), .refute (.badDiff 6 20), .inReach 8 0 true, .refute (.badDiff 0 12), .refute (.badDiff 6 18), .refute (.badDiff 6 34), .refute (.badDiff 0 30), .refute (.badDiff 0 28)],
    [.refute (.badDiff 10 40), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 26 false (.badTri 4 6 26 true)))), .refute (.badDiff 2 16), .refute (.badDiff 2 16), .refute (.badDiff 8 38), .refute (.badDiff 0 12), .refute (.badDiff 0 28), .refute (.badDiff 4 18), .refute (.badDiff 10 40), .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.badDiff 6 20), .refute (.badDiff 2 16), .refute (.badDiff 2 32), .refute (.badDiff 8 22), .refute (.badDiff 0 12), .refute (.badDiff 4 18), .refute (.badDiff 4 34), .refute (.badDiff 10 24), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 6 36), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 26 false (.badTri 4 6 26 true))))],
    [.refute (.prop 10 0 20 false (.prop 0 2 20 true (.prop 10 0 36 false (.prop 0 2 36 true (.badTri 2 10 20 false))))), .refute (.badDiff 10 40), .refute (.badDiff 4 16), .refute (.badDiff 4 16), .refute (.badDiff 10 38), .refute (.badDiff 6 20), .refute (.badDiff 6 20), .refute (.badDiff 0 14), .refute (.badDiff 0 30), .refute (.prop 10 0 20 false (.prop 0 2 20 true (.prop 10 0 36 false (.prop 0 2 36 true (.badTri 2 10 20 false))))), .refute (.badDiff 0 12), .refute (.badDiff 0 12), .refute (.badDiff 6 20), .refute (.badDiff 10 22), .refute (.badDiff 4 18), .refute (.badDiff 0 30), .refute (.badDiff 4 16), .refute (.badDiff 0 28), .refute (.badDiff 0 28), .refute (.badDiff 4 16), .refute (.badDiff 10 22), .refute (.badDiff 10 38), .refute (.badDiff 4 34), .refute (.badDiff 4 32)]
  ]
}
theorem cert_s3_9 : checkStage3Cert s3Cert_9 = true := by decide +kernel

def s3Cert_10 : Stage3Cert := {
  pid := ⟨7, by decide⟩, a := ⟨0, by decide⟩, b := ⟨1, by decide⟩, bound := 7,
  links := [(2, 4), (2, 40), (12, 27), (15, 27), (15, 30), (38, 40)],
  reach := [[0, 2, 4], [0, 12, 27], [0, 2, 4, 6], [0, 2, 4, 15, 27], [0, 2, 4, 6, 8], [0, 2, 4, 17, 29], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 3, 12, 15, 27, 30], [0, 3, 6, 15, 18, 30, 33]],
  baseWits := [.inReach 0 0 false, .inReach 0 2 true, .inReach 1 0 false, .inReach 1 15 false, .inReach 1 0 true, .inReach 0 0 true],
  extWits := [
    [.inReach 2 4 true, .refute (.badDiff 2 12), .inReach 3 0 false, .refute (.badDiff 2 30), .inReach 4 4 true, .inReach 2 0 false, .refute (.badDiff 0 14), .inReach 5 0 false, .refute (.badDiff 0 32), .inReach 2 4 true, .inReach 4 0 false, .inReach 2 0 false, .refute (.badDiff 0 16), .inReach 3 4 true, .refute (.badDiff 2 34)],
    [.refute (.badDiff 2 12), .refute (.badDiff 2 12), .inReach 6 12 false, .inReach 7 12 false, .refute (.badDiff 12 38), .refute (.badDiff 0 14), .refute (.badDiff 0 10), .inReach 7 0 true, .inReach 6 0 true, .refute (.badDiff 0 10), .inReach 3 27 false, .inReach 5 25 false, .inReach 6 0 true, .inReach 6 12 false, .inReach 3 27 true],
    [.inReach 4 6 true, .refute (.badDiff 2 12), .refute (.prop 2 0 6 true (.prop 0 6 15 false (.prop 0 6 27 false (.prop 6 2 15 true (.prop 6 2 27 true (.badTri 2 15 27 false)))))), .refute (.badDiff 2 30), .refute (.badDiff 6 38), .refute (.badDiff 0 14), .refute (.prop 2 0 6 true (.branch 17 (.prop 0 4 17 true (.prop 0 6 29 false (.badTri 4 6 29 true))) (.prop 0 6 17 false (.prop 17 0 29 false (.badTri 4 6 17 true))))), .refute (.badDiff 0 32), .inReach 4 6 true, .inReach 4 0 false, .refute (.badDiff 0 16), .refute (.prop 2 0 6 true (.branch 17 (.prop 2 0 19 true (.prop 0 6 19 false (.badTri 2 6 19 true))) (.prop 6 0 31 false (.prop 0 2 31 true (.badTri 2 19 31 false))))), .refute (.badDiff 2 34), .refute (.badDiff 0 10), .inReach 4 0 false, .refute (.badDiff 2 18), .refute (.prop 2 0 6 true (.prop 6 0 21 false (.prop 0 2 21 true (.prop 0 4 21 true (.prop 6 0 33 false (.prop 0 2 33 true (.badTri 2 21 33 false))))))), .refute (.badDiff 4 36)],
    [.refute (.prop 0 4 40 true (.branch 13 (.prop 2 4 15 true (.prop 2 15 40 true (.badTri 4 15 40 false))) (.prop 15 2 27 false (.prop 2 4 27 true (.badTri 4 27 40 false))))), .refute (.badDiff 2 12), .refute (.badDiff 2 30), .refute (.prop 0 2 38 true (.prop 0 4 38 true (.branch 13 (.prop 2 4 15 true (.prop 2 15 40 true (.badTri 2 27 38 false))) (.prop 15 2 27 false (.prop 2 4 27 true (.badTri 2 15 38 false)))))), .refute (.prop 2 0 6 true (.prop 0 6 15 false (.prop 0 6 27 false (.prop 6 2 15 true (.prop 6 2 27 true (.badTri 2 15 27 false)))))), .refute (.badDiff 0 14), .refute (.badDiff 15 29), .refute (.badDiff 0 32), .refute (.prop 0 4 40 true (.branch 13 (.prop 2 4 15 true (.prop 2 15 40 true (.badTri 4 15 40 false))) (.prop 15 2 27 false (.prop 2 4 27 true (.badTri 4 27 40 false))))), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 15 false (.prop 0 6 27 false (.prop 0 8 15 false (.badTri 6 8 15 true)))))), .refute (.prop 2 0 6 true (.prop 0 6 15 false (.prop 0 6 27 false (.prop 6 2 15 true (.prop 6 2 27 true (.badTri 2 15 27 false)))))), .refute (.badDiff 0 16), .refute (.badDiff 15 31), .refute (.badDiff 2 34), .refute (.badDiff 17 27), .refute (.badDiff 13 27), .refute (.badDiff 2 30), .refute (.badDiff 2 30), .refute (.badDiff 11 27), .refute (.badDiff 15 29), .refute (.badDiff 15 25), .refute (.badDiff 2 12), .refute (.badDiff 2 12), .refute (.badDiff 15 25)],
    [.refute (.badDiff 8 40), .refute (.badDiff 2 12), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 0 6 15 false (.prop 0 6 27 false (.prop 0 8 15 false (.badTri 6 8 15 true)))))), .refute (.badDiff 2 30), .refute (.badDiff 6 38), .refute (.badDiff 0 14), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 2 8 17 false (.prop 2 8 29 false (.prop 8 4 17 true (.prop 0 6 29 false (.badTri 6 8 29 true))))))), .refute (.badDiff 0 32), .refute (.badDiff 8 40), .refute (.badDiff 0 16), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.branch 19 (.prop 0 2 19 true (.prop 6 0 31 false (.prop 0 2 31 true (.badTri 2 19 31 false)))) (.prop 0 6 19 false (.prop 2 0 31 true (.badTri 0 8 19 false)))))), .refute (.badDiff 2 34), .refute (.badDiff 0 10), .refute (.badDiff 2 18), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 6 0 21 false (.prop 0 2 21 true (.prop 0 4 21 true (.prop 6 0 33 false (.prop 0 2 33 true (.badTri 2 8 33 false)))))))), .refute (.badDiff 4 36), .refute (.badDiff 0 10), .refute (.badDiff 0 10), .refute (.badDiff 4 20), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 8 0 23 false (.badTri 0 4 23 true)))), .refute (.badDiff 6 38)],
    [.refute (.prop 0 4 40 true (.branch 17 (.prop 0 4 17 true (.prop 0 17 40 true (.badTri 4 17 40 false))) (.prop 17 0 29 false (.prop 0 29 40 true (.badTri 4 29 40 false))))), .refute (.badDiff 2 12), .refute (.badDiff 15 29), .refute (.badDiff 2 30), .refute (.prop 0 2 38 true (.prop 0 4 38 true (.prop 2 17 38 false (.prop 38 0 17 true (.prop 17 0 29 false (.prop 0 29 38 true (.badTri 2 29 38 false))))))), .refute (.prop 2 0 6 true (.branch 17 (.prop 0 4 17 true (.prop 0 6 29 false (.badTri 4 6 29 true))) (.prop 0 6 17 false (.prop 17 0 29 false (.badTri 4 6 17 true))))), .refute (.badDiff 0 14), .refute (.badDiff 0 32), .refute (.prop 0 4 40 true (.branch 17 (.prop 0 4 17 true (.prop 0 17 40 true (.badTri 4 17 40 false))) (.prop 17 0 29 false (.prop 0 29 40 true (.badTri 4 29 40 false))))), .refute (.prop 2 0 6 true (.prop 4 0 8 true (.prop 2 8 17 false (.prop 2 8 29 false (.prop 8 4 17 true (.prop 0 6 29 false (.badTri 6 8 29 true))))))), .refute (.prop 2 0 6 true (.branch 17 (.prop 0 4 17 true (.prop 0 6 29 false (.badTri 4 6 29 true))) (.prop 0 6 17 false (.prop 17 0 29 false (.badTri 4 6 17 true))))), .refute (.badDiff 0 16), .refute (.badDiff 17 31), .refute (.badDiff 2 34), .refute (.badDiff 19 29), .refute (.badDiff 15 29), .refute (.badDiff 0 32), .refute (.badDiff 0 32), .refute (.badDiff 13 29), .refute (.badDiff 17 31), .refute (.badDiff 17 27), .refute (.badDiff 0 14), .refute (.badDiff 0 14), .refute (.badDiff 17 27)],
    [.refute (.badDiff 2 30), .refute (.badDiff 2 30), .inReach 8 0 false, .inReach 7 3 true, .refute (.badDiff 30 40), .refute (.badDiff 5 15), .refute (.badDiff 1 15), .inReach 7 0 false, .inReach 8 3 true, .refute (.badDiff 1 15), .refute (.badDiff 3 17), .refute (.badDiff 3 13), .inReach 7 3 true, .refute (.badDiff 3 13), .refute (.badDiff 0 32), .refute (.badDiff 0 28), .inReach 7 0 false, .refute (.badDiff 0 26)],
    [.refute (.badDiff 2 18), .refute (.badDiff 2 18), .inReach 9 12 false, .inReach 8 15 false, .refute (.badDiff 30 40), .refute (.badDiff 5 15), .refute (.badDiff 1 15), .inReach 8 3 true, .refute (.badDiff 1 15), .refute (.badDiff 3 17), .refute (.badDiff 3 13), .inReach 8 15 false, .refute (.badDiff 3 13), .refute (.badDiff 20 30), .refute (.badDiff 0 16), .inReach 8 3 true, .inReach 9 0 false, .refute (.badDiff 0 14), .refute (.badDiff 0 32), .refute (.badDiff 0 28), .refute (.badDiff 0 26)],
    [.refute (.badDiff 2 12), .refute (.badDiff 2 12), .refute (.badDiff 12 38), .refute (.badDiff 5 15), .refute (.badDiff 1 15), .inReach 9 12 false, .refute (.prop 15 0 3 false (.prop 0 12 30 false (.prop 15 12 18 true (.prop 27 0 33 false (.prop 15 12 33 true (.badTri 12 18 33 false)))))), .refute (.badDiff 1 15), .refute (.badDiff 0 14), .refute (.badDiff 0 10), .refute (.prop 15 0 3 false (.prop 0 3 39 true (.prop 12 0 24 false (.prop 0 3 24 true (.badTri 3 24 30 false))))), .inReach 9 3 true, .refute (.badDiff 0 10), .refute (.badDiff 3 17), .refute (.badDiff 3 13), .refute (.badDiff 3 13), .refute (.badDiff 3 29), .refute (.badDiff 3 29), .inReach 9 3 true, .refute (.badDiff 15 25), .refute (.badDiff 0 32), .refute (.badDiff 0 28), .inReach 9 12 false, .refute (.badDiff 0 26)],
    [.refute (.badDiff 2 18), .refute (.badDiff 2 18), .refute (.prop 15 0 3 false (.prop 3 0 6 true (.badTri 0 6 12 false))), .refute (.prop 15 0 3 false (.prop 3 0 6 true (.prop 0 6 15 false (.prop 6 0 18 false (.prop 0 6 27 false (.badTri 3 6 27 true)))))), .refute (.badDiff 6 38), .refute (.badDiff 5 15), .refute (.badDiff 1 15), .refute (.badDiff 1 15), .refute (.badDiff 0 10), .refute (.badDiff 4 18), .refute (.prop 15 0 3 false (.prop 3 0 6 true (.prop 0 6 15 false (.prop 6 0 18 false (.prop 3 0 21 true (.badTri 0 6 21 false)))))), .refute (.prop 15 0 3 false (.prop 3 0 6 true (.badTri 0 6 36 false))), .refute (.badDiff 2 18), .refute (.badDiff 3 17), .refute (.badDiff 3 13), .refute (.prop 15 0 3 false (.prop 3 0 6 true (.prop 0 6 15 false (.prop 6 0 18 false (.prop 0 6 27 false (.badTri 3 6 27 true)))))), .refute (.badDiff 3 13), .refute (.badDiff 6 20), .refute (.badDiff 0 16), .refute (.badDiff 0 14), .refute (.badDiff 0 32), .refute (.badDiff 0 28), .refute (.badDiff 0 26), .refute (.badDiff 3 35), .refute (.badDiff 3 31), .refute (.prop 15 0 3 false (.prop 3 0 6 true (.prop 0 6 15 false (.prop 6 0 18 false (.prop 3 0 21 true (.badTri 0 6 21 false)))))), .refute (.badDiff 3 29)]
  ]
}
theorem cert_s3_10 : checkStage3Cert s3Cert_10 = true := by decide +kernel

def samePairProblem (p1 : Fin 8) (a1 b1 : Fin 5) (p2 : Fin 8) (a2 b2 : Fin 5) : Bool :=
  all42.all (fun u => all42.all (fun v =>
    specTri42 p1 a1 u v == specTri42 p2 a2 u v &&
    specTri42 p1 b1 u v == specTri42 p2 b2 u v)) &&
  all42.all (fun d =>
    let f1 := match specForced p1 d with | none => 0 | some c => if c == a1 then 1 else if c == b1 then 2 else 3
    let f2 := match specForced p2 d with | none => 0 | some c => if c == a2 then 1 else if c == b2 then 2 else 3
    f1 == f2)

def sameTripleProblem (p : Fin 8) (i a1 b1 a2 b2 : Fin 5) : Bool :=
  all42.all (fun u => all42.all (fun v =>
    specTri42 p a1 u v == specTri42 p a2 u v &&
    specTri42 p b1 u v == specTri42 p b2 u v)) &&
  all42.all (fun d =>
    let f1 := match specForced p d with | none => 0 | some c => if c == i then 1 else if c == a1 then 2 else if c == b1 then 3 else 4
    let f2 := match specForced p d with | none => 0 | some c => if c == i then 1 else if c == a2 then 2 else if c == b2 then 3 else 4
    f1 == f2)

def s3UidOf (pid : Fin 8) (a b : Fin 5) : Option Nat :=
  match pid.val with
  | 0 => match a.val, b.val with
    | 1, 2 => some 0
    | 1, 3 => some 0
    | 1, 4 => some 0
    | _, _ => none
  | 1 => match a.val, b.val with
    | 0, 3 => some 1
    | 0, 4 => some 1
    | 1, 3 => some 2
    | 1, 4 => some 2
    | 2, 3 => some 0
    | 2, 4 => some 0
    | _, _ => none
  | 2 => match a.val, b.val with
    | 0, 2 => some 3
    | 0, 3 => some 1
    | 0, 4 => some 1
    | _, _ => none
  | 3 => match a.val, b.val with
    | 1, 2 => some 4
    | 1, 3 => some 4
    | 1, 4 => some 4
    | _, _ => none
  | 4 => match a.val, b.val with
    | 1, 2 => some 5
    | 1, 3 => some 5
    | 1, 4 => some 5
    | _, _ => none
  | 5 => match a.val, b.val with
    | 0, 3 => some 1
    | 0, 4 => some 1
    | 1, 3 => some 4
    | 1, 4 => some 4
    | 2, 3 => some 5
    | 2, 4 => some 5
    | _, _ => none
  | 6 => match a.val, b.val with
    | 0, 3 => some 6
    | 0, 4 => some 6
    | 1, 2 => some 7
    | 1, 3 => some 2
    | 1, 4 => some 2
    | _, _ => none
  | 7 => match a.val, b.val with
    | 0, 1 => some 10
    | 0, 2 => some 9
    | 0, 3 => some 3
    | 0, 4 => some 1
    | 1, 3 => some 7
    | 1, 4 => some 2
    | 2, 3 => some 8
    | 2, 4 => some 5
    | _, _ => none
  | _ => none

def getS3Cert (uid : Nat) : Stage3Cert :=
  match uid with
  | 0 => s3Cert_0
  | 1 => s3Cert_1
  | 2 => s3Cert_2
  | 3 => s3Cert_3
  | 4 => s3Cert_4
  | 5 => s3Cert_5
  | 6 => s3Cert_6
  | 7 => s3Cert_7
  | 8 => s3Cert_8
  | 9 => s3Cert_9
  | 10 => s3Cert_10
  | _ + 11 => s3Cert_0

def degBTarget (pid : Fin 8) (a b : Fin 5) : Option (Fin 5 × Nat) :=
  match pid.val with
  | 0 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 0)
    | 0, 2 => some (⟨2, by decide⟩, 1)
    | 0, 3 => some (⟨2, by decide⟩, 1)
    | 0, 4 => some (⟨2, by decide⟩, 1)
    | 1, 0 => some (⟨0, by decide⟩, 2)
    | _, _ => none
  | 1 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 3)
    | 0, 2 => some (⟨2, by decide⟩, 4)
    | 1, 0 => some (⟨0, by decide⟩, 5)
    | 1, 2 => some (⟨2, by decide⟩, 6)
    | 2, 0 => some (⟨0, by decide⟩, 7)
    | 2, 1 => some (⟨1, by decide⟩, 8)
    | _, _ => none
  | 2 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 9)
    | 1, 0 => some (⟨0, by decide⟩, 10)
    | 1, 2 => some (⟨2, by decide⟩, 11)
    | 1, 3 => some (⟨3, by decide⟩, 12)
    | 1, 4 => some (⟨3, by decide⟩, 12)
    | 2, 1 => some (⟨1, by decide⟩, 13)
    | 2, 3 => some (⟨3, by decide⟩, 14)
    | 2, 4 => some (⟨3, by decide⟩, 14)
    | _, _ => none
  | 3 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 15)
    | 0, 2 => some (⟨2, by decide⟩, 16)
    | 0, 3 => some (⟨2, by decide⟩, 16)
    | 0, 4 => some (⟨2, by decide⟩, 16)
    | 1, 0 => some (⟨0, by decide⟩, 17)
    | _, _ => none
  | 4 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 18)
    | 0, 2 => some (⟨2, by decide⟩, 19)
    | 0, 3 => some (⟨2, by decide⟩, 19)
    | 0, 4 => some (⟨2, by decide⟩, 19)
    | 1, 0 => some (⟨0, by decide⟩, 20)
    | _, _ => none
  | 5 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 21)
    | 0, 2 => some (⟨2, by decide⟩, 22)
    | 1, 0 => some (⟨0, by decide⟩, 23)
    | 1, 2 => some (⟨2, by decide⟩, 24)
    | 2, 0 => some (⟨0, by decide⟩, 25)
    | 2, 1 => some (⟨1, by decide⟩, 26)
    | _, _ => none
  | 6 => match a.val, b.val with
    | 0, 1 => some (⟨1, by decide⟩, 27)
    | 0, 2 => some (⟨2, by decide⟩, 28)
    | 1, 0 => some (⟨0, by decide⟩, 29)
    | 2, 0 => some (⟨0, by decide⟩, 30)
    | 2, 3 => some (⟨3, by decide⟩, 31)
    | 2, 4 => some (⟨3, by decide⟩, 31)
    | _, _ => none
  | 7 => match a.val, b.val with
    | 1, 2 => some (⟨2, by decide⟩, 32)
    | 2, 1 => some (⟨1, by decide⟩, 33)
    | 3, 4 => some (⟨4, by decide⟩, 34)
    | _, _ => none
  | _ => none

def lt3Target (pid : Fin 8) (i a b : Fin 5) : Option (Fin 5 × Fin 5 × Nat) :=
  match pid.val with
  | 0 => match i.val, a.val, b.val with
    | 0, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 0)
    | 0, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 0)
    | 0, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 0)
    | 0, 3, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 0)
    | 0, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 0)
    | 0, 4, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 0)
    | 1, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 1)
    | 1, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 1)
    | 1, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 1)
    | 1, 3, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 1)
    | 1, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 1)
    | 1, 4, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 1)
    | _, _, _ => none
  | 1 => match i.val, a.val, b.val with
    | 2, 0, 3 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 2)
    | 2, 0, 4 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 2)
    | 2, 1, 3 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 3)
    | 2, 1, 4 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 3)
    | 2, 3, 0 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 2)
    | 2, 3, 1 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 3)
    | 2, 3, 4 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 4)
    | 2, 4, 0 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 2)
    | 2, 4, 1 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 3)
    | 2, 4, 3 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 4)
    | _, _, _ => none
  | 2 => match i.val, a.val, b.val with
    | 1, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 5)
    | 1, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 5)
    | 1, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 5)
    | 1, 3, 4 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 6)
    | 1, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 5)
    | 1, 4, 3 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 6)
    | _, _, _ => none
  | 3 => match i.val, a.val, b.val with
    | 0, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 7)
    | 0, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 7)
    | 0, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 7)
    | 0, 3, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 7)
    | 0, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 7)
    | 0, 4, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 7)
    | 1, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 8)
    | 1, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 8)
    | 1, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 8)
    | 1, 3, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 8)
    | 1, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 8)
    | 1, 4, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 8)
    | _, _, _ => none
  | 4 => match i.val, a.val, b.val with
    | 0, 1, 2 => some (⟨1, by decide⟩, ⟨2, by decide⟩, 9)
    | 0, 1, 3 => some (⟨1, by decide⟩, ⟨2, by decide⟩, 9)
    | 0, 1, 4 => some (⟨1, by decide⟩, ⟨2, by decide⟩, 9)
    | 0, 2, 1 => some (⟨1, by decide⟩, ⟨2, by decide⟩, 9)
    | 0, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 10)
    | 0, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 10)
    | 0, 3, 1 => some (⟨1, by decide⟩, ⟨2, by decide⟩, 9)
    | 0, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 10)
    | 0, 3, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 10)
    | 0, 4, 1 => some (⟨1, by decide⟩, ⟨2, by decide⟩, 9)
    | 0, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 10)
    | 0, 4, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 10)
    | _, _, _ => none
  | 5 => match i.val, a.val, b.val with
    | 1, 0, 3 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 11)
    | 1, 0, 4 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 11)
    | 1, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 12)
    | 1, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 12)
    | 1, 3, 0 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 11)
    | 1, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 12)
    | 1, 3, 4 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 13)
    | 1, 4, 0 => some (⟨0, by decide⟩, ⟨3, by decide⟩, 11)
    | 1, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 12)
    | 1, 4, 3 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 13)
    | _, _, _ => none
  | 6 => match i.val, a.val, b.val with
    | 0, 1, 3 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 14)
    | 0, 1, 4 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 14)
    | 0, 2, 3 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 15)
    | 0, 2, 4 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 15)
    | 0, 3, 1 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 14)
    | 0, 3, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 15)
    | 0, 3, 4 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 16)
    | 0, 4, 1 => some (⟨1, by decide⟩, ⟨3, by decide⟩, 14)
    | 0, 4, 2 => some (⟨2, by decide⟩, ⟨3, by decide⟩, 15)
    | 0, 4, 3 => some (⟨3, by decide⟩, ⟨4, by decide⟩, 16)
    | _, _, _ => none
  | 7 => none
  | _ => none

theorem cert_s3_transfer :
    all8.all (fun pid => all5.all (fun a => all5.all (fun b =>
      !(a.val < b.val) ||
      match s3UidOf pid a b with
      | none => true
      | some uid =>
          let c := getS3Cert uid
          samePairProblem pid a b c.pid c.a c.b && decide (c.bound ≤ specB2 pid a b)))) = true := by
  decide +kernel

theorem cert_degB_transfer :
    all8.all (fun pid => all5.all (fun a => all5.all (fun b =>
      let d := specDegBasic pid a b
      d == 0 ||
      ((specVerts42 pid a).isEmpty && decide (specMono pid b ≤ d)) ||
      match degBTarget pid a b with
      | none => false
      | some (b', _) => samePairProblem pid a b pid a b' && decide (specDegBasic pid a b' == d)))) = true := by
  decide +kernel

theorem cert_lt3_transfer :
    all8.all (fun pid => all5.all (fun i => all5.all (fun a => all5.all (fun b =>
      i == a || i == b || a == b ||
      decide ((specVC42 pid i).length ≤ specLT3 pid i a b) ||
      match lt3Target pid i a b with
      | none => false
      | some (a', b', _) =>
          (sameTripleProblem pid i a b a' b' || sameTripleProblem pid i a b b' a') &&
          decide (specLT3 pid i a' b' == specLT3 pid i a b))))) = true := by
  decide +kernel

theorem cert_b2_sound :
    ∀ pid : Fin 8, ∀ a b : Fin 5, a.val < b.val →
      specB2 pid a b = specB2 pid b a ∧
      ((s3UidOf pid a b).isSome ∨
       ((specVerts42 pid a).isEmpty ∧ (specVerts42 pid b).isEmpty ∧ 5 ≤ specB2 pid a b) ∨
       (let da := specDegBasic pid a b
        let db := specDegBasic pid b a
        let raw := 1 + da + db
        let adj := if raw % 2 == 1 && (da % 2 == 1 || db % 2 == 1) then raw - 1 else raw
        0 < da ∧ 0 < db ∧ adj ≤ specB2 pid a b)) := by
  decide +kernel

-- 5) Complete 5-colour degree recursion & negation-parity cap < 546 for ALL 8 partitions
def handAdj (s : Nat) (degs : List Nat) : Nat :=
  if s % 2 == 1 && degs.any (fun d => d % 2 == 1) then s - 1 else s

def specB3 (pid : Fin 8) (i j k : Fin 5) : Nat :=
  let di := specB2 pid j k + specLT3 pid i j k
  let dj := specB2 pid i k + specLT3 pid j i k
  let dk := specB2 pid i j + specLT3 pid k i j
  handAdj (1 + di + dj + dk) [di, dj, dk]

def specB4 (pid : Fin 8) (skip : Fin 5) : Nat :=
  let rest := all5.filter (fun x => x != skip)
  match rest with
  | [c0, c1, c2, c3] =>
      let d0 := specB3 pid c1 c2 c3 + (specVC42 pid c0).length
      let d1 := specB3 pid c0 c2 c3 + (specVC42 pid c1).length
      let d2 := specB3 pid c0 c1 c3 + (specVC42 pid c2).length
      let d3 := specB3 pid c0 c1 c2 + (specVC42 pid c3).length
      handAdj (1 + d0 + d1 + d2 + d3) [d0, d1, d2, d3]
  | _ => 999

def specDeg5 (pid : Fin 8) (i : Fin 5) : Nat :=
  specB4 pid i + (specVC42 pid i).length

def specCap546 (pid : Fin 8) : Nat :=
  let degs := all5.map (specDeg5 pid)
  let evens := degs.foldl (fun acc d => acc + (d - d % 2)) 0
  1 + evens + (if degs.any (fun d => d % 2 == 1) then 1 else 0)

theorem cert_all_caps_lt_546 : ∀ pid : Fin 8, specCap546 pid < 546 := by
  decide +kernel

theorem cert_tri_props_all (pid : Fin 8) : checkTriProps pid = true := by
  rcases pid with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact cert_tri_props_P0
  | 1, _ => exact cert_tri_props_P1
  | 2, _ => exact cert_tri_props_P2
  | 3, _ => exact cert_tri_props_P3
  | 4, _ => exact cert_tri_props_P4
  | 5, _ => exact cert_tri_props_P5
  | 6, _ => exact cert_tri_props_P6
  | 7, _ => exact cert_tri_props_P7

theorem cert_s3_all (uid : Nat) : checkStage3Cert (getS3Cert uid) = true := by
  match uid with
  | 0 => exact cert_s3_0
  | 1 => exact cert_s3_1
  | 2 => exact cert_s3_2
  | 3 => exact cert_s3_3
  | 4 => exact cert_s3_4
  | 5 => exact cert_s3_5
  | 6 => exact cert_s3_6
  | 7 => exact cert_s3_7
  | 8 => exact cert_s3_8
  | 9 => exact cert_s3_9
  | 10 => exact cert_s3_10
  | _ + 11 => exact cert_s3_0

def degBSpec (idx : Nat) : Fin 8 × Fin 5 × Fin 5 × Nat :=
  match idx with
  | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 4)
  | 1 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 4)
  | 2 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 3 => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 4)
  | 4 => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 4)
  | 5 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 6 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 4)
  | 7 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, 4)
  | 8 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, 4)
  | 9 => (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 4)
  | 10 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 11 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 4)
  | 12 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, 4)
  | 13 => (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, 3)
  | 14 => (⟨2, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)
  | 15 => (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 5)
  | 16 => (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 4)
  | 17 => (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 18 => (⟨4, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 6)
  | 19 => (⟨4, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 4)
  | 20 => (⟨4, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 21 => (⟨5, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 4)
  | 22 => (⟨5, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 4)
  | 23 => (⟨5, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 24 => (⟨5, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 4)
  | 25 => (⟨5, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, 4)
  | 26 => (⟨5, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, 4)
  | 27 => (⟨6, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 4)
  | 28 => (⟨6, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, 4)
  | 29 => (⟨6, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, 4)
  | 30 => (⟨6, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, 3)
  | 31 => (⟨6, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)
  | 32 => (⟨7, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 4)
  | 33 => (⟨7, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, 4)
  | 34 => (⟨7, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 3)
  | _ + 35 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, 4)

theorem cert_degB_by_idx (idx : Nat) : let t := degBSpec idx; checkDegBasic t.1 t.2.1 t.2.2.1 t.2.2.2 = true := by
  match idx with
  | 0 => exact cert_degB_0
  | 1 => exact cert_degB_1
  | 2 => exact cert_degB_2
  | 3 => exact cert_degB_3
  | 4 => exact cert_degB_4
  | 5 => exact cert_degB_5
  | 6 => exact cert_degB_6
  | 7 => exact cert_degB_7
  | 8 => exact cert_degB_8
  | 9 => exact cert_degB_9
  | 10 => exact cert_degB_10
  | 11 => exact cert_degB_11
  | 12 => exact cert_degB_12
  | 13 => exact cert_degB_13
  | 14 => exact cert_degB_14
  | 15 => exact cert_degB_15
  | 16 => exact cert_degB_16
  | 17 => exact cert_degB_17
  | 18 => exact cert_degB_18
  | 19 => exact cert_degB_19
  | 20 => exact cert_degB_20
  | 21 => exact cert_degB_21
  | 22 => exact cert_degB_22
  | 23 => exact cert_degB_23
  | 24 => exact cert_degB_24
  | 25 => exact cert_degB_25
  | 26 => exact cert_degB_26
  | 27 => exact cert_degB_27
  | 28 => exact cert_degB_28
  | 29 => exact cert_degB_29
  | 30 => exact cert_degB_30
  | 31 => exact cert_degB_31
  | 32 => exact cert_degB_32
  | 33 => exact cert_degB_33
  | 34 => exact cert_degB_34
  | _ + 35 => exact cert_degB_0

theorem cert_degB_target_match :
    all8.all (fun pid => all5.all (fun a => all5.all (fun b =>
      match degBTarget pid a b with
      | none => true
      | some (b', idx) =>
          let t := degBSpec idx
          t.1 == pid && t.2.1 == a && t.2.2.1 == b' && t.2.2.2 == specDegBasic pid a b'))) = true := by
  decide +kernel

def lt3Spec (idx : Nat) : Fin 8 × Fin 5 × Fin 5 × Fin 5 × Nat :=
  match idx with
  | 0 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)
  | 1 => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 2)
  | 2 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, 2)
  | 3 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, 2)
  | 4 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 2)
  | 5 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)
  | 6 => (⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 3)
  | 7 => (⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 2)
  | 8 => (⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 2)
  | 9 => (⟨4, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, 5)
  | 10 => (⟨4, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)
  | 11 => (⟨5, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, 2)
  | 12 => (⟨5, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 2)
  | 13 => (⟨5, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 2)
  | 14 => (⟨6, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, 2)
  | 15 => (⟨6, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)
  | 16 => (⟨6, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, 2)
  | _ + 17 => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, 3)

theorem cert_lt3_by_idx (idx : Nat) : let t := lt3Spec idx; checkLocalTau t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true := by
  match idx with
  | 0 => exact cert_lt3_0
  | 1 => exact cert_lt3_1
  | 2 => exact cert_lt3_2
  | 3 => exact cert_lt3_3
  | 4 => exact cert_lt3_4
  | 5 => exact cert_lt3_5
  | 6 => exact cert_lt3_6
  | 7 => exact cert_lt3_7
  | 8 => exact cert_lt3_8
  | 9 => exact cert_lt3_9
  | 10 => exact cert_lt3_10
  | 11 => exact cert_lt3_11
  | 12 => exact cert_lt3_12
  | 13 => exact cert_lt3_13
  | 14 => exact cert_lt3_14
  | 15 => exact cert_lt3_15
  | 16 => exact cert_lt3_16
  | _ + 17 => exact cert_lt3_0

theorem cert_lt3_target_match :
    all8.all (fun pid => all5.all (fun i => all5.all (fun a => all5.all (fun b =>
      match lt3Target pid i a b with
      | none => true
      | some (a', b', idx) =>
          let t := lt3Spec idx
          t.1 == pid && t.2.1 == i && t.2.2.1 == a' && t.2.2.2.1 == b' && t.2.2.2.2 == specLT3 pid i a' b')))) = true := by
  decide +kernel

end ClassicalSchur.OtherSignaturesExclusionCert
