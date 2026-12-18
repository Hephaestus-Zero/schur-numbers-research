/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Ramsey
import ClassicalSchur.Reflection546Endpoint

namespace ClassicalSchur.Reflection546

def possible18 : List (Nat × Nat × Nat) := [
  (13,130,234),
  (14,196,231),
  (26,130,195),
  (26,156,208),
  (26,156,221),
  (26,195,208),
  (39,104,260),
  (39,208,260),
  (52,117,130),
  (52,117,260),
  (52,130,234),
  (52,195,208),
  (56,105,238),
  (56,231,238),
  (65,78,104),
  (65,234,247),
  (78,104,260),
  (78,247,260)]

structure RamseyCase where
  a : Nat
  b : Nat
  d : Nat
  good : List (List Nat)
  witnesses : List (List Nat × JointWitness)
  marks : List (List Nat × List Nat)

def ramseyCases : List RamseyCase := [
  ⟨39,78,234,[[182,507,78,234], [364,507,78,234]],[([182,39,78,234],.direct 1), ([182,39,78,312],.direct 1), ([182,39,468,234],.direct 5), ([182,39,468,312],.direct 5), ([182,507,78,312],.direct 5), ([182,507,468,234],.direct 11), ([182,507,468,312],.direct 5), ([364,39,78,234],.direct 1), ([364,39,78,312],.direct 1), ([364,39,468,234],.direct 5), ([364,39,468,312],.direct 5), ([364,507,78,312],.direct 5), ([364,507,468,234],.direct 11), ([364,507,468,312],.direct 5)],[([182,507,78,234],[0,2,4,6,7,8,9,11,13,15,17,19,21,23,25,27,28,29,30,32,34,36,38,40]), ([364,507,78,234],[0,1,2,7,8,9,10,11,12,18,19,20,21,22,23,28,29,30,31,32,33,39,40,41])]⟩,
  ⟨78,156,195,[[182,468,156,195], [364,468,156,195]],[([182,78,156,195],.direct 1), ([182,78,156,351],.direct 1), ([182,78,390,195],.direct 11), ([182,78,390,351],.direct 11), ([182,468,156,351],.direct 11), ([182,468,390,195],.combined (.multiplier 1 [[390,468]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused)), ([182,468,390,351],.direct 11), ([364,78,156,195],.direct 1), ([364,78,156,351],.direct 1), ([364,78,390,195],.direct 11), ([364,78,390,351],.direct 11), ([364,468,156,351],.direct 11), ([364,468,390,195],.combined (.multiplier 1 [[390,468]]) (.multiplier 5 [[234,312,390]]) (.unused) (.unused)), ([364,468,390,351],.direct 11)],[([182,468,156,195],[0,1,2,3,4,5,6,16,17,18,19,20,21,22,23,24,25,26,27,37,38,39,40,41]), ([364,468,156,195],[0,1,4,5,8,9,10,12,13,17,18,20,21,22,25,26,29,30,31,33,34,38,39,41])]⟩,
  ⟨117,156,234,[[182,429,156,234], [364,429,156,234]],[([182,117,156,234],.direct 1), ([182,117,156,312],.direct 1), ([182,117,390,234],.direct 1), ([182,117,390,312],.direct 1), ([182,429,156,312],.direct 5), ([182,429,390,234],.direct 1), ([182,429,390,312],.direct 1), ([364,117,156,234],.direct 1), ([364,117,156,312],.direct 1), ([364,117,390,234],.direct 1), ([364,117,390,312],.direct 1), ([364,429,156,312],.direct 5), ([364,429,390,234],.direct 1), ([364,429,390,312],.direct 1)],[([182,429,156,234],[0,8,10,11,12,13,14,15,16,17,18,19,21,29,31,32,33,34,35,36,37,38,39,40]), ([364,429,156,234],[0,1,2,5,6,7,10,11,12,16,17,18,21,22,23,26,27,28,31,32,33,37,38,39])]⟩]

def lookupRamsey (a b d : Nat) : Option RamseyCase :=
  ramseyCases.find? fun e => e.a==a && e.b==b && e.d==d

def lookupMarks (entries : List (List Nat × List Nat)) (S : List Nat) : Option (List Nat) :=
  (entries.find? fun e => e.1 == S).map Prod.snd

def checkedMarks (good : List (List Nat)) (entries : List (List Nat × List Nat)) : Bool :=
  good.all fun S =>
    match lookupMarks entries S with
    | none => false
    | some marks => decide (marks.length=24) && vertexCheck marks && marksCheck marks S

def ramseyCaseValid (a b d : Nat) : Bool :=
  match lookupRamsey a b d with
  | none => false
  | some e =>
    decide (a%13=0 ∧ b%13=0 ∧ d%13=0) &&
      checkedOrientations [182,a,b,d] e.good e.witnesses &&
      checkedMarks e.good e.marks

def fifthCertified (a b d : Nat) : Bool :=
  possible18.contains (a,b,d) || ramseyCaseValid a b d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem verified_fifth :
    possible21.all (fun (a,b,d) => fifthCertified a b d) = true := by decide +kernel

end ClassicalSchur.Reflection546
