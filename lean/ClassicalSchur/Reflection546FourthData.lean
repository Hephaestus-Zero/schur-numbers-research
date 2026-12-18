/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Third
import ClassicalSchur.Reflection546Endpoint

namespace ClassicalSchur.Reflection546

def possible21 : List (Nat × Nat × Nat) := [
  (13,130,234),
  (14,196,231),
  (26,130,195),
  (26,156,208),
  (26,156,221),
  (26,195,208),
  (39,78,234),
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
  (78,156,195),
  (78,247,260),
  (117,156,234)]

structure EndpointCase where
  a : Nat
  b : Nat
  d : Nat
  good : List (List Nat)
  witnesses : List (List Nat × JointWitness)

def endpointCases : List EndpointCase := [
  ⟨13,156,169,[[182,533,390,377], [364,533,390,377]],[([182,13,156,169],.direct 1), ([182,13,156,377],.direct 1), ([182,13,390,169],.direct 1), ([182,13,390,377],.direct 1), ([182,533,156,169],.direct 2), ([182,533,156,377],.direct 2), ([182,533,390,169],.direct 11), ([364,13,156,169],.direct 1), ([364,13,156,377],.direct 1), ([364,13,390,169],.direct 1), ([364,13,390,377],.direct 1), ([364,533,156,169],.direct 2), ([364,533,156,377],.direct 2), ([364,533,390,169],.direct 11)]⟩,
  ⟨39,117,156,[[182,507,429,390], [364,507,429,390]],[([182,39,117,156],.direct 1), ([182,39,117,390],.direct 11), ([182,39,429,156],.direct 2), ([182,39,429,390],.direct 1), ([182,507,117,156],.direct 2), ([182,507,117,390],.direct 11), ([182,507,429,156],.direct 2), ([364,39,117,156],.direct 1), ([364,39,117,390],.direct 11), ([364,39,429,156],.direct 2), ([364,39,429,390],.direct 1), ([364,507,117,156],.direct 2), ([364,507,117,390],.direct 11), ([364,507,429,156],.direct 2)]⟩,
  ⟨39,195,234,[[182,507,351,312], [364,507,351,312]],[([182,39,195,234],.direct 1), ([182,39,195,312],.direct 1), ([182,39,351,234],.direct 1), ([182,39,351,312],.direct 1), ([182,507,195,234],.direct 2), ([182,507,195,312],.direct 5), ([182,507,351,234],.direct 2), ([364,39,195,234],.direct 1), ([364,39,195,312],.direct 1), ([364,39,351,234],.direct 1), ([364,39,351,312],.direct 1), ([364,507,195,234],.direct 10), ([364,507,195,312],.direct 5), ([364,507,351,234],.direct 10)]⟩,
  ⟨78,117,195,[[182,468,429,351], [364,468,429,351]],[([182,78,117,195],.direct 1), ([182,78,117,351],.direct 1), ([182,78,429,195],.direct 1), ([182,78,429,351],.direct 1), ([182,468,117,195],.direct 5), ([182,468,117,351],.direct 11), ([182,468,429,195],.direct 5), ([364,78,117,195],.direct 1), ([364,78,117,351],.direct 1), ([364,78,429,195],.direct 1), ([364,78,429,351],.direct 1), ([364,468,117,195],.direct 5), ([364,468,117,351],.direct 11), ([364,468,429,195],.direct 5)]⟩,
  ⟨78,143,221,[[182,468,403,325], [364,468,403,325]],[([182,78,143,221],.direct 1), ([182,78,143,325],.direct 1), ([182,78,403,221],.direct 1), ([182,78,403,325],.direct 1), ([182,468,143,221],.direct 5), ([182,468,143,325],.direct 19), ([182,468,403,221],.direct 5), ([364,78,143,221],.direct 1), ([364,78,143,325],.direct 1), ([364,78,403,221],.direct 1), ([364,78,403,325],.direct 1), ([364,468,143,221],.direct 5), ([364,468,143,325],.direct 19), ([364,468,403,221],.direct 5)]⟩,
  ⟨78,156,234,[[182,78,390,234], [182,468,390,312], [364,78,390,234], [364,468,390,312]],[([182,78,156,234],.direct 1), ([182,78,156,312],.direct 1), ([182,78,390,312],.combined (.multiplier 1 [[78,390]]) (.multiplier 5 [[312,390]]) (.unused) (.unused)), ([182,468,156,234],.direct 11), ([182,468,156,312],.direct 5), ([182,468,390,234],.direct 11), ([364,78,156,234],.direct 1), ([364,78,156,312],.direct 1), ([364,78,390,312],.combined (.multiplier 1 [[78,390]]) (.multiplier 5 [[312,390]]) (.unused) (.unused)), ([364,468,156,234],.direct 11), ([364,468,156,312],.direct 5), ([364,468,390,234],.direct 11)]⟩]

def lookupEndpoint (a b d : Nat) : Option EndpointCase :=
  endpointCases.find? fun e => e.a==a && e.b==b && e.d==d

def endpointCaseValid (a b d : Nat) : Bool :=
  match lookupEndpoint a b d with
  | none => false
  | some e =>
    endpointImpossible [182,a,b,d] e.good &&
      checkedOrientations [182,a,b,d] e.good e.witnesses

def fourthCertified (a b d : Nat) : Bool :=
  possible21.contains (a,b,d) || endpointCaseValid a b d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000000 in
theorem verified_fourth :
    possible27.all (fun (a,b,d) => fourthCertified a b d) = true := by decide +kernel

end ClassicalSchur.Reflection546
