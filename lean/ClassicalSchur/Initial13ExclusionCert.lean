/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/

/-!
# Zero-Mathlib Finite Kernel Certificates for `Initial13Exclusion`

All finite `decide +kernel` certificates for excluding the 13 supports of
`BlueprintS6.no_initial13` live here with zero Mathlib imports.
-/

namespace ClassicalSchur.Initial13ExclusionCert

/-! ## Core Arithmetic Helpers (Mod 546 & Mod 42) -/

def rep546 (x : Nat) : Nat :=
  let m := x % 546
  if m ≤ 273 then m else 546 - m

def pull546 (u i : Nat) : Nat := rep546 (u * i)

def sort3 (a b c : Nat) : Nat × Nat × Nat :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

def normTri546 (a b c : Nat) : Nat × Nat × Nat :=
  sort3 (rep546 a) (rep546 b) (rep546 c)

def fold42 (x y : Nat) : Nat :=
  let d := if x ≥ y then x - y else y - x
  if d ≤ 21 then d else 42 - d

def add42 (a b : Nat) : Nat :=
  let s := a + b
  if s < 42 then s else s - 42

def sub42 (a b : Nat) : Nat :=
  if a ≥ b then a - b else 42 + a - b

def isTri42 (a b c : Nat) : Bool :=
  a != 0 && b != 0 && c != 0 &&
  (a + b == c || a + c == b || b + c == a || a + b + c == 42)

def signed42 (F : List Nat) : List Nat :=
  (F.flatMap fun d => if d == 21 then [21] else [d, 42 - d])

def shiftPt (p h : Nat) (neg : Bool) : Nat :=
  if neg then sub42 h p else sub42 p h

/-! ## Part A: 17 Support-Orientation Pullback & Consistency Certificates -/

def allWitnessMults : List Nat := [1, 3, 5, 11, 17, 19, 29]

theorem cert_mults_safe :
    allWitnessMults.all (fun u =>
      (List.range' 1 161).all (fun i => decide (0 < u * i % 546)) &&
      decide (u % 13 != 0)) = true := by
  decide +kernel

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => let r := dedup xs; if r.elem x then r else x :: r

def isNodup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.elem x) && isNodup xs

def idxOfTri (t : Nat × Nat × Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | x :: xs => if x == t then some 0 else (idxOfTri t xs).map (· + 1)

def sitesOf (e1 e2 e3 : Nat) (bit0 : Bool) (t : Nat × Nat × Nat) : List Nat :=
  let (a, b, c) := t
  let forLbl (v : Nat) : List Nat :=
    if v == 182 then [if bit0 then 364 else 182]
    else if v == e1 || v == e2 || v == e3 then [546 - v]
    else [v, 546 - v]
  dedup (forLbl a ++ forLbl b ++ forLbl c)

def isSumFree (S : List Nat) : Bool :=
  !(S.any fun x => S.any fun y => S.elem (x + y))

def listDisjoint (A B : List Nat) : Bool :=
  !(A.any fun x => B.elem x)

def mergeGroupsGo : List (List Nat) → List Nat → List (List Nat) → List (List Nat)
  | [], c, sep => c :: sep
  | g :: gs, c, sep =>
    if listDisjoint g c then mergeGroupsGo gs c (g :: sep)
    else mergeGroupsGo gs (dedup (g ++ c)) sep

def mergeGroups (groups : List (List Nat)) (cur : List Nat) : List (List Nat) :=
  mergeGroupsGo groups cur []

def consistentBuild (mask : Nat) : Nat → List (List Nat) → List (List Nat) → Option (List (List Nat))
  | _, [], groups => some groups
  | i, s :: rest, groups =>
    if (mask / (2 ^ i)) % 2 == 1 then
      let gs' := mergeGroups groups s
      match gs' with
      | [] => none
      | head :: _ => if isSumFree head then consistentBuild mask (i + 1) rest gs' else none
    else consistentBuild mask (i + 1) rest groups

def consistentOmit (mask : Nat) (groups : List (List Nat)) : Nat → List (List Nat) → Bool
  | _, [] => true
  | i, s :: rest =>
    if (mask / (2 ^ i)) % 2 == 1 then consistentOmit mask groups (i + 1) rest
    else !(groups.any fun g => s.all fun x => g.elem x) && consistentOmit mask groups (i + 1) rest

def isConsistent (allSites : List (List Nat)) (mask : Nat) : Bool :=
  match consistentBuild mask 0 allSites [] with
  | none => false
  | some groups => consistentOmit mask groups 0 allSites

def listMemBit (idxs : List Nat) (mask : Nat) : Bool :=
  idxs.any fun i => (mask / (2 ^ i)) % 2 == 1

def scaleTri546 (u : Nat) (t : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (a, b, c) := t
  normTri546 (u * a) (u * b) (u * c)

structure Case17Spec where
  e1 : Nat
  e2 : Nat
  e3 : Nat
  bit0 : Bool
  pot : List (Nat × Nat × Nat)
  eqIdx : Nat
  mults : List Nat
  multIdxs : List (List Nat)
  surv : List (Nat × Nat × Nat × Nat) -- (mask, cidIdx, unitU, unitInv)
  deriving Inhabited

def canon10 : List (List (Nat × Nat × Nat)) := [

  [(13, 13, 26), (13, 182, 195), (13, 234, 247), (78, 234, 234), (130, 130, 260), (182, 182, 182)],
  [(13, 13, 26), (13, 234, 247), (78, 234, 234), (130, 130, 260), (182, 182, 182)],
  [(13, 117, 130), (52, 52, 104), (117, 117, 234), (130, 130, 260), (182, 182, 182)],
  [(13, 117, 130), (78, 104, 182), (104, 104, 208), (117, 117, 234), (130, 130, 260), (182, 182, 182)],
  [(13, 117, 130), (104, 104, 208), (117, 117, 234), (130, 130, 260), (130, 182, 234), (182, 182, 182)],
  [(13, 117, 130), (104, 104, 208), (117, 117, 234), (130, 130, 260), (182, 182, 182)],
  [(13, 182, 195), (26, 26, 52), (130, 208, 208), (156, 195, 195), (182, 182, 182)],
  [(13, 195, 208), (26, 26, 52), (130, 208, 208), (156, 195, 195), (182, 182, 182)],
  [(26, 26, 52), (130, 208, 208), (156, 156, 234), (182, 182, 182)],
  [(26, 26, 52), (130, 208, 208), (156, 195, 195), (182, 182, 182)],
]

def canon10_42 : List (List (Nat × Nat × Nat)) := [
  [(1, 1, 2), (1, 14, 15), (1, 18, 19), (6, 18, 18), (10, 10, 20), (14, 14, 14)],
  [(1, 1, 2), (1, 18, 19), (6, 18, 18), (10, 10, 20), (14, 14, 14)],
  [(1, 9, 10), (4, 4, 8), (9, 9, 18), (10, 10, 20), (14, 14, 14)],
  [(1, 9, 10), (6, 8, 14), (8, 8, 16), (9, 9, 18), (10, 10, 20), (14, 14, 14)],
  [(1, 9, 10), (8, 8, 16), (9, 9, 18), (10, 10, 20), (10, 14, 18), (14, 14, 14)],
  [(1, 9, 10), (8, 8, 16), (9, 9, 18), (10, 10, 20), (14, 14, 14)],
  [(1, 14, 15), (2, 2, 4), (10, 16, 16), (12, 15, 15), (14, 14, 14)],
  [(1, 15, 16), (2, 2, 4), (10, 16, 16), (12, 15, 15), (14, 14, 14)],
  [(2, 2, 4), (10, 16, 16), (12, 12, 18), (14, 14, 14)],
  [(2, 2, 4), (10, 16, 16), (12, 15, 15), (14, 14, 14)],
]

def cases17 : List Case17Spec := [
  { e1 := 13, e2 := 130, e3 := 234, bit0 := true,
    pot := [(13, 13, 26), (13, 130, 143), (13, 182, 195), (13, 234, 247), (78, 234, 234), (130, 130, 260), (130, 182, 234), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 3, 5, 19],
    multIdxs := [[0, 1], [4], [5], [3]],
    surv := [(189, 0, 1, 1), (185, 1, 1, 1)] },
  { e1 := 26, e2 := 130, e3 := 195, bit0 := false,
    pot := [(26, 26, 52), (26, 130, 156), (26, 156, 182), (26, 195, 221), (52, 130, 182), (130, 130, 260), (130, 195, 221), (156, 195, 195), (182, 182, 182)],
    eqIdx := 8,
    mults := [3, 11, 17, 29],
    multIdxs := [[7], [0], [3, 6], [5]],
    surv := [(429, 4, 5, 437), (425, 5, 5, 437)] },
  { e1 := 26, e2 := 130, e3 := 195, bit0 := true,
    pot := [(26, 26, 52), (26, 130, 156), (26, 182, 208), (26, 195, 221), (130, 130, 260), (130, 182, 234), (130, 195, 221), (156, 195, 195), (169, 182, 195), (182, 182, 182)],
    eqIdx := 9,
    mults := [3, 11, 17, 29],
    multIdxs := [[7], [0], [3, 6], [4]],
    surv := [(697, 3, 5, 437), (665, 5, 5, 437)] },
  { e1 := 26, e2 := 156, e3 := 208, bit0 := true,
    pot := [(26, 26, 52), (26, 156, 182), (26, 182, 208), (26, 208, 234), (130, 208, 208), (156, 156, 234), (156, 182, 208), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 3, 29],
    multIdxs := [[0], [5], [4]],
    surv := [(177, 8, 1, 1)] },
  { e1 := 26, e2 := 156, e3 := 221, bit0 := false,
    pot := [(26, 26, 52), (26, 156, 182), (26, 221, 247), (104, 221, 221), (156, 156, 234), (156, 169, 221), (182, 182, 182)],
    eqIdx := 6,
    mults := [1, 3, 17, 29],
    multIdxs := [[0], [4], [2, 3], [5]],
    surv := [(121, 1, 5, 437)] },
  { e1 := 39, e2 := 104, e3 := 260, bit0 := true,
    pot := [(26, 260, 260), (39, 39, 78), (39, 104, 143), (39, 182, 221), (39, 247, 260), (104, 104, 208), (104, 182, 260), (182, 182, 182)],
    eqIdx := 7,
    mults := [3, 5, 17],
    multIdxs := [[1], [0], [5]],
    surv := [(167, 7, 19, 115), (171, 6, 5, 437), (179, 2, 11, 149), (163, 9, 5, 437)] },
  { e1 := 39, e2 := 208, e3 := 260, bit0 := false,
    pot := [(26, 260, 260), (39, 39, 78), (39, 143, 182), (39, 208, 247), (39, 247, 260), (78, 208, 260), (130, 208, 208), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 5, 17, 19],
    multIdxs := [[1], [0], [6], [3, 4]],
    surv := [(211, 5, 11, 149)] },
  { e1 := 39, e2 := 208, e3 := 260, bit0 := true,
    pot := [(26, 260, 260), (39, 39, 78), (39, 182, 221), (39, 208, 247), (39, 247, 260), (78, 208, 260), (104, 182, 260), (130, 208, 208), (156, 182, 208), (182, 182, 182)],
    eqIdx := 9,
    mults := [1, 5, 17, 19],
    multIdxs := [[1], [0], [7], [3, 4]],
    surv := [(915, 3, 11, 149), (659, 5, 11, 149)] },
  { e1 := 52, e2 := 117, e3 := 130, bit0 := false,
    pot := [(52, 52, 104), (52, 117, 169), (52, 130, 182), (65, 117, 182), (117, 117, 234), (117, 130, 247), (130, 130, 260), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 3, 5],
    multIdxs := [[0], [4], [6]],
    surv := [(211, 2, 29, 113), (217, 6, 17, 257), (241, 7, 11, 149), (209, 9, 11, 149)] },
  { e1 := 52, e2 := 117, e3 := 260, bit0 := false,
    pot := [(26, 260, 260), (52, 52, 104), (52, 117, 169), (52, 130, 182), (52, 234, 260), (65, 117, 182), (117, 117, 234), (117, 169, 260), (182, 182, 182)],
    eqIdx := 8,
    mults := [1, 3, 5, 29],
    multIdxs := [[1], [6], [0], [2, 7]],
    surv := [(327, 5, 29, 113)] },
  { e1 := 52, e2 := 117, e3 := 260, bit0 := true,
    pot := [(26, 260, 260), (52, 52, 104), (52, 117, 169), (52, 182, 234), (52, 234, 260), (104, 182, 260), (117, 117, 234), (117, 169, 260), (117, 182, 247), (182, 182, 182)],
    eqIdx := 9,
    mults := [1, 3, 5, 29],
    multIdxs := [[1], [6], [0], [2, 7]],
    surv := [(591, 4, 29, 113), (583, 5, 29, 113)] },
  { e1 := 52, e2 := 130, e3 := 234, bit0 := true,
    pot := [(52, 52, 104), (52, 130, 182), (52, 182, 234), (52, 234, 260), (78, 234, 234), (130, 130, 260), (130, 182, 234), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 3, 5],
    multIdxs := [[0], [4], [5]],
    surv := [(177, 8, 11, 149)] },
  { e1 := 52, e2 := 195, e3 := 208, bit0 := false,
    pot := [(52, 52, 104), (52, 130, 182), (52, 208, 260), (130, 208, 208), (143, 195, 208), (156, 195, 195), (182, 182, 182)],
    eqIdx := 6,
    mults := [1, 3, 11, 17],
    multIdxs := [[0], [5], [2, 4], [3]],
    surv := [(121, 5, 19, 115)] },
  { e1 := 52, e2 := 195, e3 := 208, bit0 := true,
    pot := [(52, 52, 104), (52, 182, 234), (52, 208, 260), (130, 208, 208), (143, 195, 208), (156, 182, 208), (156, 195, 195), (169, 182, 195), (182, 182, 182)],
    eqIdx := 8,
    mults := [1, 3, 11, 17],
    multIdxs := [[0], [6], [2, 4], [3]],
    surv := [(347, 3, 19, 115), (377, 4, 19, 115), (345, 5, 19, 115)] },
  { e1 := 65, e2 := 78, e3 := 104, bit0 := false,
    pot := [(65, 65, 130), (65, 78, 143), (65, 104, 169), (65, 117, 182), (78, 78, 156), (78, 104, 182), (104, 104, 208), (182, 182, 182)],
    eqIdx := 7,
    mults := [3, 5, 11, 17],
    multIdxs := [[4], [0, 2], [1], [6]],
    surv := [(219, 0, 17, 257), (211, 1, 17, 257)] },
  { e1 := 78, e2 := 104, e3 := 260, bit0 := true,
    pot := [(26, 260, 260), (78, 78, 156), (78, 104, 182), (78, 182, 260), (78, 208, 260), (104, 104, 208), (104, 182, 260), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 5, 17],
    multIdxs := [[1], [0], [5]],
    surv := [(163, 8, 5, 437)] },
  { e1 := 78, e2 := 247, e3 := 260, bit0 := false,
    pot := [(26, 260, 260), (39, 247, 260), (52, 247, 247), (78, 78, 156), (78, 104, 182), (78, 208, 260), (78, 221, 247), (182, 182, 182)],
    eqIdx := 7,
    mults := [1, 5, 17, 19],
    multIdxs := [[3], [0], [6], [1, 2]],
    surv := [(205, 1, 11, 149)] },
]

def checkPotComplete (sp : Case17Spec) : Bool :=
  let supp := [182, sp.e1, sp.e2, sp.e3]
  supp.all (fun a => a % 13 == 0) &&
  sp.pot.all (fun (a, b, c) => a % 13 == 0 && b % 13 == 0 && c % 13 == 0 &&
    1 ≤ a && a ≤ b && b ≤ c && c ≤ 273) &&
  (sp.pot[sp.eqIdx]? == some (182, 182, 182)) &&
  supp.all fun a => supp.all fun b =>
    let s1 := (a + b) % 546
    let s2 := (546 + a - b) % 546
    (s1 == 0 ||
      let t := normTri546 a b s1
      sp.pot.elem t || !(isSumFree (sitesOf sp.e1 sp.e2 sp.e3 sp.bit0 t))) &&
    (s2 == 0 ||
      let t := normTri546 a b s2
      sp.pot.elem t || !(isSumFree (sitesOf sp.e1 sp.e2 sp.e3 sp.bit0 t)))

-- Since u is coprime to 13 and all support elements are divisible by 13,
-- any pullback triple with >=2 support labels has x=13*a, y=13*b with 1<=a<=b, a+b<=12!
def pairs12 : List (Nat × Nat) :=
  (List.range' 1 12).flatMap fun a =>
    (List.range' a (13 - 2 * a)).map fun b => (a, b)

def checkMultIdxs (sp : Case17Spec) : Bool :=
  sp.mults.length == sp.multIdxs.length &&
  sp.mults.all (fun u => allWitnessMults.elem u) &&
  (sp.mults.zip sp.multIdxs).all fun (u, idxs) =>
    pairs12.all fun (a, b) =>
      let t := normTri546 (u * (13 * a)) (u * (13 * b)) (u * (13 * (a + b)))
      match idxOfTri t sp.pot with
      | none => true
      | some idx => idxs.elem idx

def checkMaskRange (sp : Case17Spec) (allSites : List (List Nat)) (eqBit : Nat) : Nat → Bool
  | 0 => true
  | m' + 1 =>
    let ok :=
      if (m' / eqBit) % 2 == 0 then true
      else if !(sp.multIdxs.all fun idxs => listMemBit idxs m') then true
      else if !(isConsistent allSites m') then true
      else sp.surv.any fun (sm, _, _, _) => sm == m'
    ok && checkMaskRange sp allSites eqBit m'

def checkCase17Classify (sp : Case17Spec) : Bool :=
  let allSites := sp.pot.map (sitesOf sp.e1 sp.e2 sp.e3 sp.bit0)
  let eqBit := 2 ^ sp.eqIdx
  checkMaskRange sp allSites eqBit (2 ^ sp.pot.length) &&
  -- Also verify every surviving entry maps bijectively via unitU to canon10[cidIdx]!
  sp.surv.all fun (sm, cidIdx, u, uInv) =>
    (u * uInv) % 546 == 1 &&
    match canon10[cidIdx]? with
    | none => false
    | some q =>
      let sel := (List.range sp.pot.length).filterMap fun i =>
        if (sm / (2 ^ i)) % 2 == 1 then sp.pot[i]? else none
      let scaled := sel.map (scaleTri546 u)
      scaled.all (fun t => q.elem t) && q.all (fun t => scaled.elem t)

theorem cert_cases17_pot : cases17.all checkPotComplete = true := by decide +kernel
theorem cert_cases17_mults : cases17.all checkMultIdxs = true := by decide +kernel
theorem cert_cases17_classify : cases17.all checkCase17Classify = true := by decide +kernel

/-! ## Part B: Canonical Type Sets (`Fin 10`) -> 34 Colour Partitions -/

def canonComps : List (List (List Nat)) := [

  [[1, 2, 6, 14, 15, 18, 19], [10, 20]],
  [[1, 2, 6, 18, 19], [10, 20], [14]],
  [[1, 9, 10, 18, 20], [4, 8], [14]],
  [[1, 9, 10, 18, 20], [6, 8, 14, 16]],
  [[1, 9, 10, 14, 18, 20], [8, 16]],
  [[1, 9, 10, 18, 20], [8, 16], [14]],
  [[1, 12, 14, 15], [2, 4], [10, 16]],
  [[1, 10, 12, 15, 16], [2, 4], [14]],
  [[2, 4], [10, 16], [12, 18], [14]],
  [[2, 4], [10, 16], [12, 15], [14]],
]

def canonParts : List (List (List Nat × Nat)) := [
  [([0, 1], 0)],
  [([0, 1, 0], 1), ([0, 1, 1], 2), ([0, 1, 2], 3)],
  [([0, 1, 1], 4), ([0, 1, 2], 5)],
  [([0, 1], 6)],
  [([0, 1], 7)],
  [([0, 1, 1], 8), ([0, 1, 2], 9)],
  [([0, 1, 1], 10), ([0, 1, 2], 11)],
  [([0, 1, 1], 12), ([0, 1, 2], 13)],
  [([0, 0, 1, 1], 14), ([0, 0, 1, 2], 15), ([0, 1, 0, 1], 16), ([0, 1, 0, 2], 17), ([0, 1, 1, 0], 18), ([0, 1, 1, 2], 19), ([0, 1, 2, 0], 20), ([0, 1, 2, 1], 21), ([0, 1, 2, 2], 22), ([0, 1, 2, 3], 23)],
  [([0, 0, 1, 1], 24), ([0, 0, 1, 2], 25), ([0, 1, 0, 1], 26), ([0, 1, 0, 2], 27), ([0, 1, 1, 0], 28), ([0, 1, 1, 2], 29), ([0, 1, 2, 0], 30), ([0, 1, 2, 1], 31), ([0, 1, 2, 2], 32), ([0, 1, 2, 3], 33)],
]

def partF : List (List (List Nat)) := [
  [[1, 2, 6, 14, 15, 18, 19], [10, 20], [], [], []],
  [[1, 2, 6, 14, 18, 19], [10, 20], [], [], []],
  [[1, 2, 6, 18, 19], [10, 14, 20], [], [], []],
  [[1, 2, 6, 18, 19], [10, 20], [14], [], []],
  [[1, 9, 10, 18, 20], [4, 8, 14], [], [], []],
  [[1, 9, 10, 18, 20], [4, 8], [14], [], []],
  [[1, 9, 10, 18, 20], [6, 8, 14, 16], [], [], []],
  [[1, 9, 10, 14, 18, 20], [8, 16], [], [], []],
  [[1, 9, 10, 18, 20], [8, 14, 16], [], [], []],
  [[1, 9, 10, 18, 20], [8, 16], [14], [], []],
  [[1, 12, 14, 15], [2, 4, 10, 16], [], [], []],
  [[1, 12, 14, 15], [2, 4], [10, 16], [], []],
  [[1, 10, 12, 15, 16], [2, 4, 14], [], [], []],
  [[1, 10, 12, 15, 16], [2, 4], [14], [], []],
  [[2, 4, 10, 16], [12, 14, 18], [], [], []],
  [[2, 4, 10, 16], [12, 18], [14], [], []],
  [[2, 4, 12, 18], [10, 14, 16], [], [], []],
  [[2, 4, 12, 18], [10, 16], [14], [], []],
  [[2, 4, 14], [10, 12, 16, 18], [], [], []],
  [[2, 4], [10, 12, 16, 18], [14], [], []],
  [[2, 4, 14], [10, 16], [12, 18], [], []],
  [[2, 4], [10, 14, 16], [12, 18], [], []],
  [[2, 4], [10, 16], [12, 14, 18], [], []],
  [[2, 4], [10, 16], [12, 18], [14], []],
  [[2, 4, 10, 16], [12, 14, 15], [], [], []],
  [[2, 4, 10, 16], [12, 15], [14], [], []],
  [[2, 4, 12, 15], [10, 14, 16], [], [], []],
  [[2, 4, 12, 15], [10, 16], [14], [], []],
  [[2, 4, 14], [10, 12, 15, 16], [], [], []],
  [[2, 4], [10, 12, 15, 16], [14], [], []],
  [[2, 4, 14], [10, 16], [12, 15], [], []],
  [[2, 4], [10, 14, 16], [12, 15], [], []],
  [[2, 4], [10, 16], [12, 14, 15], [], []],
  [[2, 4], [10, 16], [12, 15], [14], []],
]

def genCanonAsgns (len : Nat) : List (List Nat) :=
  let rec go (rem maxUsed : Nat) (acc : List Nat) : List (List Nat) :=
    match rem with
    | 0 => [acc.reverse]
    | r + 1 =>
      let bound := min 5 (maxUsed + 2)
      (List.range bound).flatMap fun c =>
        go r (if c > maxUsed then c else maxUsed) (c :: acc)
  match len with
  | 0 => [[]]
  | l + 1 => go l 0 [0]

def isExactPart42 (q42 : List (Nat × Nat × Nat)) (Fs : List (List Nat)) : Bool :=
  -- Every triangle in Fs's monochromatic classes is in q42, and every q42 triangle is in some F!
  Fs.all (fun F =>
    let sF := signed42 F
    sF.all fun x => sF.all fun y =>
      if x == y then true
      else
        let d := sub42 y x
        if sF.elem d then q42.elem (sort3 (fold42 x 0) (fold42 y 0) (fold42 d 0))
        else true) &&
  q42.all (fun (a, b, c) =>
    Fs.any fun F => F.elem a && F.elem b && F.elem c)

def buildFsFromAsgn (comps : List (List Nat)) (asgn : List Nat) : List (List Nat) :=
  (List.range 5).map fun col =>
    dedup (((comps.zip asgn).filterMap fun (comp, c) => if c == col then some comp else none).flatten)

def checkPartB : Bool :=
  (List.range 10).all fun cid =>
    match canon10[cid]?, canon10_42[cid]?, canonComps[cid]?, canonParts[cid]? with
    | some q, some q42, some comps, some cparts =>
      -- 1. canon10_42 is exact /13 of canon10
      (q == q42.map (fun (a, b, c) => (13 * a, 13 * b, 13 * c))) &&
      -- 2. comps has <= 4 components, and every element of a component is connected via q42
      comps.length ≤ 4 &&
      -- Check every component is connected in the label-cooccurrence graph of q42!
      comps.all (fun comp =>
        match comp with
        | [] => false
        | r :: _ =>
          -- BFS from r using q42 edges covers comp
          let step (S : List Nat) : List Nat :=
            dedup (q42.foldl (fun acc (a, b, c) =>
              if acc.elem a || acc.elem b || acc.elem c then a :: b :: c :: acc else acc) S)
          let reach := step (step (step (step [r])))
          comp.all (fun x => reach.elem x)) &&
      -- Every label in q42 appears in some comp
      q42.all (fun (a, b, c) =>
        comps.any (fun comp => comp.elem a && comp.elem b && comp.elem c)) &&
      -- 3. Every canonical assignment is either non-exact or in cparts matching partF!
      (genCanonAsgns comps.length).all (fun asgn =>
        let Fs := buildFsFromAsgn comps asgn
        if isExactPart42 q42 Fs then
          match cparts.find? (fun (a, _) => a == asgn) with
          | none => false
          | some (_, pidx) =>
            match partF[pidx]? with
            | none => false
            | some pFs =>
              (List.range 5).all fun i =>
                match Fs[i]?, pFs[i]? with
                | some f1, some f2 => f1.all (fun x => f2.elem x) && f2.all (fun x => f1.elem x)
                | _, _ => false
        else true)
    | _, _, _, _ => false

theorem cert_partB : checkPartB = true := by decide +kernel

/-! ## Part C: Refutation Trees, Covers, `degBounds`, `connPairs`, and Final 34-Partition DP -/

inductive Refute where
  | doneA (d d1 d2 : Nat)
  | doneB (d d1 d2 : Nat)
  | forceA (d d1 d2 : Nat) (rest : Refute)
  | forceB (d d1 d2 : Nat) (rest : Refute)
  | split (d : Nat) (ifA ifB : Refute)

def checkRefute (Fa Fb : List Nat) : List Nat → List Nat → List Nat → Refute → Bool
  | curA, _, _, .doneA d d1 d2 =>
    !(Fa.elem d) && curA.elem d && curA.elem d1 && curA.elem d2 && isTri42 d d1 d2
  | _, curB, _, .doneB d d1 d2 =>
    !(Fb.elem d) && curB.elem d && curB.elem d1 && curB.elem d2 && isTri42 d d1 d2
  | curA, curB, L, .forceA d d1 d2 rest =>
    L.elem d && !(Fb.elem d) &&
    (d1 == d || curB.elem d1) && (d2 == d || curB.elem d2) && isTri42 d d1 d2 &&
    checkRefute Fa Fb (d :: curA) curB L rest
  | curA, curB, L, .forceB d d1 d2 rest =>
    L.elem d && !(Fa.elem d) &&
    (d1 == d || curA.elem d1) && (d2 == d || curA.elem d2) && isTri42 d d1 d2 &&
    checkRefute Fa Fb curA (d :: curB) L rest
  | curA, curB, L, .split d ifA ifB =>
    L.elem d &&
    checkRefute Fa Fb (d :: curA) curB L ifA &&
    checkRefute Fa Fb curA (d :: curB) L ifB

/-! ### Part C.1: Covers and `mono <= 3` for all 34 partitions -/

def partCover : List (List (List Nat)) := [

  [[1, 14, 18, 24, 27, 41], [10, 32], [], [], []],
  [[1, 14, 18, 24, 41], [10, 32], [], [], []],
  [[1, 18, 24, 41], [10, 28, 32], [], [], []],
  [[1, 18, 24, 41], [10, 32], [28], [], []],
  [[9, 10, 32, 33], [4, 28, 34], [], [], []],
  [[9, 10, 32, 33], [4, 34], [28], [], []],
  [[9, 10, 32, 33], [8, 14, 34, 36], [], [], []],
  [[10, 14, 18, 32, 33, 41], [8, 26], [], [], []],
  [[9, 10, 32, 33], [8, 28, 34], [], [], []],
  [[9, 10, 32, 33], [8, 26], [28], [], []],
  [[1, 14, 15, 27], [2, 10, 16, 38], [], [], []],
  [[1, 14, 15, 27], [2, 40], [10, 16], [], []],
  [[15, 16, 26, 27], [2, 28, 38], [], [], []],
  [[15, 16, 26, 27], [2, 40], [28], [], []],
  [[2, 10, 16, 38], [12, 14, 18], [], [], []],
  [[2, 10, 16, 38], [12, 18], [28], [], []],
  [[2, 12, 18, 38], [10, 16, 28], [], [], []],
  [[2, 12, 18, 38], [10, 16], [28], [], []],
  [[2, 28, 38], [10, 12, 16, 18], [], [], []],
  [[2, 40], [10, 12, 16, 18], [28], [], []],
  [[2, 28, 38], [10, 16], [12, 18], [], []],
  [[2, 40], [10, 16, 28], [12, 18], [], []],
  [[2, 40], [10, 16], [12, 14, 18], [], []],
  [[2, 40], [10, 16], [12, 18], [28], []],
  [[2, 10, 16, 38], [12, 15, 28], [], [], []],
  [[2, 10, 16, 38], [27, 30], [28], [], []],
  [[2, 12, 15, 38], [10, 16, 28], [], [], []],
  [[2, 12, 15, 38], [10, 16], [28], [], []],
  [[2, 28, 38], [10, 12, 15, 16], [], [], []],
  [[2, 40], [10, 12, 15, 16], [28], [], []],
  [[2, 28, 38], [10, 16], [27, 30], [], []],
  [[2, 40], [10, 16, 28], [27, 30], [], []],
  [[2, 40], [10, 16], [12, 15, 28], [], []],
  [[2, 40], [10, 16], [27, 30], [28], []],
]

def checkMono3 (F : List Nat) : Bool :=
  let sF := signed42 F
  -- No 3 distinct u, v, w in sF with all pairwise diffs in sF (so clique size <= 1+2 = 3!)
  !(sF.any fun u => sF.any fun v => sF.any fun w =>
    u < v && v < w &&
    sF.elem (sub42 v u) && sF.elem (sub42 w u) && sF.elem (sub42 w v))

def checkCover (F cov : List Nat) : Bool :=
  let sF := signed42 F
  isNodup cov &&
  cov.all (fun x => 0 < x && x < 42) &&
  sF.all fun u => sF.all fun v =>
    if u == v then true
    else if sF.elem (sub42 v u) then cov.elem u || cov.elem v
    else true

def checkAllPartsBasic : Bool :=
  (List.range 34).all fun p =>
    match partF[p]?, partCover[p]? with
    | some Fs, some covs =>
      Fs.length == 5 && covs.length == 5 &&
      -- Pairwise disjoint F_i, all in 1..21
      (List.range 5).all (fun i =>
        match Fs[i]?, covs[i]? with
        | some Fi, some Ci =>
          isNodup Fi && Fi.all (fun d => 1 ≤ d && d ≤ 21) &&
          checkMono3 Fi && checkCover Fi Ci &&
          (List.range 5).all (fun j =>
            if i == j then true
            else match Fs[j]? with
              | some Fj => listDisjoint Fi Fj
              | none => false)
        | _, _ => false)
    | _, _ => false

theorem cert_parts_basic : checkAllPartsBasic = true := by decide +kernel

/-! ### Part C.2: Unique `degBounds` (`degree_42`) -/

structure DegSpec where
  Fa : List Nat
  Fb : List Nat
  Fother : List Nat
  bound : Nat
  deriving Inhabited

def degSpecs : List DegSpec := [

  { Fa := [1, 2, 6, 14, 15, 18, 19], Fb := [10, 20], Fother := [], bound := 4 },
  { Fa := [10, 20], Fb := [1, 2, 6, 14, 15, 18, 19], Fother := [], bound := 4 },
  { Fa := [1, 2, 6, 14, 15, 18, 19], Fb := [], Fother := [10, 20], bound := 4 },
  { Fa := [1, 2, 6, 14, 18, 19], Fb := [10, 20], Fother := [], bound := 4 },
  { Fa := [10, 20], Fb := [1, 2, 6, 14, 18, 19], Fother := [], bound := 4 },
  { Fa := [1, 2, 6, 14, 18, 19], Fb := [], Fother := [10, 20], bound := 4 },
  { Fa := [10, 20], Fb := [], Fother := [1, 2, 6, 14, 18, 19], bound := 3 },
  { Fa := [1, 2, 6, 18, 19], Fb := [10, 14, 20], Fother := [], bound := 4 },
  { Fa := [10, 14, 20], Fb := [1, 2, 6, 18, 19], Fother := [], bound := 4 },
  { Fa := [1, 2, 6, 18, 19], Fb := [], Fother := [10, 14, 20], bound := 4 },
  { Fa := [10, 14, 20], Fb := [], Fother := [1, 2, 6, 18, 19], bound := 3 },
  { Fa := [1, 2, 6, 18, 19], Fb := [10, 20], Fother := [14], bound := 4 },
  { Fa := [10, 20], Fb := [1, 2, 6, 18, 19], Fother := [14], bound := 4 },
  { Fa := [1, 2, 6, 18, 19], Fb := [14], Fother := [10, 20], bound := 4 },
  { Fa := [14], Fb := [1, 2, 6, 18, 19], Fother := [10, 20], bound := 3 },
  { Fa := [10, 20], Fb := [14], Fother := [1, 2, 6, 18, 19], bound := 3 },
  { Fa := [14], Fb := [10, 20], Fother := [1, 2, 6, 18, 19], bound := 3 },
  { Fa := [1, 9, 10, 18, 20], Fb := [4, 8, 14], Fother := [], bound := 4 },
  { Fa := [4, 8, 14], Fb := [1, 9, 10, 18, 20], Fother := [], bound := 4 },
  { Fa := [1, 9, 10, 18, 20], Fb := [], Fother := [4, 8, 14], bound := 4 },
  { Fa := [1, 9, 10, 18, 20], Fb := [14], Fother := [4, 8], bound := 4 },
  { Fa := [14], Fb := [1, 9, 10, 18, 20], Fother := [4, 8], bound := 3 },
  { Fa := [4, 8], Fb := [14], Fother := [1, 9, 10, 18, 20], bound := 4 },
  { Fa := [14], Fb := [4, 8], Fother := [1, 9, 10, 18, 20], bound := 3 },
  { Fa := [1, 9, 10, 18, 20], Fb := [], Fother := [6, 8, 14, 16], bound := 4 },
  { Fa := [1, 9, 10, 14, 18, 20], Fb := [8, 16], Fother := [], bound := 4 },
  { Fa := [8, 16], Fb := [1, 9, 10, 14, 18, 20], Fother := [], bound := 4 },
  { Fa := [1, 9, 10, 14, 18, 20], Fb := [], Fother := [8, 16], bound := 4 },
  { Fa := [1, 9, 10, 18, 20], Fb := [8, 14, 16], Fother := [], bound := 4 },
  { Fa := [8, 14, 16], Fb := [1, 9, 10, 18, 20], Fother := [], bound := 4 },
  { Fa := [1, 9, 10, 18, 20], Fb := [], Fother := [8, 14, 16], bound := 4 },
  { Fa := [8, 14, 16], Fb := [], Fother := [1, 9, 10, 18, 20], bound := 3 },
  { Fa := [1, 9, 10, 18, 20], Fb := [14], Fother := [8, 16], bound := 4 },
  { Fa := [14], Fb := [1, 9, 10, 18, 20], Fother := [8, 16], bound := 3 },
  { Fa := [1, 12, 14, 15], Fb := [2, 4, 10, 16], Fother := [], bound := 4 },
  { Fa := [2, 4, 10, 16], Fb := [1, 12, 14, 15], Fother := [], bound := 4 },
  { Fa := [1, 12, 14, 15], Fb := [], Fother := [2, 4, 10, 16], bound := 4 },
  { Fa := [1, 12, 14, 15], Fb := [2, 4], Fother := [10, 16], bound := 4 },
  { Fa := [2, 4], Fb := [1, 12, 14, 15], Fother := [10, 16], bound := 4 },
  { Fa := [1, 12, 14, 15], Fb := [10, 16], Fother := [2, 4], bound := 4 },
  { Fa := [10, 16], Fb := [1, 12, 14, 15], Fother := [2, 4], bound := 4 },
  { Fa := [1, 10, 12, 15, 16], Fb := [2, 4, 14], Fother := [], bound := 4 },
  { Fa := [2, 4, 14], Fb := [1, 10, 12, 15, 16], Fother := [], bound := 4 },
  { Fa := [1, 10, 12, 15, 16], Fb := [], Fother := [2, 4, 14], bound := 4 },
  { Fa := [1, 10, 12, 15, 16], Fb := [2, 4], Fother := [14], bound := 4 },
  { Fa := [2, 4], Fb := [1, 10, 12, 15, 16], Fother := [14], bound := 4 },
  { Fa := [1, 10, 12, 15, 16], Fb := [14], Fother := [2, 4], bound := 4 },
  { Fa := [14], Fb := [1, 10, 12, 15, 16], Fother := [2, 4], bound := 4 },
  { Fa := [2, 4, 10, 16], Fb := [12, 14, 18], Fother := [], bound := 4 },
  { Fa := [12, 14, 18], Fb := [2, 4, 10, 16], Fother := [], bound := 4 },
  { Fa := [2, 4, 10, 16], Fb := [], Fother := [12, 14, 18], bound := 4 },
  { Fa := [12, 18], Fb := [14], Fother := [2, 4, 10, 16], bound := 4 },
  { Fa := [14], Fb := [12, 18], Fother := [2, 4, 10, 16], bound := 3 },
  { Fa := [2, 4, 12, 18], Fb := [10, 14, 16], Fother := [], bound := 4 },
  { Fa := [10, 14, 16], Fb := [2, 4, 12, 18], Fother := [], bound := 4 },
  { Fa := [2, 4, 12, 18], Fb := [], Fother := [10, 14, 16], bound := 4 },
  { Fa := [2, 4, 12, 18], Fb := [14], Fother := [10, 16], bound := 4 },
  { Fa := [14], Fb := [2, 4, 12, 18], Fother := [10, 16], bound := 3 },
  { Fa := [10, 16], Fb := [14], Fother := [2, 4, 12, 18], bound := 4 },
  { Fa := [14], Fb := [10, 16], Fother := [2, 4, 12, 18], bound := 3 },
  { Fa := [2, 4, 14], Fb := [10, 12, 16, 18], Fother := [], bound := 4 },
  { Fa := [10, 12, 16, 18], Fb := [2, 4, 14], Fother := [], bound := 4 },
  { Fa := [10, 12, 16, 18], Fb := [], Fother := [2, 4, 14], bound := 4 },
  { Fa := [2, 4], Fb := [14], Fother := [10, 12, 16, 18], bound := 4 },
  { Fa := [14], Fb := [2, 4], Fother := [10, 12, 16, 18], bound := 3 },
  { Fa := [10, 12, 16, 18], Fb := [14], Fother := [2, 4], bound := 4 },
  { Fa := [14], Fb := [10, 12, 16, 18], Fother := [2, 4], bound := 3 },
  { Fa := [2, 4, 14], Fb := [], Fother := [10, 12, 16, 18], bound := 4 },
  { Fa := [10, 14, 16], Fb := [], Fother := [2, 4, 12, 18], bound := 4 },
  { Fa := [2, 4], Fb := [12, 14, 18], Fother := [10, 16], bound := 4 },
  { Fa := [12, 14, 18], Fb := [2, 4], Fother := [10, 16], bound := 4 },
  { Fa := [12, 14, 18], Fb := [], Fother := [2, 4, 10, 16], bound := 4 },
  { Fa := [2, 4, 10, 16], Fb := [12, 14, 15], Fother := [], bound := 4 },
  { Fa := [12, 14, 15], Fb := [2, 4, 10, 16], Fother := [], bound := 4 },
  { Fa := [2, 4, 10, 16], Fb := [], Fother := [12, 14, 15], bound := 4 },
  { Fa := [2, 4, 10, 16], Fb := [12, 15], Fother := [14], bound := 4 },
  { Fa := [12, 15], Fb := [2, 4, 10, 16], Fother := [14], bound := 4 },
  { Fa := [2, 4, 12, 15], Fb := [10, 14, 16], Fother := [], bound := 4 },
  { Fa := [10, 14, 16], Fb := [2, 4, 12, 15], Fother := [], bound := 4 },
  { Fa := [2, 4, 12, 15], Fb := [], Fother := [10, 14, 16], bound := 4 },
  { Fa := [2, 4, 12, 15], Fb := [14], Fother := [10, 16], bound := 4 },
  { Fa := [14], Fb := [2, 4, 12, 15], Fother := [10, 16], bound := 3 },
  { Fa := [10, 16], Fb := [14], Fother := [2, 4, 12, 15], bound := 4 },
  { Fa := [14], Fb := [10, 16], Fother := [2, 4, 12, 15], bound := 3 },
  { Fa := [2, 4, 14], Fb := [10, 12, 15, 16], Fother := [], bound := 4 },
  { Fa := [10, 12, 15, 16], Fb := [2, 4, 14], Fother := [], bound := 4 },
  { Fa := [10, 12, 15, 16], Fb := [], Fother := [2, 4, 14], bound := 4 },
  { Fa := [2, 4], Fb := [14], Fother := [10, 12, 15, 16], bound := 4 },
  { Fa := [14], Fb := [2, 4], Fother := [10, 12, 15, 16], bound := 3 },
  { Fa := [10, 12, 15, 16], Fb := [14], Fother := [2, 4], bound := 4 },
  { Fa := [14], Fb := [10, 12, 15, 16], Fother := [2, 4], bound := 3 },
  { Fa := [2, 4, 14], Fb := [12, 15], Fother := [10, 16], bound := 4 },
  { Fa := [12, 15], Fb := [2, 4, 14], Fother := [10, 16], bound := 4 },
  { Fa := [10, 16], Fb := [12, 15], Fother := [2, 4, 14], bound := 4 },
  { Fa := [12, 15], Fb := [10, 16], Fother := [2, 4, 14], bound := 4 },
  { Fa := [2, 4, 14], Fb := [], Fother := [10, 12, 15, 16], bound := 4 },
  { Fa := [2, 4], Fb := [12, 15], Fother := [10, 14, 16], bound := 4 },
  { Fa := [12, 15], Fb := [2, 4], Fother := [10, 14, 16], bound := 4 },
  { Fa := [10, 14, 16], Fb := [12, 15], Fother := [2, 4], bound := 4 },
  { Fa := [12, 15], Fb := [10, 14, 16], Fother := [2, 4], bound := 4 },
  { Fa := [10, 14, 16], Fb := [], Fother := [2, 4, 12, 15], bound := 4 },
  { Fa := [2, 4], Fb := [12, 14, 15], Fother := [10, 16], bound := 4 },
  { Fa := [12, 14, 15], Fb := [2, 4], Fother := [10, 16], bound := 4 },
  { Fa := [10, 16], Fb := [12, 14, 15], Fother := [2, 4], bound := 4 },
  { Fa := [12, 14, 15], Fb := [10, 16], Fother := [2, 4], bound := 4 },
  { Fa := [12, 14, 15], Fb := [], Fother := [2, 4, 10, 16], bound := 4 },
]

def maxBClique42 (sFb cand : List Nat) : Nat :=
  if cand.isEmpty then 0
  else if cand.any (fun a => cand.any fun b => cand.any fun c =>
    a < b && b < c && sFb.elem (sub42 b a) && sFb.elem (sub42 c a) && sFb.elem (sub42 c b)) then 3
  else if cand.any (fun a => cand.any fun b => a < b && sFb.elem (sub42 b a)) then 2
  else 1

def degDfs (sp : DegSpec) (sFb : List Nat) (chosen : List Nat) (rem : List Nat)
    (hasBEdge : Bool) (joined common : List Nat) : Bool :=
  let l := chosen.length
  let ok0 := l ≤ sp.bound
  let ok1 := !hasBEdge || joined.isEmpty || (l + 1 ≤ sp.bound)
  let ok2 := (l == 0) || (l + maxBClique42 sFb common ≤ sp.bound)
  if !(ok0 && ok1 && ok2) then false
  else
    match rem with
    | [] => true
    | x :: rest =>
      let skipOk := degDfs sp sFb chosen rest hasBEdge joined common
      if !skipOk then false
      else
        let pairOk := chosen.all fun u => !(sp.Fother.elem (fold42 x u))
        let triOk := chosen.all fun u => chosen.all fun v =>
          if u < v then
            let duv := sp.Fa.elem (fold42 v u)
            let dux := sp.Fa.elem (fold42 x u)
            let dvx := sp.Fa.elem (fold42 x v)
            duv || dux || dvx ||
            (sp.Fb.elem (fold42 v u) && sp.Fb.elem (fold42 x u) && sp.Fb.elem (fold42 x v))
          else true
        if !(pairOk && triOk) then true
        else
          let newHasB := hasBEdge || chosen.any (fun u => !(sp.Fa.elem (fold42 x u)))
          let newJoined := chosen.foldl (fun j u =>
            let d := fold42 x u
            if sp.Fa.elem d then j
            else if sp.Fb.elem d then
              j.filter fun r => sFb.elem (sub42 r u) && sFb.elem (sub42 r x)
            else []) joined
          let newCommon := common.filter fun r => sFb.elem (sub42 r x)
          degDfs sp sFb (x :: chosen) rest newHasB newJoined newCommon

def checkDegSpec (sp : DegSpec) : Bool :=
  if sp.bound < 3 then false
  else
    let sFa := signed42 sp.Fa
    let sFb := signed42 sp.Fb
    let RCand := (List.range' 1 41).filter fun r =>
      !(sFa.elem r) && !(sp.Fb.elem (fold42 r 0)) && !(sp.Fother.elem (fold42 r 0))
    degDfs sp sFb [] sFa false RCand RCand

theorem cert_degSpecs : degSpecs.all checkDegSpec = true := by decide +kernel

/-! ### Part C.3: Unique 61 `connPairs` (Closed-Invariant + O(1) Witnesses) -/

inductive StepWit where
  | b2 (u1 v1 u2 v2 : Nat)
  | b3 (u1 v1 u2 v2 u3 v3 : Nat)
  | ok (ci h : Nat) (neg : Bool)

def hasOpp6 (Fa Fb : List Nat) (w : List Nat) : Bool :=
  match w with
  | [v0, v1, v2, v3, v4, v5] =>
    let pts := #[v0, v1, v2, v3, v4, v5]
    let isA (i j : Nat) := Fa.elem (fold42 pts[i]! pts[j]!)
    let isB (i j : Nat) := Fb.elem (fold42 pts[i]! pts[j]!)
    -- 20 ways to pick 3 indices for A-triangle and remaining 3 for B-triangle
    let splits : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
      (0,1,2,3,4,5), (0,1,3,2,4,5), (0,1,4,2,3,5), (0,1,5,2,3,4),
      (0,2,3,1,4,5), (0,2,4,1,3,5), (0,2,5,1,3,4), (0,3,4,1,2,5),
      (0,3,5,1,2,4), (0,4,5,1,2,3),
      (3,4,5,0,1,2), (2,4,5,0,1,3), (2,3,5,0,1,4), (2,3,4,0,1,5),
      (1,4,5,0,2,3), (1,3,5,0,2,4), (1,3,4,0,2,5), (1,2,5,0,3,4),
      (1,2,4,0,3,5), (1,2,3,0,4,5)]
    splits.any fun (a0, a1, a2, b0, b1, b2) =>
      isA a0 a1 && isA a0 a2 && isA a1 a2 &&
      isB b0 b1 && isB b0 b2 && isB b1 b2
  | _ => false

def checkConnHead (Fa Fb : List Nat) (r : Nat) (C : List (List Nat))
    (links : List (Nat × Nat))
    (bad1Ref : List (Nat × Refute))
    (bad2Ref : List (Nat × Nat × Refute))
    (bad3Ref : List (Nat × Nat × Nat × Refute)) : Bool :=
  -- 1. Basic C checks: [0] in C, all nodup, < 42, len <= r, no opp6 if r==6 && Fa,Fb nonempty
  C.elem [0] &&
  C.all (fun w => isNodup w && w.all (· < 42) && w.length ≤ r &&
    (if r == 6 && !Fa.isEmpty && !Fb.isEmpty then !(hasOpp6 Fa Fb w) else true)) &&
  -- 2. links covers ALL triangles (x, y) in signed42 Fa and signed42 Fb with x < y
  (let sFa := signed42 Fa; let sFb := signed42 Fb
   links.all (fun (x, y) => 0 < x && x < y && y < 42) &&
   sFa.all (fun x => sFa.all fun y => if x < y && sFa.elem (sub42 y x) then links.elem (x, y) else true) &&
   sFb.all (fun x => sFb.all fun y => if x < y && sFb.elem (sub42 y x) then links.elem (x, y) else true)) &&
  -- 3. Every bad1/bad2/bad3 entry has a valid Refute proof!
  bad1Ref.all (fun (d, rf) => checkRefute Fa Fb Fa Fb [d] rf) &&
  bad2Ref.all (fun (d1, d2, rf) => checkRefute Fa Fb Fa Fb [d1, d2] rf) &&
  bad3Ref.all (fun (d1, d2, d3, rf) => checkRefute Fa Fb Fa Fb [d1, d2, d3] rf)

def isBad3Of (b3r : List (Nat × Nat × Nat × Refute)) (a b c : Nat) : Bool :=
  let s := sort3 a b c
  b3r.any fun (x, y, z, _) => s == (x, y, z)

def hasBad1New (isBad1 : Nat → Bool) (newVs w' : List Nat) : Bool :=
  newVs.any fun u => w'.any fun v => u != v && isBad1 (fold42 u v)

def checkOneStep (isBad1 : Nat → Bool) (isBad2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute))
    (getC : Nat → List Nat) (cLen : Nat) (w : List Nat) (v1 v2 : Nat)
    (cw : List StepWit) : Option (List StepWit) :=
  let h1 := w.elem v1
  let h2 := w.elem v2
  if h1 && h2 then some cw
  else
    let newVs := if h1 then [v2] else if h2 then [v1] else [v1, v2]
    let w' := if h1 then v2 :: w else if h2 then v1 :: w else v1 :: v2 :: w
    if hasBad1New isBad1 newVs w' then some cw
    else
      match cw with
      | [] => none
      | .b2 u1 v1 u2 v2 :: rest =>
        if u1 != v1 && u2 != v2 && w'.elem u1 && w'.elem v1 && w'.elem u2 && w'.elem v2 &&
           isBad2 (fold42 u1 v1) (fold42 u2 v2) then some rest else none
      | .b3 u1 v1 u2 v2 u3 v3 :: rest =>
        if u1 != v1 && u2 != v2 && u3 != v3 &&
           w'.elem u1 && w'.elem v1 && w'.elem u2 && w'.elem v2 && w'.elem u3 && w'.elem v3 &&
           isBad3Of b3r (fold42 u1 v1) (fold42 u2 v2) (fold42 u3 v3) then some rest else none
      | .ok ci h neg :: rest =>
        let tgt := getC ci
        if ci < cLen && h < 42 && w'.length == tgt.length &&
           w'.all (fun p => tgt.elem (shiftPt p h neg)) then some rest else none

def connGoL (isBad1 : Nat → Bool) (isBad2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute)) (getC : Nat → List Nat) (cLen : Nat)
    (w : List Nat) (t : Nat) : List (Nat × Nat) → List StepWit → Option (List StepWit)
  | [], cw => some cw
  | (x, y) :: ls, cw =>
    match checkOneStep isBad1 isBad2 b3r getC cLen w (add42 t x) (add42 t y) cw with
    | none => none
    | some cw' => connGoL isBad1 isBad2 b3r getC cLen w t ls cw'

def connGoT (isBad1 : Nat → Bool) (isBad2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute)) (getC : Nat → List Nat) (cLen : Nat)
    (links : List (Nat × Nat)) (w : List Nat) : List Nat → List StepWit → Option (List StepWit)
  | [], cw => some cw
  | t :: ts, cw =>
    match connGoL isBad1 isBad2 b3r getC cLen w t links cw with
    | none => none
    | some cw' => connGoT isBad1 isBad2 b3r getC cLen links w ts cw'

def connGoC (isBad1 : Nat → Bool) (isBad2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute)) (getC : Nat → List Nat) (cLen : Nat)
    (links : List (Nat × Nat)) : List (List Nat) → List StepWit → Bool
  | [], _ => true
  | w :: ws, cw =>
    match connGoT isBad1 isBad2 b3r getC cLen links w w cw with
    | none => false
    | some cw' => connGoC isBad1 isBad2 b3r getC cLen links ws cw'

def checkConnSteps (isBad1 : Nat → Bool) (isBad2 : Nat → Nat → Bool)
    (b3r : List (Nat × Nat × Nat × Refute))
    (getC : Nat → List Nat) (links : List (Nat × Nat)) (Clist : List (List Nat)) (wits : List StepWit) : Bool :=
  connGoC isBad1 isBad2 b3r getC Clist.length links Clist wits

structure ConnMeta where
  Fa : List Nat
  Fb : List Nat
  Fother : List Nat
  r : Nat
  deriving Inhabited

def connMetas : List ConnMeta := [
  { Fa := [], Fb := [10, 20], Fother := [1, 2, 6, 14, 15, 18, 19], r := 6 },
  { Fa := [], Fb := [10, 20], Fother := [1, 2, 6, 14, 18, 19], r := 6 },
  { Fa := [], Fb := [10, 14, 20], Fother := [1, 2, 6, 18, 19], r := 6 },
  { Fa := [], Fb := [14], Fother := [1, 2, 6, 10, 18, 19, 20], r := 6 },
  { Fa := [], Fb := [4, 8, 14], Fother := [1, 9, 10, 18, 20], r := 6 },
  { Fa := [1, 9, 10, 18, 20], Fb := [4, 8], Fother := [14], r := 6 },
  { Fa := [], Fb := [4, 8], Fother := [1, 9, 10, 14, 18, 20], r := 6 },
  { Fa := [], Fb := [14], Fother := [1, 4, 8, 9, 10, 18, 20], r := 6 },
  { Fa := [1, 9, 10, 18, 20], Fb := [6, 8, 14, 16], Fother := [], r := 6 },
  { Fa := [], Fb := [6, 8, 14, 16], Fother := [1, 9, 10, 18, 20], r := 6 },
  { Fa := [], Fb := [8, 16], Fother := [1, 9, 10, 14, 18, 20], r := 6 },
  { Fa := [], Fb := [8, 14, 16], Fother := [1, 9, 10, 18, 20], r := 6 },
  { Fa := [1, 9, 10, 18, 20], Fb := [8, 16], Fother := [14], r := 8 },
  { Fa := [8, 16], Fb := [14], Fother := [1, 9, 10, 18, 20], r := 6 },
  { Fa := [], Fb := [14], Fother := [1, 8, 9, 10, 16, 18, 20], r := 6 },
  { Fa := [], Fb := [2, 4, 10, 16], Fother := [1, 12, 14, 15], r := 6 },
  { Fa := [], Fb := [1, 12, 14, 15], Fother := [2, 4, 10, 16], r := 6 },
  { Fa := [2, 4], Fb := [10, 16], Fother := [1, 12, 14, 15], r := 6 },
  { Fa := [], Fb := [2, 4], Fother := [1, 10, 12, 14, 15, 16], r := 6 },
  { Fa := [], Fb := [10, 16], Fother := [1, 2, 4, 12, 14, 15], r := 6 },
  { Fa := [], Fb := [2, 4, 14], Fother := [1, 10, 12, 15, 16], r := 6 },
  { Fa := [2, 4], Fb := [14], Fother := [1, 10, 12, 15, 16], r := 6 },
  { Fa := [], Fb := [1, 10, 12, 15, 16], Fother := [2, 4, 14], r := 7 },
  { Fa := [], Fb := [14], Fother := [1, 2, 4, 10, 12, 15, 16], r := 6 },
  { Fa := [], Fb := [12, 14, 18], Fother := [2, 4, 10, 16], r := 7 },
  { Fa := [], Fb := [2, 4, 10, 16], Fother := [12, 14, 18], r := 6 },
  { Fa := [2, 4, 10, 16], Fb := [12, 18], Fother := [14], r := 6 },
  { Fa := [2, 4, 10, 16], Fb := [14], Fother := [12, 18], r := 6 },
  { Fa := [], Fb := [12, 18], Fother := [2, 4, 10, 14, 16], r := 7 },
  { Fa := [], Fb := [14], Fother := [2, 4, 10, 12, 16, 18], r := 6 },
  { Fa := [], Fb := [10, 14, 16], Fother := [2, 4, 12, 18], r := 6 },
  { Fa := [2, 4, 12, 18], Fb := [10, 16], Fother := [14], r := 6 },
  { Fa := [], Fb := [10, 16], Fother := [2, 4, 12, 14, 18], r := 6 },
  { Fa := [], Fb := [2, 4, 14], Fother := [10, 12, 16, 18], r := 6 },
  { Fa := [2, 4], Fb := [10, 12, 16, 18], Fother := [14], r := 6 },
  { Fa := [], Fb := [2, 4], Fother := [10, 12, 14, 16, 18], r := 6 },
  { Fa := [2, 4, 14], Fb := [10, 16], Fother := [12, 18], r := 6 },
  { Fa := [2, 4, 14], Fb := [12, 18], Fother := [10, 16], r := 6 },
  { Fa := [10, 16], Fb := [12, 18], Fother := [2, 4, 14], r := 6 },
  { Fa := [2, 4], Fb := [10, 14, 16], Fother := [12, 18], r := 6 },
  { Fa := [2, 4], Fb := [12, 18], Fother := [10, 14, 16], r := 6 },
  { Fa := [10, 14, 16], Fb := [12, 18], Fother := [2, 4], r := 6 },
  { Fa := [2, 4], Fb := [10, 16], Fother := [12, 14, 18], r := 6 },
  { Fa := [10, 16], Fb := [12, 14, 18], Fother := [2, 4], r := 6 },
  { Fa := [10, 16], Fb := [14], Fother := [2, 4, 12, 18], r := 6 },
  { Fa := [], Fb := [12, 14, 15], Fother := [2, 4, 10, 16], r := 6 },
  { Fa := [2, 4, 10, 16], Fb := [14], Fother := [12, 15], r := 6 },
  { Fa := [12, 15], Fb := [14], Fother := [2, 4, 10, 16], r := 6 },
  { Fa := [], Fb := [12, 15], Fother := [2, 4, 10, 14, 16], r := 6 },
  { Fa := [], Fb := [14], Fother := [2, 4, 10, 12, 15, 16], r := 6 },
  { Fa := [], Fb := [10, 14, 16], Fother := [2, 4, 12, 15], r := 6 },
  { Fa := [2, 4, 12, 15], Fb := [10, 16], Fother := [14], r := 6 },
  { Fa := [], Fb := [10, 16], Fother := [2, 4, 12, 14, 15], r := 6 },
  { Fa := [], Fb := [2, 4, 14], Fother := [10, 12, 15, 16], r := 6 },
  { Fa := [2, 4], Fb := [10, 12, 15, 16], Fother := [14], r := 6 },
  { Fa := [], Fb := [2, 4], Fother := [10, 12, 14, 15, 16], r := 6 },
  { Fa := [2, 4, 14], Fb := [10, 16], Fother := [12, 15], r := 6 },
  { Fa := [2, 4], Fb := [10, 14, 16], Fother := [12, 15], r := 6 },
  { Fa := [2, 4], Fb := [10, 16], Fother := [12, 14, 15], r := 6 },
  { Fa := [2, 4], Fb := [14], Fother := [10, 12, 15, 16], r := 6 },
  { Fa := [10, 16], Fb := [14], Fother := [2, 4, 12, 15], r := 6 },
]

-- ConnPair 0: r=6, |C|=3, |wits|=7
private def cp0_b1 : Nat → Bool | 1 | 2 | 6 | 14 | 15 | 18 | 19 => true | _ => false
private def cp0_b2 (_ _ : Nat) : Bool := false
private def cp0_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 20]
  | 2 => [0, 10, 20, 30]
  | _ => []
private def cp0_C : List (List Nat) := [[0], [0, 10, 20], [0, 10, 20, 30]]
private def cp0_links : List (Nat × Nat) := [(10, 20), (10, 32), (22, 32)]
private def cp0_b1r : List (Nat × Refute) := []
private def cp0_b2r : List (Nat × Nat × Refute) := []
private def cp0_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp0_wits : List StepWit := [.ok 1 0 false, .ok 1 10 true, .ok 1 0 true, .ok 2 20 true, .ok 2 0 false, .ok 2 20 true, .ok 2 0 false]

-- ConnPair 1: r=6, |C|=3, |wits|=7
private def cp1_b1 : Nat → Bool | 1 | 2 | 6 | 14 | 18 | 19 => true | _ => false
private def cp1_b2 (_ _ : Nat) : Bool := false
private def cp1_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 20]
  | 2 => [0, 10, 20, 30]
  | _ => []
private def cp1_C : List (List Nat) := [[0], [0, 10, 20], [0, 10, 20, 30]]
private def cp1_links : List (Nat × Nat) := [(10, 20), (10, 32), (22, 32)]
private def cp1_b1r : List (Nat × Refute) := []
private def cp1_b2r : List (Nat × Nat × Refute) := []
private def cp1_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp1_wits : List StepWit := [.ok 1 0 false, .ok 1 10 true, .ok 1 0 true, .ok 2 20 true, .ok 2 0 false, .ok 2 20 true, .ok 2 0 false]

-- ConnPair 2: r=6, |C|=4, |wits|=8
private def cp2_b1 : Nat → Bool | 1 | 2 | 6 | 18 | 19 => true | _ => false
private def cp2_b2 (_ _ : Nat) : Bool := false
private def cp2_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 20]
  | 2 => [0, 14, 28]
  | 3 => [0, 10, 20, 30]
  | _ => []
private def cp2_C : List (List Nat) := [[0], [0, 10, 20], [0, 14, 28], [0, 10, 20, 30]]
private def cp2_links : List (Nat × Nat) := [(10, 20), (10, 32), (14, 28), (22, 32)]
private def cp2_b1r : List (Nat × Refute) := []
private def cp2_b2r : List (Nat × Nat × Refute) := []
private def cp2_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp2_wits : List StepWit := [.ok 1 0 false, .ok 1 10 true, .ok 2 0 false, .ok 1 0 true, .ok 3 20 true, .ok 3 0 false, .ok 3 20 true, .ok 3 0 false]

-- ConnPair 3: r=6, |C|=2, |wits|=1
private def cp3_b1 : Nat → Bool | 1 | 2 | 6 | 10 | 18 | 19 | 20 => true | _ => false
private def cp3_b2 (_ _ : Nat) : Bool := false
private def cp3_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 14, 28]
  | _ => []
private def cp3_C : List (List Nat) := [[0], [0, 14, 28]]
private def cp3_links : List (Nat × Nat) := [(14, 28)]
private def cp3_b1r : List (Nat × Refute) := []
private def cp3_b2r : List (Nat × Nat × Refute) := []
private def cp3_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp3_wits : List StepWit := [.ok 1 0 false]

-- ConnPair 4: r=6, |C|=5, |wits|=14
private def cp4_b1 : Nat → Bool | 1 | 9 | 10 | 18 | 20 => true | _ => false
private def cp4_b2 (_ _ : Nat) : Bool := false
private def cp4_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 4, 8]
  | 2 => [0, 14, 28]
  | 3 => [0, 4, 8, 12]
  | 4 => [0, 4, 8, 12, 16]
  | _ => []
private def cp4_C : List (List Nat) := [[0], [0, 4, 8], [0, 14, 28], [0, 4, 8, 12], [0, 4, 8, 12, 16]]
private def cp4_links : List (Nat × Nat) := [(4, 8), (4, 38), (14, 28), (34, 38)]
private def cp4_b1r : List (Nat × Refute) := []
private def cp4_b2r : List (Nat × Nat × Refute) := []
private def cp4_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp4_wits : List StepWit := [.ok 1 0 false, .ok 1 4 true, .ok 2 0 false, .ok 1 0 true, .ok 3 8 true, .ok 4 8 true, .ok 3 0 false, .ok 3 8 true, .ok 4 0 false, .ok 3 0 false, .ok 4 12 true, .ok 4 12 true, .ok 4 0 false, .ok 4 0 false]

-- ConnPair 5: r=6, |C|=15, |wits|=71
private def cp5_b1 : Nat → Bool | 2 | 12 | 14 | 16 | 17 | 19 => true | _ => false
private def cp5_b2 (a b : Nat) : Bool :=
  match a with
  | 5 => b == 13
  | 13 => b == 5
  | _ => false
private def cp5_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1, 10]
  | 2 => [0, 9, 18]
  | 3 => [0, 10, 20]
  | 4 => [0, 4, 8]
  | 5 => [0, 1, 9, 10]
  | 6 => [0, 1, 10, 32]
  | 7 => [0, 1, 10, 11]
  | 8 => [0, 1, 9, 33]
  | 9 => [0, 1, 10, 11, 21]
  | 10 => [0, 1, 5, 9, 10]
  | 11 => [0, 9, 18, 27]
  | 12 => [0, 6, 15, 24, 33]
  | 13 => [0, 1, 10, 11, 21, 32]
  | 14 => [0, 3, 9, 18, 27, 36]
  | _ => []
private def cp5_C : List (List Nat) := [[0], [0, 1, 10], [0, 9, 18], [0, 10, 20], [0, 4, 8], [0, 1, 9, 10], [0, 1, 10, 32], [0, 1, 10, 11], [0, 1, 9, 33], [0, 1, 10, 11, 21], [0, 1, 5, 9, 10], [0, 9, 18, 27], [0, 6, 15, 24, 33], [0, 1, 10, 11, 21, 32], [0, 3, 9, 18, 27, 36]]
private def cp5_links : List (Nat × Nat) := [(1, 10), (1, 33), (9, 10), (9, 18), (9, 33), (9, 41), (10, 20), (10, 32), (22, 32), (24, 33), (32, 33), (32, 41), (4, 8), (4, 38), (34, 38)]
private def cp5_b1r : List (Nat × Refute) := [(2, (.split 2 (.doneA 2 1 1) (.doneB 2 2 4))), (12, (.split 12 (.doneA 12 12 18) (.doneB 12 4 8))), (16, (.split 16 (.doneA 16 16 10) (.doneB 16 8 8))), (17, (.split 17 (.doneA 17 1 18) (.doneB 17 17 8))), (19, (.split 19 (.doneA 19 1 18) (.doneB 19 19 4)))]
private def cp5_b2r : List (Nat × Nat × Refute) := [(5, 13, (.forceB 5 5 10 (.split 13 (.doneA 13 9 20) (.doneB 13 5 8))))]
private def cp5_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp5_wits : List StepWit := [.ok 1 0 false, .ok 1 1 true, .ok 1 10 true, .ok 2 0 false, .ok 2 9 true, .ok 1 41 false, .ok 3 0 false, .ok 3 10 true, .ok 3 0 true, .ok 2 0 true, .ok 1 32 false, .ok 1 0 true, .ok 4 0 false, .ok 4 4 true, .ok 4 0 true, .ok 5 0 false, .ok 6 0 false, .ok 7 0 false, .ok 8 1 true, .ok 9 0 false, .ok 10 0 false, .b2 0 5 10 39, .ok 7 0 false, .ok 6 0 false, .ok 8 1 true, .ok 5 0 false, .ok 8 9 false, .ok 11 18 true, .ok 12 18 false, .ok 8 9 false, .ok 11 0 false, .ok 8 9 true, .ok 11 18 true, .b2 0 5 0 13, .ok 12 0 true, .ok 11 0 false, .ok 8 9 true, .ok 6 10 true, .ok 9 41 false, .ok 6 10 false, .ok 6 10 true, .ok 9 21 true, .ok 6 10 false, .ok 10 9 true, .b2 0 5 8 37, .b2 0 13 0 37, .b2 0 13 3 8, .ok 10 9 true, .ok 10 0 false, .ok 10 0 false, .ok 9 11 true, .ok 13 0 false, .b2 0 5 10 39, .ok 9 11 true, .ok 9 11 true, .ok 9 0 false, .ok 9 11 true, .ok 9 0 false, .b2 1 38 4 33, .ok 13 0 false, .ok 13 0 false, .ok 12 27 false, .ok 14 24 false, .ok 12 27 false, .ok 12 0 true, .ok 14 0 false, .ok 12 0 true, .ok 14 6 false, .ok 14 0 true, .ok 14 0 true, .ok 14 6 false]

-- ConnPair 6: r=6, |C|=4, |wits|=13
private def cp6_b1 : Nat → Bool | 1 | 9 | 10 | 14 | 18 | 20 => true | _ => false
private def cp6_b2 (_ _ : Nat) : Bool := false
private def cp6_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 4, 8]
  | 2 => [0, 4, 8, 12]
  | 3 => [0, 4, 8, 12, 16]
  | _ => []
private def cp6_C : List (List Nat) := [[0], [0, 4, 8], [0, 4, 8, 12], [0, 4, 8, 12, 16]]
private def cp6_links : List (Nat × Nat) := [(4, 8), (4, 38), (34, 38)]
private def cp6_b1r : List (Nat × Refute) := []
private def cp6_b2r : List (Nat × Nat × Refute) := []
private def cp6_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp6_wits : List StepWit := [.ok 1 0 false, .ok 1 4 true, .ok 1 0 true, .ok 2 8 true, .ok 3 8 true, .ok 2 0 false, .ok 2 8 true, .ok 3 0 false, .ok 2 0 false, .ok 3 12 true, .ok 3 12 true, .ok 3 0 false, .ok 3 0 false]

-- ConnPair 7: r=6, |C|=2, |wits|=1
private def cp7_b1 : Nat → Bool | 1 | 4 | 8 | 9 | 10 | 18 | 20 => true | _ => false
private def cp7_b2 (_ _ : Nat) : Bool := false
private def cp7_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 14, 28]
  | _ => []
private def cp7_C : List (List Nat) := [[0], [0, 14, 28]]
private def cp7_links : List (Nat × Nat) := [(14, 28)]
private def cp7_b1r : List (Nat × Refute) := []
private def cp7_b2r : List (Nat × Nat × Refute) := []
private def cp7_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp7_wits : List StepWit := [.ok 1 0 false]

-- ConnPair 8: r=6, |C|=39, |wits|=559
private def cp8_b1 : Nat → Bool | 2 | 4 | 12 | 13 | 17 => true | _ => false
private def cp8_b2 (a b : Nat) : Bool :=
  match a with
  | 3 => b == 7
  | 5 => b == 11 || b == 19
  | 7 => b == 3
  | 11 => b == 5 || b == 19
  | 15 => b == 19
  | 19 => b == 5 || b == 11 || b == 15
  | _ => false
private def cp8_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1, 10]
  | 2 => [0, 9, 18]
  | 3 => [0, 10, 20]
  | 4 => [0, 6, 14]
  | 5 => [0, 8, 16]
  | 6 => [0, 14, 28]
  | 7 => [0, 1, 10, 33]
  | 8 => [0, 1, 9, 10]
  | 9 => [0, 1, 9, 10, 19]
  | 10 => [0, 1, 10, 20]
  | 11 => [0, 1, 10, 32]
  | 12 => [0, 1, 10, 19, 33]
  | 13 => [0, 1, 9, 15, 33]
  | 14 => [0, 1, 7, 15, 33]
  | 15 => [0, 1, 10, 11]
  | 16 => [0, 1, 10, 19]
  | 17 => [0, 1, 9, 33]
  | 18 => [0, 1, 10, 11, 21]
  | 19 => [0, 1, 6, 33, 34]
  | 20 => [0, 1, 10, 19, 20]
  | 21 => [0, 9, 18, 27]
  | 22 => [0, 1, 9, 23, 33]
  | 23 => [0, 6, 15, 24, 33]
  | 24 => [0, 6, 14, 22, 32]
  | 25 => [0, 6, 14, 24, 34]
  | 26 => [0, 6, 14, 34]
  | 27 => [0, 6, 14, 28]
  | 28 => [0, 6, 14, 20, 28]
  | 29 => [0, 6, 14, 20]
  | 30 => [0, 6, 14, 22]
  | 31 => [0, 6, 14, 22, 28]
  | 32 => [0, 8, 16, 24]
  | 33 => [0, 8, 16, 24, 32]
  | 34 => [0, 1, 9, 10, 19, 33]
  | 35 => [0, 1, 10, 11, 21, 32]
  | 36 => [0, 1, 6, 28, 33, 34]
  | 37 => [0, 3, 9, 18, 27, 36]
  | 38 => [0, 6, 14, 20, 28, 34]
  | _ => []
private def cp8_C : List (List Nat) := [[0], [0, 1, 10], [0, 9, 18], [0, 10, 20], [0, 6, 14], [0, 8, 16], [0, 14, 28], [0, 1, 10, 33], [0, 1, 9, 10], [0, 1, 9, 10, 19], [0, 1, 10, 20], [0, 1, 10, 32], [0, 1, 10, 19, 33], [0, 1, 9, 15, 33], [0, 1, 7, 15, 33], [0, 1, 10, 11], [0, 1, 10, 19], [0, 1, 9, 33], [0, 1, 10, 11, 21], [0, 1, 6, 33, 34], [0, 1, 10, 19, 20], [0, 9, 18, 27], [0, 1, 9, 23, 33], [0, 6, 15, 24, 33], [0, 6, 14, 22, 32], [0, 6, 14, 24, 34], [0, 6, 14, 34], [0, 6, 14, 28], [0, 6, 14, 20, 28], [0, 6, 14, 20], [0, 6, 14, 22], [0, 6, 14, 22, 28], [0, 8, 16, 24], [0, 8, 16, 24, 32], [0, 1, 9, 10, 19, 33], [0, 1, 10, 11, 21, 32], [0, 1, 6, 28, 33, 34], [0, 3, 9, 18, 27, 36], [0, 6, 14, 20, 28, 34]]
private def cp8_links : List (Nat × Nat) := [(1, 10), (1, 33), (9, 10), (9, 18), (9, 33), (9, 41), (10, 20), (10, 32), (22, 32), (24, 33), (32, 33), (32, 41), (6, 14), (6, 34), (8, 14), (8, 16), (8, 34), (8, 36), (14, 28), (26, 34), (28, 34), (28, 36)]
private def cp8_b1r : List (Nat × Refute) := [(2, (.split 2 (.doneA 2 1 1) (.doneB 2 6 8))), (4, (.split 4 (.doneA 4 18 20) (.doneB 4 4 8))), (12, (.split 12 (.doneA 12 12 18) (.doneB 12 6 6))), (13, (.split 13 (.doneA 13 9 20) (.doneB 13 13 16))), (17, (.split 17 (.doneA 17 1 18) (.doneB 17 17 8)))]
private def cp8_b2r : List (Nat × Nat × Refute) := [(3, 7, (.forceA 3 3 6 (.split 7 (.doneA 7 3 10) (.doneB 7 7 14)))), (5, 11, (.forceB 5 5 10 (.split 11 (.doneA 11 11 20) (.doneB 11 5 6)))), (5, 19, (.forceB 5 5 10 (.split 19 (.doneA 19 1 18) (.doneB 19 5 14)))), (11, 19, (.forceB 11 11 20 (.split 19 (.doneA 19 1 18) (.doneB 19 8 11)))), (15, 19, (.forceB 15 9 18 (.split 19 (.doneA 19 1 18) (.doneB 19 8 15))))]
private def cp8_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp8_wits : List StepWit := [.ok 1 0 false, .ok 1 1 true, .ok 1 10 true, .ok 2 0 false, .ok 2 9 true, .ok 1 41 false, .ok 3 0 false, .ok 3 10 true, .ok 3 0 true, .ok 2 0 true, .ok 1 32 false, .ok 1 0 true, .ok 4 0 false, .ok 4 6 true, .ok 4 14 true, .ok 5 0 false, .ok 5 8 true, .ok 4 36 false, .ok 6 0 false, .ok 5 0 true, .ok 4 28 false, .ok 4 0 true, .ok 7 0 false, .ok 8 0 false, .ok 9 10 true, .ok 10 0 false, .ok 11 0 false, .ok 12 1 true, .b2 1 32 10 33, .ok 13 1 true, .ok 14 1 true, .ok 15 0 false, .ok 16 0 false, .ok 17 1 true, .ok 18 0 false, .b2 0 11 10 33, .ok 9 33 false, .ok 7 0 false, .b2 0 7 7 10, .ok 19 9 false, .ok 19 1 true, .b2 0 11 1 20, .ok 15 0 false, .ok 20 0 false, .b2 0 19 1 28, .ok 16 0 false, .ok 9 0 false, .ok 10 0 false, .ok 11 0 false, .ok 17 1 true, .ok 8 0 false, .b2 1 16 1 24, .ok 17 9 false, .ok 21 18 true, .ok 16 41 false, .ok 22 9 false, .ok 23 18 false, .b2 9 32 18 33, .ok 12 41 false, .ok 13 9 true, .b2 9 28 9 36, .ok 9 19 true, .ok 17 9 false, .ok 16 19 true, .ok 21 0 false, .ok 17 9 true, .ok 20 19 true, .ok 21 18 true, .ok 16 41 false, .ok 9 41 false, .b2 0 15 0 23, .b2 0 23 0 37, .b2 0 37 18 37, .ok 12 19 true, .ok 16 19 true, .b2 0 27 9 28, .ok 23 0 true, .ok 21 0 false, .ok 22 9 true, .ok 17 9 true, .b2 9 24 9 32, .ok 13 9 false, .ok 10 0 false, .ok 11 10 true, .ok 18 41 false, .ok 24 20 false, .ok 25 28 false, .ok 24 0 true, .ok 11 10 false, .b2 0 11 1 20, .ok 10 20 true, .ok 22 19 false, .ok 20 0 false, .b2 0 19 9 20, .ok 22 1 true, .ok 10 0 false, .ok 11 10 true, .ok 18 21 true, .ok 11 10 false, .ok 10 20 true, .ok 24 20 false, .ok 25 28 false, .ok 24 0 true, .b2 6 33 14 33, .b2 6 9 6 41, .ok 24 0 false, .b2 6 33 14 33, .b2 6 33 14 33, .ok 14 41 false, .ok 26 0 false, .ok 27 0 false, .ok 28 28 false, .ok 13 15 true, .ok 19 6 true, .ok 29 0 false, .ok 30 0 false, .ok 28 20 true, .ok 26 0 false, .ok 13 15 true, .ok 19 6 true, .ok 25 0 false, .ok 28 0 false, .ok 29 0 false, .ok 31 0 false, .ok 30 0 false, .ok 27 0 false, .ok 24 22 true, .ok 32 16 true, .ok 30 36 false, .ok 33 16 true, .ok 30 22 true, .ok 32 0 false, .ok 31 22 true, .ok 32 16 true, .ok 30 36 false, .ok 24 36 false, .ok 30 22 true, .ok 33 0 false, .ok 32 0 false, .b2 9 14 9 28, .ok 27 0 false, .ok 28 28 false, .ok 27 14 true, .ok 31 14 true, .ok 28 14 true, .ok 27 28 false, .ok 27 0 true, .b2 0 5 0 23, .ok 27 14 false, .ok 28 0 false, .ok 27 28 true, .ok 31 0 false, .ok 28 28 true, .ok 27 0 false, .ok 27 14 true, .b2 0 19 0 37, .ok 27 28 false, .ok 28 14 false, .ok 27 0 true, .ok 31 0 true, .ok 28 0 true, .ok 27 14 false, .ok 27 28 true, .ok 9 10 true, .ok 9 10 true, .b2 1 32 10 33, .ok 12 1 true, .b2 1 32 10 33, .b2 1 28 10 33, .b2 1 28 10 33, .b2 0 11 10 33, .ok 12 0 false, .ok 9 33 false, .b2 0 11 10 33, .ok 9 33 false, .b2 0 7 7 10, .b2 0 15 10 33, .b2 0 11 10 33, .b2 0 19 1 28, .ok 12 0 false, .ok 34 0 false, .b2 1 32 10 33, .ok 9 33 false, .ok 9 10 true, .ok 9 33 false, .ok 34 1 true, .ok 9 10 true, .ok 12 1 true, .b2 1 32 10 33, .b2 0 11 10 33, .b2 0 15 1 24, .ok 9 10 true, .ok 9 10 true, .b2 1 20 9 20, .b2 1 32 9 32, .b2 1 24 9 24, .b2 1 32 9 32, .b2 1 28 9 28, .ok 9 0 false, .ok 9 10 true, .ok 19 9 false, .ok 19 1 true, .ok 9 0 false, .ok 9 10 true, .ok 19 9 false, .ok 19 1 true, .b2 0 19 9 20, .b2 0 19 1 28, .ok 9 0 false, .ok 9 0 false, .b2 1 20 9 20, .b2 1 32 9 32, .b2 1 16 1 24, .ok 34 0 false, .ok 34 0 false, .b2 0 19 9 20, .b2 0 19 9 24, .ok 34 0 false, .b2 0 19 0 37, .ok 34 0 false, .b2 0 19 0 37, .b2 0 19 9 20, .b2 0 19 1 28, .b2 0 19 9 20, .b2 0 19 1 16, .b2 0 19 9 20, .b2 0 19 0 37, .b2 0 19 1 28, .b2 1 20 9 20, .b2 1 20 1 28, .b2 1 20 1 28, .b2 0 11 1 20, .ok 20 0 false, .ok 22 1 true, .b2 0 11 1 20, .b2 0 15 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 20 0 false, .b2 0 19 1 28, .ok 20 0 false, .b2 0 19 9 20, .ok 22 1 true, .b2 1 20 9 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 20 0 false, .b2 1 20 1 28, .b2 1 20 1 28, .b2 1 32 10 33, .b2 1 32 9 32, .b2 1 32 9 32, .b2 1 24 1 32, .b2 1 32 10 33, .ok 18 11 true, .ok 35 0 false, .b2 0 11 10 33, .b2 1 32 10 33, .b2 0 37 1 32, .ok 18 11 true, .b2 1 32 9 32, .b2 1 16 1 24, .b2 1 32 10 33, .b2 1 16 1 24, .ok 34 0 false, .ok 34 0 false, .b2 0 19 19 24, .b2 0 19 1 28, .b2 0 11 0 19, .b2 0 19 19 34, .b2 0 11 0 19, .b2 0 19 19 34, .b2 0 11 0 19, .b2 0 19 1 28, .ok 34 0 false, .b2 0 19 19 34, .ok 34 0 false, .b2 0 19 1 28, .ok 34 0 false, .b2 0 19 19 34, .b2 0 19 19 24, .ok 34 0 false, .b2 0 19 19 24, .b2 0 11 0 19, .b2 0 15 10 33, .b2 0 15 10 33, .b2 0 15 1 24, .b2 0 15 10 33, .b2 0 15 0 23, .b2 0 15 10 33, .b2 0 15 0 23, .b2 0 15 1 24, .b2 0 15 1 24, .b2 0 15 0 23, .b2 0 15 1 24, .b2 0 15 0 23, .b2 0 15 1 24, .b2 0 15 0 23, .b2 0 7 7 10, .b2 0 15 15 34, .b2 0 7 7 10, .b2 0 7 7 10, .b2 0 15 0 23, .b2 0 15 15 34, .b2 0 15 0 23, .b2 0 15 0 23, .b2 0 15 15 34, .b2 0 15 0 23, .b2 0 11 10 33, .b2 0 11 1 20, .ok 18 11 true, .b2 0 11 10 33, .b2 0 11 0 19, .b2 0 11 11 34, .ok 18 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 1 20, .ok 18 11 true, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .ok 18 0 false, .b2 0 11 10 33, .ok 12 0 false, .ok 9 0 false, .ok 34 0 false, .ok 20 0 false, .b2 0 19 19 24, .b2 0 19 1 28, .b2 0 11 0 19, .b2 0 19 19 34, .b2 0 11 0 19, .b2 0 19 19 34, .ok 12 0 false, .b2 0 19 0 37, .b2 0 11 0 19, .b2 0 11 0 19, .ok 20 0 false, .b2 0 19 1 28, .ok 9 0 false, .ok 20 0 false, .b2 0 19 19 34, .ok 9 0 false, .b2 0 19 1 16, .ok 20 0 false, .b2 0 19 0 37, .b2 0 19 1 28, .ok 9 0 false, .ok 9 10 true, .ok 9 10 true, .b2 1 32 9 32, .b2 1 24 9 24, .b2 1 32 9 32, .b2 1 28 9 28, .ok 34 0 false, .ok 9 10 true, .ok 22 0 false, .ok 13 0 false, .ok 34 0 false, .ok 9 10 true, .b2 0 15 0 23, .ok 13 0 false, .b2 1 24 9 24, .b2 1 32 9 32, .ok 22 0 false, .b2 0 15 1 24, .b2 0 23 9 24, .b2 0 23 1 32, .b2 0 19 0 27, .b2 0 11 1 20, .ok 35 0 false, .b2 0 11 1 20, .b2 0 11 1 20, .ok 35 0 false, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 1 6 1 24, .ok 36 0 false, .b2 0 11 1 6, .b2 0 15 15 34, .b2 0 15 1 24, .b2 1 6 1 24, .b2 1 6 1 24, .b2 0 11 1 6, .b2 0 15 1 24, .b2 1 6 1 24, .ok 36 0 false, .b2 0 19 9 20, .b2 0 19 1 28, .b2 0 11 0 19, .b2 0 19 19 34, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 19 1 28, .b2 0 19 9 20, .b2 0 19 19 34, .b2 0 19 9 20, .b2 0 19 1 28, .b2 0 19 9 20, .b2 0 11 0 19, .b2 0 19 1 28, .ok 23 27 false, .b2 0 27 18 41, .ok 37 24 false, .b2 0 27 9 32, .b2 0 27 9 32, .b2 0 27 8 27, .b2 0 27 9 28, .b2 0 19 0 27, .b2 0 27 8 27, .b2 0 19 0 27, .ok 23 27 false, .b2 0 27 18 41, .b2 0 27 8 27, .b2 0 27 18 37, .b2 0 19 0 27, .b2 0 19 0 27, .b2 0 27 9 28, .ok 23 0 true, .b2 0 27 8 27, .b2 0 27 8 27, .b2 0 27 9 32, .b2 0 27 9 28, .b2 0 27 9 28, .b2 0 27 18 37, .ok 37 0 false, .ok 23 0 true, .b2 0 27 18 41, .b2 0 19 0 27, .b2 0 23 9 24, .b2 0 23 1 32, .b2 0 15 0 23, .b2 0 15 0 23, .b2 0 15 0 23, .b2 0 23 9 24, .b2 0 23 1 32, .b2 0 15 0 23, .b2 0 23 9 24, .b2 0 23 1 32, .b2 0 15 0 23, .b2 0 23 9 24, .b2 0 23 1 32, .b2 0 15 1 24, .ok 37 6 false, .b2 0 15 14 33, .b2 0 15 15 34, .ok 37 0 true, .b2 0 5 5 24, .b2 0 15 14 33, .b2 0 15 15 34, .b2 0 15 14 33, .ok 37 0 true, .b2 0 5 5 24, .b2 0 5 5 24, .b2 0 15 1 24, .b2 0 15 15 34, .b2 0 15 14 33, .b2 0 15 14 33, .b2 0 15 1 24, .b2 0 15 15 34, .b2 0 15 1 24, .ok 37 6 false, .b2 0 5 5 24, .b2 6 33 14 33, .b2 14 41 22 41, .b2 6 33 14 33, .b2 14 41 22 41, .b2 6 33 14 33, .b2 0 15 15 34, .b2 0 15 15 34, .b2 6 33 14 33, .b2 6 33 14 33, .b2 0 15 14 33, .b2 0 15 15 34, .b2 0 15 15 34, .b2 6 33 14 33, .b2 6 33 14 33, .ok 28 28 false, .ok 28 28 false, .b2 0 15 15 34, .ok 28 20 true, .ok 28 20 true, .b2 0 15 15 34, .ok 25 0 false, .ok 38 0 false, .ok 28 20 true, .ok 28 28 false, .ok 25 0 false, .b2 6 33 14 33, .ok 28 28 false, .ok 28 20 true, .ok 38 0 false, .b2 6 33 9 28, .ok 28 28 false, .ok 28 28 false, .ok 28 0 false, .ok 31 0 false, .ok 38 0 false, .ok 28 28 false, .ok 28 0 false, .ok 28 0 false, .ok 31 0 false, .ok 31 0 false, .ok 28 28 false, .ok 38 0 false, .ok 28 0 false, .ok 31 0 false, .ok 38 0 false, .ok 38 0 false, .ok 38 0 false, .ok 38 0 false, .ok 38 0 false, .ok 38 0 false, .ok 38 0 false, .ok 38 0 false, .b2 6 9 6 41, .ok 28 20 true, .ok 28 0 false, .ok 38 0 false, .ok 36 6 true, .ok 28 20 true, .ok 28 20 true, .ok 36 6 true, .ok 28 0 false, .ok 28 0 false, .b2 0 11 6 11, .ok 38 0 false, .ok 28 0 false, .ok 28 20 true, .ok 24 0 false, .b2 6 33 14 33, .b2 14 41 22 41, .ok 31 0 false, .ok 31 0 false, .ok 31 0 false, .ok 24 0 false, .ok 31 0 false, .ok 33 24 true, .ok 33 24 true, .ok 33 0 false, .ok 33 0 false, .b2 0 19 9 24, .b2 0 19 1 28, .b2 0 19 1 28, .b2 0 19 9 24, .b2 0 27 8 27, .b2 0 27 18 37, .b2 0 27 8 27, .b2 0 27 18 37, .b2 0 27 8 27, .b2 0 27 18 37, .b2 0 27 18 37, .b2 0 27 8 27]

-- ConnPair 9: r=6, |C|=7, |wits|=21
private def cp9_b1 : Nat → Bool | 1 | 9 | 10 | 18 | 20 => true | _ => false
private def cp9_b2 (_ _ : Nat) : Bool := false
private def cp9_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 6, 14]
  | 2 => [0, 8, 16]
  | 3 => [0, 14, 28]
  | 4 => [0, 2, 8, 36]
  | 5 => [0, 2, 8, 14, 16]
  | 6 => [0, 2, 8, 16]
  | _ => []
private def cp9_C : List (List Nat) := [[0], [0, 6, 14], [0, 8, 16], [0, 14, 28], [0, 2, 8, 36], [0, 2, 8, 14, 16], [0, 2, 8, 16]]
private def cp9_links : List (Nat × Nat) := [(6, 14), (6, 34), (8, 14), (8, 16), (8, 34), (8, 36), (14, 28), (26, 34), (28, 34), (28, 36)]
private def cp9_b1r : List (Nat × Refute) := []
private def cp9_b2r : List (Nat × Nat × Refute) := []
private def cp9_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp9_wits : List StepWit := [.ok 1 0 false, .ok 1 6 true, .ok 1 14 true, .ok 2 0 false, .ok 2 8 true, .ok 1 36 false, .ok 3 0 false, .ok 2 0 true, .ok 1 28 false, .ok 1 0 true, .ok 4 6 false, .ok 5 14 true, .ok 6 40 false, .ok 6 40 false, .ok 4 6 false, .ok 6 16 true, .ok 6 16 true, .ok 6 0 false, .ok 6 0 false, .ok 5 0 false, .ok 5 0 false]

-- ConnPair 10: r=6, |C|=2, |wits|=3
private def cp10_b1 : Nat → Bool | 1 | 9 | 10 | 14 | 18 | 20 => true | _ => false
private def cp10_b2 (_ _ : Nat) : Bool := false
private def cp10_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 8, 16]
  | _ => []
private def cp10_C : List (List Nat) := [[0], [0, 8, 16]]
private def cp10_links : List (Nat × Nat) := [(8, 16), (8, 34), (26, 34)]
private def cp10_b1r : List (Nat × Refute) := []
private def cp10_b2r : List (Nat × Nat × Refute) := []
private def cp10_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp10_wits : List StepWit := [.ok 1 0 false, .ok 1 8 true, .ok 1 0 true]

-- ConnPair 11: r=6, |C|=3, |wits|=4
private def cp11_b1 : Nat → Bool | 1 | 9 | 10 | 18 | 20 => true | _ => false
private def cp11_b2 (_ _ : Nat) : Bool := false
private def cp11_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 8, 16]
  | 2 => [0, 14, 28]
  | _ => []
private def cp11_C : List (List Nat) := [[0], [0, 8, 16], [0, 14, 28]]
private def cp11_links : List (Nat × Nat) := [(8, 16), (8, 34), (14, 28), (26, 34)]
private def cp11_b1r : List (Nat × Refute) := []
private def cp11_b2r : List (Nat × Nat × Refute) := []
private def cp11_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp11_wits : List StepWit := [.ok 1 0 false, .ok 1 8 true, .ok 2 0 false, .ok 1 0 true]

-- ConnPair 12: r=8, |C|=66, |wits|=1535
private def cp12_b1 : Nat → Bool | 4 | 13 | 14 | 17 => true | _ => false
private def cp12_b2 (a b : Nat) : Bool :=
  match a with
  | 2 => b == 6
  | 5 => b == 11
  | 6 => b == 2 || b == 12
  | 11 => b == 5 || b == 15 || b == 19
  | 12 => b == 6 || b == 15
  | 15 => b == 11 || b == 12 || b == 19
  | 19 => b == 11 || b == 15
  | _ => false
private def cp12_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1, 10]
  | 2 => [0, 9, 18]
  | 3 => [0, 10, 20]
  | 4 => [0, 8, 16]
  | 5 => [0, 1, 10, 33]
  | 6 => [0, 1, 9, 10]
  | 7 => [0, 1, 9, 10, 19]
  | 8 => [0, 1, 2, 10, 11]
  | 9 => [0, 1, 10, 20]
  | 10 => [0, 1, 10, 32]
  | 11 => [0, 1, 10, 22, 32]
  | 12 => [0, 1, 2, 11, 33]
  | 13 => [0, 1, 8, 10, 34]
  | 14 => [0, 1, 2, 10, 34]
  | 15 => [0, 1, 10, 11]
  | 16 => [0, 1, 10, 19]
  | 17 => [0, 1, 9, 33]
  | 18 => [0, 1, 10, 11, 21]
  | 19 => [0, 1, 10, 19, 20]
  | 20 => [0, 9, 18, 27]
  | 21 => [0, 1, 9, 11, 33]
  | 22 => [0, 6, 15, 24, 33]
  | 23 => [0, 10, 20, 30]
  | 24 => [0, 2, 12, 22, 32]
  | 25 => [0, 2, 10, 18, 20]
  | 26 => [0, 8, 16, 24]
  | 27 => [0, 8, 16, 24, 32]
  | 28 => [0, 1, 2, 9, 10, 11]
  | 29 => [0, 1, 2, 10, 11, 32]
  | 30 => [0, 1, 2, 3, 10, 11, 12]
  | 31 => [0, 1, 2, 10, 11, 22, 32]
  | 32 => [0, 1, 2, 3, 11, 12, 33]
  | 33 => [0, 1, 2, 10, 11, 12]
  | 34 => [0, 1, 2, 10, 11, 12, 22]
  | 35 => [0, 1, 8, 10, 32, 34]
  | 36 => [0, 1, 2, 10, 12, 34]
  | 37 => [0, 1, 10, 11, 21, 32]
  | 38 => [0, 1, 2, 9, 11, 33]
  | 39 => [0, 1, 2, 11, 12, 33]
  | 40 => [0, 1, 10, 12, 22, 32]
  | 41 => [0, 1, 10, 22, 31, 32]
  | 42 => [0, 1, 2, 10, 12, 22, 34]
  | 43 => [0, 1, 10, 11, 21, 31]
  | 44 => [0, 1, 9, 11, 21, 33]
  | 45 => [0, 1, 10, 11, 21, 22, 32]
  | 46 => [0, 1, 3, 11, 12, 21, 33]
  | 47 => [0, 1, 10, 11, 21, 22, 31]
  | 48 => [0, 1, 2, 10, 12, 22, 32]
  | 49 => [0, 1, 10, 12, 21, 22, 32]
  | 50 => [0, 1, 2, 3, 10, 12, 34]
  | 51 => [0, 1, 2, 11, 12, 22, 33]
  | 52 => [0, 1, 2, 9, 11, 33, 35]
  | 53 => [0, 1, 2, 11, 12, 32, 33]
  | 54 => [0, 1, 2, 11, 12, 22, 32]
  | 55 => [0, 1, 2, 9, 11, 12, 33]
  | 56 => [0, 3, 9, 18, 27, 36]
  | 57 => [0, 1, 2, 10, 12, 32, 34]
  | 58 => [0, 1, 9, 11, 21, 31, 33]
  | 59 => [0, 2, 10, 12, 22, 32]
  | 60 => [0, 2, 10, 12, 20, 22, 32]
  | 61 => [0, 2, 10, 18, 26, 34]
  | 62 => [0, 1, 2, 10, 11, 12, 22, 32]
  | 63 => [0, 1, 2, 10, 12, 22, 32, 34]
  | 64 => [0, 1, 10, 11, 21, 22, 31, 32]
  | 65 => [0, 1, 2, 11, 12, 22, 32, 33]
  | _ => []
private def cp12_C : List (List Nat) := [[0], [0, 1, 10], [0, 9, 18], [0, 10, 20], [0, 8, 16], [0, 1, 10, 33], [0, 1, 9, 10], [0, 1, 9, 10, 19], [0, 1, 2, 10, 11], [0, 1, 10, 20], [0, 1, 10, 32], [0, 1, 10, 22, 32], [0, 1, 2, 11, 33], [0, 1, 8, 10, 34], [0, 1, 2, 10, 34], [0, 1, 10, 11], [0, 1, 10, 19], [0, 1, 9, 33], [0, 1, 10, 11, 21], [0, 1, 10, 19, 20], [0, 9, 18, 27], [0, 1, 9, 11, 33], [0, 6, 15, 24, 33], [0, 10, 20, 30], [0, 2, 12, 22, 32], [0, 2, 10, 18, 20], [0, 8, 16, 24], [0, 8, 16, 24, 32], [0, 1, 2, 9, 10, 11], [0, 1, 2, 10, 11, 32], [0, 1, 2, 3, 10, 11, 12], [0, 1, 2, 10, 11, 22, 32], [0, 1, 2, 3, 11, 12, 33], [0, 1, 2, 10, 11, 12], [0, 1, 2, 10, 11, 12, 22], [0, 1, 8, 10, 32, 34], [0, 1, 2, 10, 12, 34], [0, 1, 10, 11, 21, 32], [0, 1, 2, 9, 11, 33], [0, 1, 2, 11, 12, 33], [0, 1, 10, 12, 22, 32], [0, 1, 10, 22, 31, 32], [0, 1, 2, 10, 12, 22, 34], [0, 1, 10, 11, 21, 31], [0, 1, 9, 11, 21, 33], [0, 1, 10, 11, 21, 22, 32], [0, 1, 3, 11, 12, 21, 33], [0, 1, 10, 11, 21, 22, 31], [0, 1, 2, 10, 12, 22, 32], [0, 1, 10, 12, 21, 22, 32], [0, 1, 2, 3, 10, 12, 34], [0, 1, 2, 11, 12, 22, 33], [0, 1, 2, 9, 11, 33, 35], [0, 1, 2, 11, 12, 32, 33], [0, 1, 2, 11, 12, 22, 32], [0, 1, 2, 9, 11, 12, 33], [0, 3, 9, 18, 27, 36], [0, 1, 2, 10, 12, 32, 34], [0, 1, 9, 11, 21, 31, 33], [0, 2, 10, 12, 22, 32], [0, 2, 10, 12, 20, 22, 32], [0, 2, 10, 18, 26, 34], [0, 1, 2, 10, 11, 12, 22, 32], [0, 1, 2, 10, 12, 22, 32, 34], [0, 1, 10, 11, 21, 22, 31, 32], [0, 1, 2, 11, 12, 22, 32, 33]]
private def cp12_links : List (Nat × Nat) := [(1, 10), (1, 33), (9, 10), (9, 18), (9, 33), (9, 41), (10, 20), (10, 32), (22, 32), (24, 33), (32, 33), (32, 41), (8, 16), (8, 34), (26, 34)]
private def cp12_b1r : List (Nat × Refute) := [(4, (.split 4 (.doneA 4 18 20) (.doneB 4 4 8))), (13, (.split 13 (.doneA 13 9 20) (.doneB 13 13 16))), (17, (.split 17 (.doneA 17 1 18) (.doneB 17 17 8)))]
private def cp12_b2r : List (Nat × Nat × Refute) := [(2, 6, (.forceB 2 1 1 (.split 6 (.doneA 6 18 18) (.doneB 6 2 8)))), (5, 11, (.forceB 5 5 10 (.split 11 (.doneA 11 11 20) (.doneB 11 5 16)))), (6, 12, (.forceB 6 18 18 (.split 12 (.doneA 12 12 18) (.doneB 12 6 6)))), (11, 15, (.forceB 11 11 20 (.split 15 (.doneA 15 9 18) (.doneB 15 11 16)))), (11, 19, (.forceB 11 11 20 (.split 19 (.doneA 19 1 18) (.doneB 19 8 11)))), (12, 15, (.forceB 12 12 18 (.split 15 (.doneA 15 9 18) (.doneB 15 15 12)))), (15, 19, (.forceB 15 9 18 (.split 19 (.doneA 19 1 18) (.doneB 19 8 15))))]
private def cp12_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp12_wits : List StepWit := [.ok 1 0 false, .ok 1 1 true, .ok 1 10 true, .ok 2 0 false, .ok 2 9 true, .ok 1 41 false, .ok 3 0 false, .ok 3 10 true, .ok 3 0 true, .ok 2 0 true, .ok 1 32 false, .ok 1 0 true, .ok 4 0 false, .ok 4 8 true, .ok 4 0 true, .ok 5 0 false, .ok 6 0 false, .ok 7 10 true, .ok 8 41 false, .ok 9 0 false, .ok 10 0 false, .ok 11 0 false, .b2 1 32 10 33, .ok 12 1 true, .b2 8 10 10 16, .ok 13 0 false, .ok 8 0 false, .ok 14 0 false, .ok 15 0 false, .ok 16 0 false, .ok 17 1 true, .ok 18 0 false, .b2 0 11 10 33, .ok 7 33 false, .ok 5 0 false, .b2 0 11 1 20, .ok 15 0 false, .ok 19 0 false, .ok 16 0 false, .ok 7 0 false, .ok 9 0 false, .ok 10 0 false, .ok 17 1 true, .ok 6 0 false, .b2 0 2 0 36, .ok 17 9 false, .ok 20 18 true, .ok 16 41 false, .ok 21 9 false, .ok 22 18 false, .ok 13 8 false, .ok 7 19 true, .ok 17 9 false, .ok 16 19 true, .ok 20 0 false, .ok 17 9 true, .ok 19 19 true, .ok 20 18 true, .ok 16 41 false, .ok 7 41 false, .ok 16 19 true, .ok 22 0 true, .ok 20 0 false, .ok 21 9 true, .ok 17 9 true, .ok 13 10 true, .ok 9 0 false, .ok 10 10 true, .ok 21 9 false, .ok 18 41 false, .ok 23 20 true, .ok 24 20 false, .ok 11 0 true, .ok 10 10 false, .b2 0 11 1 20, .ok 9 20 true, .ok 19 0 false, .b2 0 19 9 20, .ok 23 0 false, .ok 23 20 true, .ok 9 0 false, .ok 10 10 true, .b2 18 20 20 26, .ok 25 0 false, .b2 0 2 0 36, .ok 11 20 false, .ok 18 21 true, .ok 24 0 true, .ok 23 0 false, .ok 21 11 true, .ok 10 10 false, .ok 9 20 true, .b2 8 10 10 16, .b2 8 10 10 16, .ok 13 8 false, .b2 8 10 10 16, .ok 26 16 true, .ok 27 16 true, .ok 13 8 false, .ok 25 18 true, .ok 13 8 true, .ok 26 0 false, .ok 26 16 true, .b2 0 6 6 8, .ok 13 8 true, .b2 0 6 6 8, .b2 0 6 6 8, .ok 27 0 false, .ok 26 0 false, .ok 7 10 true, .ok 7 10 true, .b2 10 33 10 41, .b2 1 32 10 33, .b2 1 32 10 33, .b2 1 32 10 33, .b2 1 32 10 33, .b2 0 11 10 33, .b2 2 33 10 33, .b2 0 11 10 33, .ok 7 33 false, .b2 0 11 10 33, .b2 0 11 10 33, .ok 7 33 false, .b2 0 11 10 33, .b2 1 32 10 33, .ok 7 33 false, .ok 7 10 true, .b2 0 2 0 36, .ok 7 33 false, .ok 7 10 true, .b2 1 32 10 33, .b2 0 11 10 33, .b2 1 7 1 41, .ok 7 10 true, .ok 7 10 true, .ok 8 41 false, .b2 1 20 9 20, .b2 1 32 9 32, .b2 1 32 9 32, .b2 1 32 9 32, .b2 8 10 10 16, .ok 28 0 false, .ok 8 11 true, .ok 7 0 false, .ok 29 11 true, .b2 0 11 10 33, .ok 7 10 true, .ok 7 0 false, .b2 0 19 10 41, .ok 29 41 false, .ok 7 10 true, .ok 8 41 false, .ok 28 10 true, .b2 0 11 1 20, .ok 8 11 true, .b2 0 19 9 20, .ok 7 0 false, .ok 7 0 false, .b2 1 20 9 20, .b2 1 32 9 32, .b2 0 2 0 36, .b2 0 19 10 41, .b2 0 19 9 20, .b2 0 19 1 16, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 19 10 41, .b2 0 19 0 31, .b2 0 19 10 41, .b2 0 19 8 19, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 19 9 20, .b2 0 19 9 20, .b2 0 19 9 20, .b2 0 19 10 41, .b2 0 11 0 19, .b2 0 11 10 33, .ok 28 0 false, .b2 0 11 10 33, .ok 30 41 false, .b2 0 11 1 20, .ok 29 0 false, .ok 31 0 false, .b2 0 11 10 33, .ok 32 41 false, .b2 0 2 2 8, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 30 0 false, .ok 33 0 false, .b2 0 11 1 20, .ok 34 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .ok 29 0 false, .b2 0 11 11 34, .ok 28 0 false, .b2 0 11 2 21, .ok 33 0 false, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 2 1 37, .b2 1 20 9 20, .b2 1 20 9 20, .b2 1 20 1 32, .b2 1 20 1 32, .b2 1 20 1 32, .b2 0 11 1 20, .b2 0 11 1 20, .ok 19 0 false, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 19 0 false, .ok 19 0 false, .b2 0 19 9 20, .b2 1 20 1 32, .b2 1 20 9 20, .b2 0 2 0 36, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 19 0 false, .b2 1 32 10 33, .b2 1 32 9 32, .b2 1 32 9 32, .b2 1 32 9 32, .b2 1 20 1 32, .ok 11 0 false, .b2 1 32 10 33, .ok 12 1 true, .b2 1 16 1 32, .ok 35 0 false, .ok 29 0 false, .ok 36 2 true, .ok 18 11 true, .ok 21 1 true, .ok 37 0 false, .b2 0 11 10 33, .b2 1 32 10 33, .b2 1 32 10 33, .b2 0 11 1 20, .ok 18 11 true, .b2 1 20 1 32, .ok 21 1 true, .b2 1 32 9 32, .b2 1 32 10 33, .ok 12 1 true, .ok 38 41 false, .ok 39 1 true, .ok 11 0 false, .ok 40 0 false, .ok 41 0 false, .b2 1 32 10 33, .b2 1 20 1 32, .b2 1 32 10 33, .b2 1 32 22 41, .ok 31 0 false, .ok 42 2 true, .ok 43 11 true, .ok 44 1 true, .ok 45 0 false, .b2 0 11 10 33, .b2 1 32 10 33, .b2 1 32 10 33, .b2 0 11 1 20, .ok 43 11 true, .b2 1 20 1 32, .ok 44 1 true, .ok 41 0 false, .ok 46 1 true, .ok 47 21 false, .ok 40 0 false, .ok 48 0 false, .ok 49 0 false, .b2 1 32 10 33, .b2 1 32 22 41, .b2 0 31 22 41, .ok 40 0 false, .ok 41 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .ok 38 0 false, .ok 50 41 false, .b2 0 11 10 33, .ok 51 2 true, .ok 39 2 true, .ok 32 2 true, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 11 34, .ok 52 0 false, .ok 32 0 false, .ok 50 3 true, .ok 39 0 false, .ok 38 2 true, .ok 51 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .ok 39 0 false, .b2 0 11 2 21, .ok 38 2 true, .b2 0 11 10 33, .b2 0 11 11 34, .ok 38 0 false, .ok 39 2 true, .b2 0 11 0 23, .b2 0 11 0 23, .ok 35 0 false, .ok 52 1 true, .b2 8 10 10 16, .b2 0 2 2 8, .b2 0 2 2 8, .b2 0 11 11 34, .b2 0 19 8 19, .ok 52 1 true, .b2 0 40 34 40, .b2 0 40 1 7, .b2 8 10 10 16, .b2 0 11 11 34, .b2 0 19 8 19, .ok 35 0 false, .b2 0 2 2 8, .b2 2 33 10 33, .ok 36 2 true, .ok 42 2 true, .b2 1 32 10 33, .ok 50 2 true, .b2 0 2 2 8, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 10 33, .b2 2 33 10 33, .b2 2 33 10 33, .ok 50 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .ok 42 0 false, .ok 36 0 false, .b2 0 2 0 36, .b2 0 11 11 34, .ok 36 2 true, .b2 0 2 0 36, .b2 2 33 10 33, .ok 36 0 false, .b2 0 2 2 8, .b2 0 11 10 33, .ok 8 11 true, .b2 0 11 10 33, .ok 33 11 true, .b2 0 11 1 20, .ok 18 11 true, .ok 43 11 true, .b2 0 11 10 33, .ok 39 41 false, .b2 0 11 1 16, .b2 0 11 11 34, .ok 8 0 false, .b2 0 11 11 34, .b2 0 11 0 19, .b2 0 11 11 34, .ok 18 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 1 20, .ok 18 11 true, .b2 0 11 11 34, .ok 8 11 true, .ok 39 12 true, .ok 33 0 false, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 43 0 false, .ok 18 0 false, .b2 0 11 10 33, .ok 8 0 false, .b2 0 11 0 19, .b2 0 11 0 37, .ok 7 0 false, .b2 0 19 10 41, .ok 19 0 false, .b2 0 19 1 16, .b2 0 19 8 19, .b2 0 11 0 19, .b2 0 19 19 34, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 0 19, .ok 19 0 false, .ok 7 0 false, .ok 19 0 false, .b2 0 19 19 34, .ok 7 0 false, .ok 19 0 false, .b2 0 19 10 41, .ok 7 0 false, .b2 0 11 0 19, .ok 7 10 true, .ok 7 10 true, .ok 14 1 true, .b2 1 32 9 32, .b2 1 24 9 24, .b2 1 32 9 32, .b2 1 32 9 32, .ok 38 0 false, .b2 0 11 10 33, .ok 7 10 true, .ok 44 0 false, .ok 21 0 false, .ok 13 1 true, .b2 27 33 33 35, .ok 7 10 true, .ok 36 1 true, .ok 14 1 true, .ok 13 1 true, .b2 1 24 9 24, .b2 1 32 9 32, .ok 21 0 false, .b2 1 7 1 41, .b2 0 11 10 33, .ok 29 11 true, .b2 0 11 10 33, .ok 34 41 false, .b2 0 11 1 20, .ok 37 0 false, .ok 45 0 false, .b2 0 11 10 33, .ok 51 41 false, .b2 0 11 2 21, .b2 0 11 0 19, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 1 20, .ok 37 0 false, .ok 29 11 true, .ok 39 12 true, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 43 0 false, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 19, .b2 0 11 0 37, .ok 47 0 false, .ok 53 10 false, .ok 54 41 false, .ok 43 0 false, .ok 55 12 true, .ok 39 12 true, .b2 0 11 1 20, .b2 0 19 9 20, .b2 0 19 9 20, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 19 9 20, .b2 0 19 9 20, .b2 0 19 9 20, .b2 0 19 9 20, .b2 0 11 0 19, .b2 0 11 0 19, .ok 22 27 false, .ok 56 24 false, .b2 0 27 8 27, .b2 0 19 0 27, .b2 0 27 8 27, .ok 22 27 false, .b2 0 19 0 27, .ok 22 0 true, .b2 0 27 8 27, .ok 56 0 false, .ok 22 0 true, .b2 0 11 0 19, .b2 0 11 10 33, .b2 0 11 10 33, .ok 36 41 false, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .ok 38 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .ok 44 0 false, .ok 35 1 true, .b2 0 11 0 27, .b2 0 11 10 33, .ok 57 1 true, .ok 36 41 false, .ok 35 1 true, .ok 46 12 true, .ok 55 0 false, .ok 58 0 false, .ok 44 0 false, .ok 52 0 false, .ok 38 0 false, .b2 0 11 10 33, .b2 0 11 9 32, .b2 0 6 6 18, .ok 56 6 false, .ok 56 0 true, .b2 0 6 0 30, .ok 56 0 true, .ok 56 6 false, .ok 11 10 true, .ok 44 9 false, .ok 43 41 false, .ok 24 30 false, .ok 59 20 false, .ok 40 0 true, .b2 0 11 11 30, .b2 0 19 19 30, .b2 0 19 9 20, .ok 24 30 false, .ok 11 10 true, .ok 11 20 false, .b2 0 11 11 30, .ok 24 0 true, .b2 0 11 11 30, .b2 0 19 19 30, .ok 40 30 false, .ok 43 31 true, .ok 59 10 true, .ok 24 0 true, .ok 44 21 true, .ok 11 20 false, .ok 48 0 false, .ok 54 2 true, .ok 60 0 false, .ok 59 0 false, .ok 58 33 true, .ok 40 32 false, .ok 40 12 true, .ok 58 11 false, .ok 54 0 false, .ok 59 2 true, .ok 60 2 true, .ok 48 2 true, .b2 2 21 21 32, .b2 0 11 2 21, .ok 59 2 true, .ok 40 12 true, .b2 0 23 12 23, .b2 2 21 21 32, .ok 40 32 false, .b2 0 23 2 33, .ok 59 0 false, .b2 0 23 12 23, .ok 35 10 true, .ok 35 10 true, .b2 9 20 18 41, .b2 0 2 12 18, .ok 35 10 false, .b2 0 2 0 36, .ok 35 10 false, .ok 35 10 true, .b2 0 2 20 26, .b2 0 2 0 36, .ok 35 10 true, .b2 0 2 2 8, .b2 0 2 20 26, .b2 0 11 2 21, .ok 35 10 false, .ok 35 10 false, .b2 16 18 18 24, .ok 27 24 true, .ok 61 24 false, .b2 16 18 18 24, .b2 0 40 18 24, .ok 27 24 true, .b2 0 6 6 8, .b2 0 6 6 8, .ok 27 0 false, .b2 0 6 6 8, .ok 61 0 true, .ok 27 0 false, .ok 61 32 false, .b2 24 26 26 32, .ok 61 32 false, .b2 0 6 6 8, .ok 61 0 true, .b2 0 6 0 40, .ok 61 0 true, .b2 0 11 10 33, .b2 0 11 10 33, .ok 30 41 false, .b2 0 11 1 20, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 2 3 9, .ok 30 12 true, .b2 0 11 1 20, .b2 0 11 10 33, .ok 30 41 false, .b2 0 2 2 8, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 9 32, .b2 0 11 2 21, .ok 30 12 true, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 1 20, .ok 31 0 false, .b2 0 11 10 33, .ok 32 41 false, .b2 0 2 2 8, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 34 12 true, .b2 0 11 1 20, .ok 62 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 11 34, .b2 0 11 9 32, .b2 0 11 2 21, .ok 34 12 true, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .ok 32 41 false, .b2 0 2 2 8, .ok 31 0 false, .ok 62 0 false, .b2 0 11 10 33, .b2 0 2 3 9, .b2 0 2 3 9, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 3 22, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 11 34, .b2 0 2 3 9, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 3 22, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 10 33, .b2 0 11 22 41, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 62 0 false, .b2 0 11 1 20, .ok 62 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 11 34, .b2 0 11 2 21, .ok 62 0 false, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .ok 62 0 false, .ok 62 0 false, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 22 41, .ok 62 0 false, .b2 0 11 10 33, .b2 0 2 3 9, .b2 0 2 3 9, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 2 3 9, .b2 0 11 12 35, .b2 0 11 12 35, .b2 0 11 3 22, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 12 35, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 12 35, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 3 22, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 2 3 9, .b2 0 11 0 23, .b2 0 11 10 33, .ok 30 12 true, .b2 0 11 10 33, .b2 0 11 1 20, .ok 34 12 true, .ok 62 0 false, .b2 0 11 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 30 0 false, .b2 0 11 1 20, .ok 34 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .ok 34 12 true, .b2 0 11 11 34, .ok 30 12 true, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .ok 62 0 false, .ok 34 0 false, .b2 0 11 11 34, .ok 30 0 false, .b2 0 11 10 33, .b2 0 11 1 20, .ok 62 0 false, .ok 62 0 false, .b2 0 11 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 3 22, .b2 0 11 1 20, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .ok 62 0 false, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .ok 62 0 false, .b2 0 11 11 34, .b2 0 11 3 22, .ok 62 0 false, .ok 62 0 false, .b2 0 11 2 21, .ok 52 1 true, .b2 1 16 1 32, .b2 0 2 2 8, .b2 0 2 2 8, .b2 0 11 11 34, .ok 52 1 true, .b2 0 40 34 40, .b2 1 16 1 32, .b2 0 11 11 34, .ok 52 1 true, .ok 52 1 true, .b2 0 31 8 31, .b2 0 2 2 8, .b2 1 12 10 33, .ok 57 0 false, .ok 63 0 false, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .ok 50 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .ok 42 0 false, .b2 0 2 0 36, .b2 0 11 11 34, .ok 57 0 false, .b2 0 2 0 36, .ok 63 0 false, .ok 42 0 false, .b2 0 2 0 36, .ok 50 0 false, .b2 0 11 11 34, .b2 1 12 10 33, .b2 0 11 10 33, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 1 20, .ok 45 0 false, .b2 0 11 10 33, .ok 51 41 false, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 9 32, .ok 51 12 true, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 45 11 true, .b2 0 11 10 33, .b2 0 11 2 21, .ok 64 0 false, .ok 65 10 false, .ok 65 1 true, .ok 45 11 true, .ok 51 12 true, .b2 0 11 1 20, .b2 0 11 10 33, .ok 51 41 false, .ok 65 1 true, .ok 45 0 false, .ok 65 10 false, .ok 64 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .ok 50 41 false, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .ok 52 0 false, .b2 0 2 3 9, .b2 0 2 3 9, .ok 55 0 false, .ok 52 0 false, .b2 0 11 10 33, .ok 50 41 false, .ok 52 0 false, .b2 0 11 2 21, .ok 55 0 false, .b2 0 11 2 21, .ok 52 0 false, .b2 0 11 10 33, .b2 0 11 9 32, .b2 0 11 10 33, .b2 0 11 10 33, .ok 55 0 false, .b2 0 11 10 33, .ok 65 0 false, .ok 53 0 false, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 11 12 35, .ok 32 0 false, .b2 0 11 12 35, .b2 0 11 12 35, .ok 51 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 12 35, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .ok 65 0 false, .ok 51 0 false, .b2 0 11 11 34, .ok 32 0 false, .b2 0 11 11 34, .ok 55 0 false, .ok 53 0 false, .b2 0 11 0 23, .b2 0 11 0 23, .b2 1 12 10 33, .b2 1 12 1 20, .b2 1 12 10 33, .ok 62 0 false, .ok 63 0 false, .ok 54 12 true, .ok 58 1 true, .ok 65 10 false, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .b2 0 11 1 20, .ok 54 12 true, .b2 1 12 1 20, .ok 58 1 true, .ok 49 0 false, .ok 65 10 false, .ok 48 0 false, .ok 63 0 false, .ok 62 0 false, .b2 0 31 12 31, .b2 0 31 12 31, .ok 48 0 false, .ok 49 0 false, .b2 1 12 10 33, .b2 0 31 12 31, .b2 0 31 10 33, .b2 0 31 1 20, .b2 0 31 10 33, .b2 0 31 22 41, .ok 47 11 true, .ok 46 31 false, .ok 64 0 false, .b2 0 11 10 33, .b2 0 31 10 33, .b2 0 31 10 33, .b2 0 11 1 20, .ok 47 11 true, .b2 0 31 1 20, .ok 46 31 false, .ok 46 1 true, .ok 47 21 false, .b2 0 31 12 31, .b2 0 31 12 31, .b2 0 31 22 41, .b2 0 31 22 41, .ok 46 1 true, .b2 0 31 22 41, .ok 64 0 false, .ok 47 21 false, .b2 0 31 10 33, .b2 0 31 22 41, .b2 0 31 22 41, .b2 0 31 12 31, .b2 1 12 10 33, .ok 63 0 false, .ok 63 0 false, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .b2 1 12 3 22, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .ok 63 0 false, .ok 63 0 false, .b2 1 12 3 22, .b2 0 11 11 34, .ok 63 0 false, .ok 63 0 false, .b2 1 12 10 33, .b2 0 11 10 33, .ok 31 11 true, .b2 0 11 10 33, .ok 62 11 true, .b2 0 11 1 20, .ok 45 11 true, .ok 64 0 false, .b2 0 11 10 33, .ok 65 1 true, .b2 0 11 0 19, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 1 20, .ok 45 11 true, .ok 31 11 true, .b2 0 11 12 31, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 10 33, .ok 47 0 false, .b2 0 11 12 31, .ok 54 41 false, .b2 0 11 12 31, .b2 0 11 1 20, .ok 65 1 true, .ok 64 0 false, .ok 62 11 true, .ok 54 41 false, .ok 47 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .ok 42 41 false, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 63 1 true, .ok 42 41 false, .ok 46 12 true, .b2 0 11 2 21, .ok 58 0 false, .b2 0 11 2 21, .b2 0 11 10 33, .ok 63 1 true, .ok 58 0 false, .b2 0 12 3 9, .ok 46 12 true, .b2 0 11 9 32, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 10 33, .b2 0 11 22 41, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 1 20, .ok 65 10 false, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .ok 64 0 false, .b2 0 11 10 33, .b2 0 11 2 21, .ok 64 0 false, .ok 65 10 false, .b2 0 11 22 41, .ok 64 0 false, .ok 65 10 false, .b2 0 11 1 20, .ok 64 0 false, .ok 64 0 false, .ok 65 10 false, .b2 0 11 2 21, .ok 65 10 false, .b2 0 11 10 33, .b2 0 11 22 41, .b2 0 11 22 41, .ok 65 10 false, .ok 64 0 false, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 12 3 9, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 0 23, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 3 22, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 3 22, .b2 0 12 3 9, .b2 0 11 0 23, .b2 0 11 10 33, .b2 0 11 1 20, .ok 64 0 false, .ok 64 0 false, .b2 0 11 10 33, .b2 0 11 22 41, .b2 0 11 0 19, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 0 19, .b2 0 11 0 19, .b2 0 11 1 20, .ok 64 0 false, .b2 0 11 12 31, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 10 33, .b2 0 11 12 31, .b2 0 11 22 41, .b2 0 11 12 31, .b2 0 11 1 20, .ok 64 0 false, .ok 64 0 false, .b2 0 11 12 31, .b2 0 11 12 31, .b2 0 11 22 41, .ok 64 0 false, .b2 0 11 22 41, .b2 1 12 10 33, .b2 1 12 1 20, .b2 1 12 10 33, .ok 62 0 false, .ok 63 0 false, .ok 62 0 false, .ok 63 0 false, .b2 0 11 2 21, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .ok 62 0 false, .b2 0 11 1 20, .ok 62 0 false, .ok 63 0 false, .ok 63 0 false, .b2 0 11 1 20, .ok 62 0 false, .b2 1 12 1 20, .ok 63 0 false, .b2 1 12 2 21, .b2 0 11 2 21, .ok 63 0 false, .ok 62 0 false, .b2 1 12 2 21, .b2 1 12 10 33, .b2 1 12 10 33, .b2 1 12 1 20, .b2 1 12 10 33, .b2 0 11 2 21, .ok 65 10 false, .ok 65 10 false, .b2 0 11 10 33, .b2 1 12 10 33, .b2 0 11 1 20, .ok 65 10 false, .b2 1 12 1 20, .ok 65 10 false, .b2 1 12 2 21, .b2 0 11 2 21, .b2 0 31 12 31, .b2 0 11 12 31, .ok 65 10 false, .ok 65 10 false, .b2 0 11 1 20, .b2 0 31 12 31, .b2 0 31 12 31, .b2 1 12 2 21, .b2 1 12 10 33, .b2 0 31 12 31, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 1 12 3 22, .b2 0 2 0 36, .b2 0 2 0 36, .b2 0 11 11 34, .b2 0 2 0 36, .b2 1 12 3 22, .b2 0 2 0 36, .b2 0 11 11 34, .b2 1 12 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 65 0 false, .ok 65 0 false, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 11 3 22, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 2 21, .ok 65 0 false, .b2 0 11 11 34, .b2 0 11 3 22, .b2 0 11 0 23, .ok 65 0 false, .ok 65 0 false, .b2 0 11 2 21, .b2 0 11 11 34, .ok 65 0 false, .b2 0 11 0 23, .b2 0 11 0 23, .b2 0 2 35 41, .b2 0 11 9 32, .b2 0 2 35 41, .b2 0 2 3 9, .b2 0 2 3 9, .b2 0 11 12 35, .b2 0 2 35 41, .b2 0 11 12 35, .b2 0 11 9 32, .b2 0 2 3 9, .b2 0 11 10 33, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 10 33, .ok 65 0 false, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 11 9 32, .b2 0 11 12 35, .ok 65 0 false, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 12 35, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .ok 65 0 false, .ok 65 0 false, .b2 0 11 11 34, .b2 0 11 0 23, .b2 0 11 10 33, .ok 65 0 false, .ok 65 0 false, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 11 9 32, .b2 0 11 0 23, .b2 0 11 0 23, .ok 62 0 false, .ok 65 0 false, .b2 0 11 1 20, .ok 62 0 false, .ok 65 0 false, .b2 0 11 11 34, .ok 62 0 false, .b2 0 11 11 34, .ok 62 0 false, .b2 0 11 2 21, .ok 65 0 false, .b2 0 11 0 23, .b2 0 11 11 34, .ok 65 0 false, .b2 0 11 1 20, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .ok 65 0 false, .ok 62 0 false, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 11 34, .b2 0 11 0 23, .b2 0 11 2 21, .ok 65 0 false, .b2 0 11 0 23, .ok 62 0 false, .b2 0 11 0 23, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 12 35, .b2 0 2 3 9, .b2 0 2 3 9, .b2 0 11 12 35, .b2 0 11 10 33, .b2 0 11 12 35, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 12 35, .b2 0 11 10 33, .b2 0 2 3 9, .b2 0 11 2 21, .b2 0 2 3 9, .b2 0 11 9 32, .b2 0 27 3 33, .b2 0 27 3 33, .b2 0 12 0 27, .b2 0 12 0 27, .b2 0 27 3 33, .b2 0 12 0 27, .b2 1 12 10 33, .ok 63 0 false, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .ok 63 0 false, .b2 0 11 11 34, .ok 63 0 false, .ok 63 0 false, .b2 0 11 11 34, .b2 1 12 10 33, .ok 63 0 false, .ok 63 0 false, .b2 1 12 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 63 1 true, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 9 32, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .ok 63 1 true, .ok 63 1 true, .b2 0 11 12 31, .b2 0 11 10 33, .ok 63 1 true, .b2 0 11 12 31, .b2 0 11 9 32, .ok 63 1 true, .ok 63 1 true, .b2 0 11 9 32, .ok 48 0 false, .b2 1 12 10 33, .ok 60 0 false, .b2 2 33 10 33, .ok 48 12 true, .ok 63 10 false, .ok 62 0 false, .ok 60 12 true, .ok 63 0 false, .ok 63 10 false, .ok 62 0 false, .ok 60 0 false, .ok 63 0 false, .ok 48 0 false, .b2 2 21 10 21, .b2 0 11 2 21, .ok 60 12 true, .ok 48 12 true, .b2 2 21 10 21, .b2 2 33 10 33, .b2 1 12 1 20, .ok 63 10 false, .ok 63 10 false, .b2 0 11 1 20, .ok 63 10 false, .b2 0 11 1 20, .b2 1 12 1 20, .b2 2 21 10 21, .b2 0 11 2 21, .ok 63 10 false, .b2 0 11 2 21, .ok 63 10 false, .ok 63 10 false, .b2 2 21 10 21, .b2 0 2 2 8, .b2 0 2 0 36, .b2 0 2 0 36, .b2 0 2 2 8, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 10 33, .b2 1 12 10 33, .b2 1 12 10 33, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 1 12 10 33, .b2 1 12 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 10 33, .b2 0 11 22 41, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 12 31, .b2 0 11 1 20, .b2 0 11 1 20, .b2 0 11 10 33, .b2 0 11 12 31, .b2 0 11 22 41, .b2 0 11 12 31, .b2 0 11 1 20, .b2 0 11 12 31, .b2 0 11 12 31, .b2 0 11 22 41, .b2 0 11 22 41, .b2 0 11 10 33, .b2 0 11 22 41, .b2 0 11 22 41, .b2 0 11 12 31, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 11 34, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 11 34, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 10 33, .b2 0 11 2 21, .b2 0 11 2 21, .b2 0 11 11 34, .b2 0 11 0 23, .b2 0 11 2 21, .b2 0 11 0 23, .b2 0 11 10 33, .b2 0 11 0 23, .b2 0 11 11 34, .b2 0 11 0 23, .b2 0 11 0 23]

-- ConnPair 13: r=6, |C|=3, |wits|=4
private def cp13_b1 : Nat → Bool | 1 | 9 | 10 | 18 | 20 => true | _ => false
private def cp13_b2 (_ _ : Nat) : Bool := false
private def cp13_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 8, 16]
  | 2 => [0, 14, 28]
  | _ => []
private def cp13_C : List (List Nat) := [[0], [0, 8, 16], [0, 14, 28]]
private def cp13_links : List (Nat × Nat) := [(8, 16), (8, 34), (26, 34), (14, 28)]
private def cp13_b1r : List (Nat × Refute) := []
private def cp13_b2r : List (Nat × Nat × Refute) := []
private def cp13_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp13_wits : List StepWit := [.ok 1 0 false, .ok 1 8 true, .ok 1 0 true, .ok 2 0 false]

-- ConnPair 14: r=6, |C|=2, |wits|=1
private def cp14_b1 : Nat → Bool | 1 | 8 | 9 | 10 | 16 | 18 | 20 => true | _ => false
private def cp14_b2 (_ _ : Nat) : Bool := false
private def cp14_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 14, 28]
  | _ => []
private def cp14_C : List (List Nat) := [[0], [0, 14, 28]]
private def cp14_links : List (Nat × Nat) := [(14, 28)]
private def cp14_b1r : List (Nat × Refute) := []
private def cp14_b2r : List (Nat × Nat × Refute) := []
private def cp14_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp14_wits : List StepWit := [.ok 1 0 false]

-- ConnPair 15: r=6, |C|=9, |wits|=54
private def cp15_b1 : Nat → Bool | 1 | 12 | 14 | 15 => true | _ => false
private def cp15_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 18
  | 18 => b == 6
  | _ => false
private def cp15_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 2, 4, 6]
  | 4 => [0, 2, 4, 6, 8]
  | 5 => [0, 6, 16, 32]
  | 6 => [0, 6, 16, 22, 32]
  | 7 => [0, 2, 4, 6, 8, 10]
  | 8 => [0, 4, 10, 20, 26, 36]
  | _ => []
private def cp15_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 2, 4, 6], [0, 2, 4, 6, 8], [0, 6, 16, 32], [0, 6, 16, 22, 32], [0, 2, 4, 6, 8, 10], [0, 4, 10, 20, 26, 36]]
private def cp15_links : List (Nat × Nat) := [(2, 4), (2, 40), (10, 26), (16, 26), (16, 32), (38, 40)]
private def cp15_b1r : List (Nat × Refute) := []
private def cp15_b2r : List (Nat × Nat × Refute) := [(6, 18, (.forceA 6 2 4 (.split 18 (.doneA 18 18 6) (.doneB 18 2 16))))]
private def cp15_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp15_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true, .ok 1 0 true, .ok 3 4 true, .b2 2 26 4 10, .ok 4 4 true, .ok 3 0 false, .ok 3 4 true, .ok 4 0 false, .ok 3 0 false, .b2 0 36 2 20, .b2 2 26 4 10, .ok 5 10 false, .ok 6 10 false, .ok 6 0 true, .ok 5 0 true, .b2 0 6 8 26, .ok 5 0 true, .ok 5 10 false, .ok 4 6 true, .b2 0 6 2 26, .ok 7 6 true, .ok 4 6 true, .ok 4 0 false, .ok 7 0 false, .ok 4 0 false, .b2 0 6 4 22, .ok 7 8 true, .b2 0 6 2 26, .ok 7 8 true, .ok 7 0 false, .ok 7 0 false, .b2 0 6 0 24, .ok 8 6 false, .ok 6 6 true, .b2 0 6 16 40, .b2 0 6 8 32, .ok 6 0 false, .ok 8 0 true, .ok 6 6 true, .ok 6 0 false, .ok 8 22 false, .b2 0 6 16 40, .ok 8 0 true, .ok 8 22 false, .b2 0 6 0 24, .ok 8 0 true, .b2 0 6 2 26, .b2 0 6 2 26, .b2 0 36 2 20, .b2 0 36 2 20]

-- ConnPair 16: r=6, |C|=14, |wits|=118
private def cp16_b1 : Nat → Bool | 2 | 4 | 10 | 16 => true | _ => false
private def cp16_b2 (a b : Nat) : Bool :=
  match a with
  | 3 => b == 6
  | 6 => b == 3
  | _ => false
private def cp16_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1, 15]
  | 2 => [0, 12, 27]
  | 3 => [0, 14, 28]
  | 4 => [0, 1, 15, 28]
  | 5 => [0, 1, 14, 15]
  | 6 => [0, 1, 14, 15, 28]
  | 7 => [0, 1, 13, 28]
  | 8 => [0, 1, 14, 28]
  | 9 => [0, 1, 13, 14, 28]
  | 10 => [0, 3, 15, 30]
  | 11 => [0, 3, 15, 18, 30]
  | 12 => [0, 1, 14, 15, 28, 29]
  | 13 => [0, 3, 12, 15, 27, 30]
  | _ => []
private def cp16_C : List (List Nat) := [[0], [0, 1, 15], [0, 12, 27], [0, 14, 28], [0, 1, 15, 28], [0, 1, 14, 15], [0, 1, 14, 15, 28], [0, 1, 13, 28], [0, 1, 14, 28], [0, 1, 13, 14, 28], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 1, 14, 15, 28, 29], [0, 3, 12, 15, 27, 30]]
private def cp16_links : List (Nat × Nat) := [(1, 15), (1, 28), (12, 27), (14, 15), (14, 28), (14, 41), (15, 27), (15, 30), (27, 28), (27, 41)]
private def cp16_b1r : List (Nat × Refute) := []
private def cp16_b2r : List (Nat × Nat × Refute) := [(3, 6, (.forceA 3 12 15 (.split 6 (.doneA 6 3 3) (.doneB 6 6 12))))]
private def cp16_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp16_wits : List StepWit := [.ok 1 0 false, .ok 1 1 true, .ok 2 0 false, .ok 1 15 true, .ok 3 0 false, .ok 1 41 false, .ok 2 15 false, .ok 2 0 true, .ok 1 27 false, .ok 1 0 true, .ok 4 0 false, .ok 5 0 false, .ok 6 0 false, .ok 7 1 true, .ok 8 1 true, .ok 6 1 true, .ok 4 0 false, .ok 9 1 true, .ok 8 1 true, .ok 6 15 true, .ok 7 1 true, .ok 5 0 false, .ok 10 12 false, .ok 11 12 false, .ok 7 41 false, .ok 7 13 true, .ok 11 0 true, .ok 10 0 true, .ok 10 0 true, .ok 7 41 false, .ok 9 13 true, .ok 10 12 false, .ok 7 13 true, .ok 6 0 false, .ok 8 0 false, .ok 8 14 false, .ok 8 0 true, .ok 9 14 false, .ok 8 28 true, .ok 6 0 true, .ok 6 14 false, .ok 8 14 false, .ok 8 28 false, .ok 8 14 true, .ok 9 0 true, .ok 8 0 true, .ok 6 14 true, .ok 6 28 false, .ok 8 28 false, .ok 8 0 false, .ok 8 28 true, .ok 9 0 false, .ok 8 14 true, .ok 6 28 true, .ok 6 0 false, .ok 6 0 false, .ok 6 1 true, .ok 6 1 true, .ok 6 1 true, .ok 12 0 false, .ok 6 0 false, .ok 6 1 true, .ok 12 0 false, .ok 6 0 false, .ok 6 0 false, .ok 6 0 false, .ok 6 15 true, .ok 12 0 false, .ok 6 0 false, .ok 6 15 true, .ok 12 0 false, .ok 6 0 false, .ok 6 15 true, .ok 6 15 true, .ok 12 0 false, .ok 12 0 false, .ok 12 0 false, .ok 12 0 false, .ok 12 0 false, .ok 12 0 false, .ok 12 0 false, .ok 12 0 false, .ok 9 0 false, .ok 9 0 false, .ok 9 0 false, .ok 9 0 false, .ok 6 0 false, .ok 6 0 false, .ok 9 0 false, .ok 12 0 false, .ok 6 0 false, .ok 6 28 false, .ok 12 0 false, .ok 6 0 false, .ok 6 28 false, .ok 9 0 false, .ok 6 28 false, .ok 6 28 false, .ok 9 0 false, .ok 9 0 false, .ok 13 0 false, .ok 11 3 true, .ok 11 0 false, .ok 13 3 true, .ok 11 3 true, .ok 11 0 false, .b2 0 3 12 18, .ok 13 15 false, .ok 13 3 true, .ok 13 15 false, .ok 13 3 true, .b2 0 3 0 6, .b2 0 3 12 18, .b2 0 3 12 18, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 12 18]

-- ConnPair 17: r=6, |C|=3, |wits|=6
private def cp17_b1 : Nat → Bool | 1 | 6 | 8 | 12 | 14 | 15 | 20 => true | _ => false
private def cp17_b2 (_ _ : Nat) : Bool := false
private def cp17_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | _ => []
private def cp17_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26]]
private def cp17_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp17_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp17_b2r : List (Nat × Nat × Refute) := []
private def cp17_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp17_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true]

-- ConnPair 18: r=6, |C|=4, |wits|=13
private def cp18_b1 : Nat → Bool | 1 | 10 | 12 | 14 | 15 | 16 => true | _ => false
private def cp18_b2 (_ _ : Nat) : Bool := false
private def cp18_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 2, 4, 6]
  | 3 => [0, 2, 4, 6, 8]
  | _ => []
private def cp18_C : List (List Nat) := [[0], [0, 2, 4], [0, 2, 4, 6], [0, 2, 4, 6, 8]]
private def cp18_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40)]
private def cp18_b1r : List (Nat × Refute) := []
private def cp18_b2r : List (Nat × Nat × Refute) := []
private def cp18_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp18_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 4 true, .ok 3 4 true, .ok 2 0 false, .ok 2 4 true, .ok 3 0 false, .ok 2 0 false, .ok 3 6 true, .ok 3 6 true, .ok 3 0 false, .ok 3 0 false]

-- ConnPair 19: r=6, |C|=4, |wits|=13
private def cp19_b1 : Nat → Bool | 1 | 2 | 4 | 12 | 14 | 15 => true | _ => false
private def cp19_b2 (_ _ : Nat) : Bool := false
private def cp19_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 6, 16, 32]
  | 3 => [0, 6, 16, 22, 32]
  | _ => []
private def cp19_C : List (List Nat) := [[0], [0, 10, 26], [0, 6, 16, 32], [0, 6, 16, 22, 32]]
private def cp19_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32)]
private def cp19_b1r : List (Nat × Refute) := []
private def cp19_b2r : List (Nat × Nat × Refute) := []
private def cp19_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp19_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 10 false, .ok 3 10 false, .ok 3 0 true, .ok 2 0 true, .ok 2 0 true, .ok 2 10 false, .ok 3 6 true, .ok 3 0 false, .ok 3 6 true, .ok 3 0 false]

-- ConnPair 20: r=6, |C|=5, |wits|=14
private def cp20_b1 : Nat → Bool | 1 | 10 | 12 | 15 | 16 => true | _ => false
private def cp20_b2 (_ _ : Nat) : Bool := false
private def cp20_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 2, 4, 6]
  | 4 => [0, 2, 4, 6, 8]
  | _ => []
private def cp20_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 2, 4, 6], [0, 2, 4, 6, 8]]
private def cp20_links : List (Nat × Nat) := [(2, 4), (2, 40), (14, 28), (38, 40)]
private def cp20_b1r : List (Nat × Refute) := []
private def cp20_b2r : List (Nat × Nat × Refute) := []
private def cp20_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp20_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 1 0 true, .ok 3 4 true, .ok 4 4 true, .ok 3 0 false, .ok 3 4 true, .ok 4 0 false, .ok 3 0 false, .ok 4 6 true, .ok 4 6 true, .ok 4 0 false, .ok 4 0 false]

-- ConnPair 21: r=6, |C|=4, |wits|=14
private def cp21_b1 : Nat → Bool | 1 | 10 | 12 | 15 | 16 => true | _ => false
private def cp21_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 8
  | 8 => b == 6
  | _ => false
private def cp21_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 2, 4, 6]
  | _ => []
private def cp21_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 2, 4, 6]]
private def cp21_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (14, 28)]
private def cp21_b1r : List (Nat × Refute) := []
private def cp21_b2r : List (Nat × Nat × Refute) := [(6, 8, (.forceB 6 2 4 (.split 8 (.doneA 8 4 4) (.doneB 8 6 14))))]
private def cp21_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp21_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 3 4 true, .b2 2 38 4 38, .ok 3 0 false, .ok 3 4 true, .b2 0 6 0 8, .ok 3 0 false, .b2 0 6 6 40, .b2 0 6 6 40, .b2 0 6 0 8, .b2 0 6 0 8]

-- ConnPair 22: r=7, |C|=27, |wits|=525
private def cp22_b1 : Nat → Bool | 2 | 4 | 14 => true | _ => false
private def cp22_b2 (a b : Nat) : Bool :=
  match a with
  | 3 => b == 6
  | 6 => b == 3 || b == 18
  | 8 => b == 17
  | 9 => b == 18
  | 11 => b == 20
  | 17 => b == 8
  | 18 => b == 6 || b == 9
  | 20 => b == 11
  | _ => false
private def cp22_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 1, 16]
  | 2 => [0, 10, 26]
  | 3 => [0, 12, 27]
  | 4 => [0, 1, 16, 27]
  | 5 => [0, 1, 10, 16, 26]
  | 6 => [0, 1, 16, 26]
  | 7 => [0, 1, 11, 27]
  | 8 => [0, 1, 11, 26, 27]
  | 9 => [0, 1, 11, 16, 27]
  | 10 => [0, 1, 16, 17]
  | 11 => [0, 1, 12, 27]
  | 12 => [0, 1, 10, 26, 27]
  | 13 => [0, 1, 11, 12, 27]
  | 14 => [0, 1, 12, 17, 27]
  | 15 => [0, 6, 16, 32]
  | 16 => [0, 6, 16, 22, 32]
  | 17 => [0, 3, 15, 30]
  | 18 => [0, 3, 15, 18, 30]
  | 19 => [0, 1, 11, 16, 26, 27]
  | 20 => [0, 1, 7, 16, 17, 33]
  | 21 => [0, 1, 7, 16, 17, 26, 33]
  | 22 => [0, 1, 7, 17, 27, 33]
  | 23 => [0, 1, 10, 11, 26, 27]
  | 24 => [0, 1, 10, 17, 26, 27]
  | 25 => [0, 1, 11, 16, 27, 32]
  | 26 => [0, 1, 7, 16, 17, 23, 33]
  | _ => []
private def cp22_C : List (List Nat) := [[0], [0, 1, 16], [0, 10, 26], [0, 12, 27], [0, 1, 16, 27], [0, 1, 10, 16, 26], [0, 1, 16, 26], [0, 1, 11, 27], [0, 1, 11, 26, 27], [0, 1, 11, 16, 27], [0, 1, 16, 17], [0, 1, 12, 27], [0, 1, 10, 26, 27], [0, 1, 11, 12, 27], [0, 1, 12, 17, 27], [0, 6, 16, 32], [0, 6, 16, 22, 32], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 1, 11, 16, 26, 27], [0, 1, 7, 16, 17, 33], [0, 1, 7, 16, 17, 26, 33], [0, 1, 7, 17, 27, 33], [0, 1, 10, 11, 26, 27], [0, 1, 10, 17, 26, 27], [0, 1, 11, 16, 27, 32], [0, 1, 7, 16, 17, 23, 33]]
private def cp22_links : List (Nat × Nat) := [(1, 16), (1, 27), (10, 26), (12, 27), (15, 16), (15, 27), (15, 30), (15, 41), (16, 26), (16, 32), (26, 27), (26, 41)]
private def cp22_b1r : List (Nat × Refute) := []
private def cp22_b2r : List (Nat × Nat × Refute) := [(3, 6, (.forceA 3 12 15 (.split 6 (.doneA 6 3 3) (.doneB 6 6 12)))), (6, 18, (.forceA 6 6 12 (.split 18 (.doneA 18 18 6) (.doneB 18 12 12)))), (8, 17, (.forceA 8 8 16 (.split 17 (.doneA 17 17 8) (.doneB 17 1 16)))), (9, 18, (.forceA 9 1 10 (.split 18 (.doneA 18 9 9) (.doneB 18 12 12)))), (11, 20, (.forceA 11 1 10 (.split 20 (.doneA 20 11 11) (.doneB 20 10 10))))]
private def cp22_b3r : List (Nat × Nat × Nat × Refute) := [(5, 6, 11, (.forceA 5 5 10 (.forceA 6 6 12 (.split 11 (.doneA 11 5 6) (.doneB 11 1 10))))), (6, 11, 17, (.forceA 6 6 12 (.forceA 11 1 10 (.split 17 (.doneA 17 6 11) (.doneB 17 1 16)))))]
private def cp22_wits : List StepWit := [.ok 1 0 false, .ok 1 1 true, .ok 2 0 false, .ok 3 0 false, .ok 1 16 true, .ok 3 15 false, .ok 3 0 true, .ok 1 41 false, .ok 2 16 false, .ok 2 0 true, .ok 1 26 false, .ok 1 0 true, .ok 4 0 false, .ok 5 0 false, .ok 6 0 false, .ok 7 1 true, .ok 8 27 true, .ok 9 0 false, .ok 10 0 false, .ok 11 1 true, .ok 8 16 false, .ok 12 1 true, .ok 4 0 false, .ok 8 1 true, .ok 10 0 false, .ok 6 0 false, .ok 13 1 true, .ok 11 1 true, .ok 7 1 true, .b3 0 6 1 6 1 32, .ok 5 0 false, .ok 12 0 false, .b3 10 15 10 16 15 26, .ok 14 27 true, .ok 9 41 false, .ok 15 10 false, .ok 16 10 false, .ok 6 26 false, .ok 7 41 false, .ok 7 11 true, .ok 9 11 true, .ok 16 0 true, .ok 6 26 true, .ok 14 25 false, .ok 12 10 true, .ok 15 0 true, .b3 0 36 0 37 26 37, .ok 5 10 true, .ok 6 26 false, .ok 8 11 true, .ok 15 0 true, .ok 7 41 false, .ok 13 11 true, .ok 8 41 false, .ok 15 10 false, .ok 7 11 true, .ok 6 26 true, .ok 11 0 false, .ok 17 12 false, .ok 18 12 false, .ok 18 0 true, .ok 17 0 true, .ok 11 12 true, .ok 14 12 true, .ok 17 0 true, .ok 11 0 false, .ok 17 12 false, .ok 13 0 false, .ok 14 0 false, .ok 11 12 true, .b3 1 26 10 16 16 27, .ok 8 27 true, .ok 9 1 true, .ok 8 27 true, .ok 9 0 false, .ok 8 16 false, .ok 8 16 false, .b3 0 17 16 27 27 33, .ok 19 1 true, .ok 8 16 false, .ok 8 27 true, .ok 9 1 true, .b3 0 6 1 6 1 32, .b3 0 11 0 37 1 37, .ok 8 27 true, .ok 9 0 false, .ok 8 16 false, .ok 19 0 false, .b3 1 26 10 16 16 27, .b2 1 32 10 32, .b3 1 26 10 16 16 27, .b3 0 11 1 26 10 16, .ok 20 17 true, .b3 0 31 1 26 10 16, .b3 0 17 10 16 16 27, .ok 21 17 true, .b3 1 26 10 16 16 27, .b3 0 11 1 26 10 16, .b3 0 11 0 37 1 37, .b2 1 10 1 25, .b2 1 10 1 25, .b2 0 9 1 25, .ok 22 1 true, .b2 16 36 26 37, .b2 1 9 1 26, .b2 1 32 10 32, .ok 20 17 true, .b2 0 31 10 32, .b3 0 31 1 26 10 16, .b2 1 32 10 32, .b3 1 26 10 16 16 27, .b3 0 11 1 26 10 16, .ok 22 1 true, .b3 0 11 1 26 10 16, .b2 1 10 1 25, .ok 8 27 true, .ok 5 0 false, .b3 1 26 1 32 26 32, .ok 8 27 true, .ok 19 0 false, .ok 12 16 false, .ok 14 1 true, .ok 23 16 false, .ok 24 1 true, .ok 8 27 true, .b3 0 17 1 32 26 32, .ok 12 16 false, .b3 0 31 1 26 26 32, .ok 14 1 true, .b3 1 26 1 32 26 32, .b2 1 32 6 26, .ok 8 27 true, .ok 19 0 false, .ok 22 1 true, .ok 5 0 false, .b3 0 11 1 26 10 16, .b2 1 10 1 25, .ok 9 0 false, .ok 23 0 false, .ok 13 0 false, .ok 19 0 false, .ok 25 0 false, .ok 8 0 false, .b3 0 11 0 17 11 17, .ok 9 0 false, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .ok 13 0 false, .b2 0 11 1 21, .ok 8 0 false, .ok 23 0 false, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .ok 13 0 false, .ok 8 0 false, .b3 0 11 0 17 11 17, .ok 13 0 false, .ok 8 0 false, .ok 19 0 false, .ok 23 0 false, .ok 19 0 false, .b3 0 11 1 26 26 32, .b3 0 11 0 17 11 17, .ok 19 0 false, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .b2 0 11 1 21, .ok 23 0 false, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .b3 0 11 0 36 1 26, .ok 23 0 false, .ok 19 0 false, .ok 23 0 false, .b3 0 11 0 37 1 37, .b3 0 11 0 17 11 17, .b3 0 11 1 26 10 16, .ok 19 0 false, .ok 25 0 false, .ok 19 0 false, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .b2 0 11 1 21, .ok 19 0 false, .b3 0 11 1 26 10 16, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .ok 19 0 false, .ok 25 0 false, .b3 0 6 0 11 1 6, .b3 0 11 0 37 1 37, .ok 19 0 false, .b3 0 11 0 17 11 17, .ok 19 0 false, .ok 8 16 false, .ok 20 17 true, .ok 12 16 false, .ok 8 1 true, .ok 23 16 false, .b3 0 11 0 17 11 17, .ok 8 16 false, .ok 12 1 true, .ok 8 16 false, .ok 8 1 true, .ok 12 16 false, .ok 8 1 true, .b3 0 6 0 17 1 32, .ok 8 16 false, .ok 23 1 true, .ok 8 1 true, .ok 12 1 true, .ok 20 0 false, .ok 13 0 false, .ok 14 0 false, .b3 0 17 1 12 27 33, .ok 13 0 false, .b3 0 11 0 37 1 37, .ok 13 0 false, .ok 14 0 false, .ok 13 0 false, .b3 1 26 10 16 16 27, .b3 1 26 10 16 16 27, .b2 1 32 10 32, .ok 23 0 false, .b3 0 17 10 16 16 27, .b3 1 26 10 16 16 27, .ok 24 0 false, .ok 21 26 false, .ok 23 0 false, .b3 0 11 0 37 1 37, .ok 26 1 true, .ok 20 1 true, .b3 0 36 0 37 26 37, .b2 0 9 9 27, .ok 23 0 false, .ok 20 1 true, .b3 1 26 10 16 16 27, .ok 23 0 false, .b3 0 11 0 37 1 37, .ok 23 0 false, .ok 24 0 false, .ok 23 0 false, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .b2 0 11 1 21, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b3 0 17 1 12 27 33, .b3 0 11 0 17 11 17, .b2 0 18 0 33, .b2 1 12 12 32, .b3 0 17 1 12 27 33, .b2 1 12 7 27, .b2 0 11 17 37, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b3 0 6 1 6 1 32, .b3 0 6 1 6 1 32, .ok 5 16 true, .b3 0 6 15 32 16 27, .ok 20 41 false, .ok 16 6 true, .b2 6 26 16 27, .ok 22 41 false, .ok 22 7 true, .ok 20 7 true, .b2 0 22 21 32, .b3 0 6 16 21 21 32, .b3 0 5 0 6 5 16, .ok 16 0 false, .ok 5 32 false, .b3 0 5 0 6 5 16, .b3 0 6 0 17 6 17, .b3 0 6 0 17 1 32, .ok 16 6 true, .b3 0 6 0 31 6 31, .b3 0 6 0 31 1 6, .b3 0 6 0 31 6 31, .b3 0 6 1 6 1 32, .ok 5 16 true, .ok 5 32 false, .b3 0 6 0 17 6 17, .b3 0 5 0 6 5 16, .b3 0 5 0 6 5 16, .b3 0 5 0 6 0 31, .ok 16 0 false, .b3 0 6 0 17 6 17, .b3 0 6 0 31 6 31, .b2 0 22 1 32, .b2 0 22 1 32, .ok 22 15 false, .b2 0 22 16 27, .ok 26 41 false, .ok 22 7 true, .b2 0 22 22 33, .b2 0 22 21 32, .b2 0 22 21 32, .b2 0 22 5 16, .b2 0 22 22 33, .b2 0 22 5 16, .b2 0 22 6 17, .b2 0 22 1 32, .b2 0 22 0 31, .b2 0 22 0 31, .b2 0 22 0 31, .b2 0 22 1 32, .ok 22 15 false, .ok 26 23 true, .b2 0 22 6 37, .b2 0 22 6 37, .ok 22 7 true, .b2 0 22 21 32, .b2 0 22 22 33, .b2 0 22 6 17, .b2 0 22 5 16, .b2 0 22 5 16, .b2 0 22 0 31, .b2 0 22 6 17, .b2 0 22 0 31, .b2 3 12 3 27, .ok 18 3 true, .ok 18 0 false, .b2 0 18 0 33, .ok 18 3 true, .ok 18 0 false, .b2 0 3 12 18, .b2 0 18 18 27, .b2 0 18 0 33, .b2 0 18 18 27, .b2 0 18 0 33, .b2 0 3 0 6, .b3 0 11 1 26 10 16, .b3 0 11 1 26 26 32, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .b2 0 11 1 21, .b3 0 11 1 26 10 16, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b3 0 11 1 26 26 32, .b2 0 11 6 26, .b2 0 11 16 36, .b3 0 11 1 26 10 16, .b3 0 11 1 26 10 16, .b3 0 11 0 37 1 37, .b3 0 11 0 17 11 17, .b2 7 27 16 27, .b2 1 7 7 10, .ok 21 0 false, .b3 0 17 1 7 1 32, .b2 7 27 16 27, .b2 7 27 16 27, .b2 7 27 16 27, .b2 0 8 0 17, .b2 0 8 0 17, .b2 0 22 22 33, .b2 0 17 0 34, .b2 0 22 6 17, .ok 26 0 false, .b2 0 17 0 34, .b3 0 6 0 17 6 17, .b3 0 17 1 7 1 32, .ok 21 0 false, .b3 0 17 1 7 1 32, .b3 0 6 0 17 1 32, .b2 7 27 16 27, .b3 0 17 1 7 1 32, .b3 0 17 1 7 1 32, .b2 0 17 0 34, .b3 0 6 0 17 6 17, .b3 0 6 0 17 1 32, .ok 26 0 false, .b3 0 17 1 7 1 32, .b2 7 27 16 27, .b2 1 7 7 10, .b3 0 17 1 7 1 32, .b2 7 27 16 27, .b2 7 27 16 27, .b2 7 27 16 27, .b2 0 8 0 17, .b2 0 8 0 17, .b2 1 7 23 26, .b2 0 17 0 34, .b2 6 17 6 26, .b3 0 17 1 7 1 32, .b3 0 17 1 7 1 32, .b2 1 32 6 26, .b2 7 27 16 27, .b3 0 17 1 7 1 32, .b3 0 17 1 7 1 32, .b2 7 27 16 27, .b2 0 36 7 10, .b2 1 7 7 10, .b2 0 17 17 25, .b2 0 17 0 34, .b2 6 17 6 26, .b2 1 32 6 26, .b2 1 7 23 26, .b3 0 17 1 7 1 32, .b2 7 27 16 27, .b2 1 7 7 10, .b2 1 12 7 27, .b2 7 27 16 27, .b2 1 32 7 27, .ok 26 26 false, .b2 7 27 16 27, .b2 7 27 16 27, .b2 0 8 0 17, .b2 0 17 0 34, .b2 0 22 6 17, .b2 0 17 0 34, .b2 6 17 7 27, .b2 0 18 0 33, .b2 1 32 7 27, .b2 1 32 7 27, .b2 7 27 16 27, .b2 1 12 7 27, .ok 26 26 false, .b2 0 17 0 34, .b2 0 17 0 34, .b2 6 17 7 27, .b2 0 6 0 18, .b2 1 32 7 27, .b2 0 18 0 33, .b2 1 32 7 27, .b3 0 11 1 26 10 16, .b3 0 11 1 26 10 16, .b2 0 11 10 32, .b3 0 11 0 17 10 16, .b3 0 11 1 26 10 16, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .b3 0 11 0 37 1 37, .b2 0 11 0 20, .b3 0 11 0 36 1 26, .b3 0 11 0 36 0 37, .b2 0 11 1 21, .b3 0 11 0 37 1 37, .b3 0 11 0 37 1 37, .b3 0 11 0 36 1 26, .b3 0 11 1 26 10 16, .b3 0 11 0 37 1 37, .b3 0 11 0 17 11 17, .b3 0 17 10 16 16 27, .b3 0 17 10 16 16 27, .b2 1 32 10 32, .b3 0 11 0 17 11 17, .b3 0 17 10 16 16 27, .b3 0 17 10 16 16 27, .ok 21 26 false, .b3 0 11 0 17 11 17, .b2 0 11 17 37, .b2 0 36 17 20, .ok 21 1 true, .b2 17 37 26 37, .b2 0 9 9 27, .b2 0 17 10 18, .b2 1 32 10 32, .b2 1 32 10 32, .ok 21 26 false, .b2 1 7 7 10, .b3 0 17 10 16 16 27, .b3 0 11 0 17 11 17, .ok 21 1 true, .b3 0 17 10 16 16 27, .b3 0 11 0 17 11 17, .b2 0 11 17 37, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b2 0 11 10 32, .b3 0 11 1 26 26 32, .b3 0 11 1 26 26 32, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b2 0 11 11 33, .b2 0 11 1 21, .b3 0 11 1 26 26 32, .b2 0 11 10 32, .b3 0 11 0 37 1 37, .b2 0 11 10 32, .b3 0 11 0 17 11 17, .b3 0 11 0 17 11 17, .b3 0 11 1 26 26 32, .b3 0 6 0 11 1 6, .b3 0 11 0 37 1 37, .b3 0 11 1 26 26 32, .b3 0 11 0 17 11 17, .b3 0 11 1 26 26 32, .b2 0 11 11 33, .b2 0 11 11 33, .b3 0 6 0 11 1 6, .b2 0 11 0 22, .b3 0 11 0 17 11 17, .b2 1 7 7 10, .b2 1 7 23 26, .b2 1 23 1 32, .b2 0 8 0 17, .b2 0 8 0 17, .b2 0 22 22 33, .b2 0 17 0 34, .b2 0 22 6 17, .b2 0 17 0 34, .b2 1 23 6 17, .b2 1 23 1 32, .b2 1 7 23 26, .b2 1 23 1 32, .b2 1 23 1 32, .b2 1 23 1 32, .b2 1 23 1 32, .b2 0 8 0 17, .b2 0 8 0 17, .b2 0 22 22 33, .b2 0 17 0 34, .b2 1 23 6 17, .b2 1 23 1 32, .b2 1 23 1 32]

-- ConnPair 23: r=6, |C|=2, |wits|=1
private def cp23_b1 : Nat → Bool | 1 | 2 | 4 | 10 | 12 | 15 | 16 => true | _ => false
private def cp23_b2 (_ _ : Nat) : Bool := false
private def cp23_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 14, 28]
  | _ => []
private def cp23_C : List (List Nat) := [[0], [0, 14, 28]]
private def cp23_links : List (Nat × Nat) := [(14, 28)]
private def cp23_b1r : List (Nat × Refute) := []
private def cp23_b2r : List (Nat × Nat × Refute) := []
private def cp23_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp23_wits : List StepWit := [.ok 1 0 false]

-- ConnPair 24: r=7, |C|=7, |wits|=28
private def cp24_b1 : Nat → Bool | 2 | 4 | 10 | 16 => true | _ => false
private def cp24_b2 (_ _ : Nat) : Bool := false
private def cp24_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 12, 24]
  | 2 => [0, 14, 28]
  | 3 => [0, 6, 18, 30]
  | 4 => [0, 6, 12, 18, 30]
  | 5 => [0, 6, 12, 18, 24, 30]
  | 6 => [0, 6, 12, 18, 24, 30, 36]
  | _ => []
private def cp24_C : List (List Nat) := [[0], [0, 12, 24], [0, 14, 28], [0, 6, 18, 30], [0, 6, 12, 18, 30], [0, 6, 12, 18, 24, 30], [0, 6, 12, 18, 24, 30, 36]]
private def cp24_links : List (Nat × Nat) := [(12, 24), (12, 30), (14, 28), (18, 30)]
private def cp24_b1r : List (Nat × Refute) := []
private def cp24_b2r : List (Nat × Nat × Refute) := []
private def cp24_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp24_wits : List StepWit := [.ok 1 0 false, .ok 1 12 true, .ok 2 0 false, .ok 1 0 true, .ok 3 24 false, .ok 4 12 false, .ok 3 0 true, .ok 3 24 false, .ok 4 12 true, .ok 3 0 true, .ok 5 0 false, .ok 4 0 false, .ok 4 6 true, .ok 5 6 true, .ok 4 6 true, .ok 4 0 false, .ok 5 0 false, .ok 5 18 true, .ok 6 0 false, .ok 6 0 false, .ok 5 0 false, .ok 5 18 true, .ok 6 0 false, .ok 6 0 false, .ok 6 0 false, .ok 6 0 false, .ok 6 0 false, .ok 6 0 false]

-- ConnPair 25: r=6, |C|=9, |wits|=38
private def cp25_b1 : Nat → Bool | 12 | 14 | 18 => true | _ => false
private def cp25_b2 (_ _ : Nat) : Bool := false
private def cp25_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 2, 4, 6]
  | 4 => [0, 2, 4, 6, 8]
  | 5 => [0, 6, 16, 32]
  | 6 => [0, 6, 16, 22, 32]
  | 7 => [0, 2, 4, 6, 8, 10]
  | 8 => [0, 4, 10, 20, 26, 36]
  | _ => []
private def cp25_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 2, 4, 6], [0, 2, 4, 6, 8], [0, 6, 16, 32], [0, 6, 16, 22, 32], [0, 2, 4, 6, 8, 10], [0, 4, 10, 20, 26, 36]]
private def cp25_links : List (Nat × Nat) := [(2, 4), (2, 40), (10, 26), (16, 26), (16, 32), (38, 40)]
private def cp25_b1r : List (Nat × Refute) := []
private def cp25_b2r : List (Nat × Nat × Refute) := []
private def cp25_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp25_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true, .ok 1 0 true, .ok 3 4 true, .ok 4 4 true, .ok 3 0 false, .ok 3 4 true, .ok 4 0 false, .ok 3 0 false, .ok 5 10 false, .ok 6 10 false, .ok 6 0 true, .ok 5 0 true, .ok 5 0 true, .ok 5 10 false, .ok 4 6 true, .ok 7 6 true, .ok 4 6 true, .ok 4 0 false, .ok 7 0 false, .ok 4 0 false, .ok 7 8 true, .ok 7 8 true, .ok 7 0 false, .ok 7 0 false, .ok 8 6 false, .ok 6 6 true, .ok 6 0 false, .ok 8 0 true, .ok 6 6 true, .ok 6 0 false, .ok 8 22 false, .ok 8 0 true, .ok 8 22 false, .ok 8 0 true]

-- ConnPair 26: r=6, |C|=4, |wits|=17
private def cp26_b1 : Nat → Bool | 6 | 14 => true | _ => false
private def cp26_b2 (a b : Nat) : Bool :=
  match a with
  | 8 => b == 20
  | 20 => b == 8
  | _ => false
private def cp26_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 12, 24]
  | _ => []
private def cp26_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 12, 24]]
private def cp26_links : List (Nat × Nat) := [(2, 4), (2, 40), (10, 26), (16, 26), (16, 32), (38, 40), (12, 24), (12, 30), (18, 30)]
private def cp26_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 6 12)))]
private def cp26_b2r : List (Nat × Nat × Refute) := [(8, 20, (.forceB 8 8 16 (.split 20 (.doneA 20 20 2) (.doneB 20 8 12))))]
private def cp26_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp26_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true, .ok 1 0 true, .ok 3 0 false, .ok 3 12 true, .ok 3 0 true, .b2 2 24 4 12, .b2 0 22 0 34, .b2 10 18 10 30, .b2 0 22 0 34, .b2 2 24 4 12, .b2 12 32 16 24, .b2 0 8 12 34, .b2 0 20 12 20]

-- ConnPair 27: r=6, |C|=6, |wits|=31
private def cp27_b1 : Nat → Bool | 12 | 18 => true | _ => false
private def cp27_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 8 || b == 20
  | 8 => b == 6
  | 20 => b == 6
  | _ => false
private def cp27_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 14, 28]
  | 4 => [0, 2, 4, 6]
  | 5 => [0, 6, 16, 32]
  | _ => []
private def cp27_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 14, 28], [0, 2, 4, 6], [0, 6, 16, 32]]
private def cp27_links : List (Nat × Nat) := [(2, 4), (2, 40), (10, 26), (16, 26), (16, 32), (38, 40), (14, 28)]
private def cp27_b1r : List (Nat × Refute) := []
private def cp27_b2r : List (Nat × Nat × Refute) := [(6, 8, (.forceB 6 2 4 (.split 8 (.doneA 8 8 16) (.doneB 8 6 14)))), (6, 20, (.forceB 6 2 4 (.split 20 (.doneA 20 20 2) (.doneB 20 6 14))))]
private def cp27_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp27_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true, .ok 1 0 true, .ok 3 0 false, .ok 4 4 true, .b2 2 38 4 38, .ok 4 0 false, .ok 4 4 true, .b2 0 6 0 8, .ok 4 0 false, .ok 5 10 false, .b2 10 16 10 32, .b2 0 20 0 36, .ok 5 0 true, .ok 5 0 true, .ok 5 10 false, .b2 0 6 6 40, .b2 0 6 4 38, .b2 0 6 6 40, .b2 0 6 0 8, .b2 0 6 0 8, .b2 0 6 0 8, .b2 0 6 6 26, .b2 0 6 6 26, .b2 0 6 0 22, .b2 0 6 0 22, .b2 0 6 6 26, .b2 0 6 0 22]

-- ConnPair 28: r=7, |C|=6, |wits|=27
private def cp28_b1 : Nat → Bool | 2 | 4 | 10 | 14 | 16 => true | _ => false
private def cp28_b2 (_ _ : Nat) : Bool := false
private def cp28_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 12, 24]
  | 2 => [0, 6, 18, 30]
  | 3 => [0, 6, 12, 18, 30]
  | 4 => [0, 6, 12, 18, 24, 30]
  | 5 => [0, 6, 12, 18, 24, 30, 36]
  | _ => []
private def cp28_C : List (List Nat) := [[0], [0, 12, 24], [0, 6, 18, 30], [0, 6, 12, 18, 30], [0, 6, 12, 18, 24, 30], [0, 6, 12, 18, 24, 30, 36]]
private def cp28_links : List (Nat × Nat) := [(12, 24), (12, 30), (18, 30)]
private def cp28_b1r : List (Nat × Refute) := []
private def cp28_b2r : List (Nat × Nat × Refute) := []
private def cp28_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp28_wits : List StepWit := [.ok 1 0 false, .ok 1 12 true, .ok 1 0 true, .ok 2 24 false, .ok 3 12 false, .ok 2 0 true, .ok 2 24 false, .ok 3 12 true, .ok 2 0 true, .ok 4 0 false, .ok 3 0 false, .ok 3 6 true, .ok 4 6 true, .ok 3 6 true, .ok 3 0 false, .ok 4 0 false, .ok 4 18 true, .ok 5 0 false, .ok 5 0 false, .ok 4 0 false, .ok 4 18 true, .ok 5 0 false, .ok 5 0 false, .ok 5 0 false, .ok 5 0 false, .ok 5 0 false, .ok 5 0 false]

-- ConnPair 29: r=6, |C|=2, |wits|=1
private def cp29_b1 : Nat → Bool | 2 | 4 | 10 | 12 | 16 | 18 => true | _ => false
private def cp29_b2 (_ _ : Nat) : Bool := false
private def cp29_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 14, 28]
  | _ => []
private def cp29_C : List (List Nat) := [[0], [0, 14, 28]]
private def cp29_links : List (Nat × Nat) := [(14, 28)]
private def cp29_b1r : List (Nat × Refute) := []
private def cp29_b2r : List (Nat × Nat × Refute) := []
private def cp29_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp29_wits : List StepWit := [.ok 1 0 false]

-- ConnPair 30: r=6, |C|=5, |wits|=14
private def cp30_b1 : Nat → Bool | 2 | 4 | 12 | 18 => true | _ => false
private def cp30_b2 (_ _ : Nat) : Bool := false
private def cp30_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 14, 28]
  | 3 => [0, 6, 16, 32]
  | 4 => [0, 6, 16, 22, 32]
  | _ => []
private def cp30_C : List (List Nat) := [[0], [0, 10, 26], [0, 14, 28], [0, 6, 16, 32], [0, 6, 16, 22, 32]]
private def cp30_links : List (Nat × Nat) := [(10, 26), (14, 28), (16, 26), (16, 32)]
private def cp30_b1r : List (Nat × Refute) := []
private def cp30_b2r : List (Nat × Nat × Refute) := []
private def cp30_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp30_wits : List StepWit := [.ok 1 0 false, .ok 2 0 false, .ok 1 16 false, .ok 1 0 true, .ok 3 10 false, .ok 4 10 false, .ok 4 0 true, .ok 3 0 true, .ok 3 0 true, .ok 3 10 false, .ok 4 6 true, .ok 4 0 false, .ok 4 6 true, .ok 4 0 false]

-- ConnPair 31: r=6, |C|=4, |wits|=9
private def cp31_b1 : Nat → Bool | 6 | 8 | 14 | 20 => true | _ => false
private def cp31_b2 (_ _ : Nat) : Bool := false
private def cp31_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 12, 24]
  | 3 => [0, 10, 26]
  | _ => []
private def cp31_C : List (List Nat) := [[0], [0, 2, 4], [0, 12, 24], [0, 10, 26]]
private def cp31_links : List (Nat × Nat) := [(2, 4), (2, 40), (12, 24), (12, 30), (18, 30), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp31_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 6 12) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp31_b2r : List (Nat × Nat × Refute) := []
private def cp31_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp31_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 12 true, .ok 2 0 true, .ok 1 0 true, .ok 3 0 false, .ok 3 16 false, .ok 3 0 true]

-- ConnPair 32: r=6, |C|=4, |wits|=13
private def cp32_b1 : Nat → Bool | 2 | 4 | 12 | 14 | 18 => true | _ => false
private def cp32_b2 (_ _ : Nat) : Bool := false
private def cp32_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 6, 16, 32]
  | 3 => [0, 6, 16, 22, 32]
  | _ => []
private def cp32_C : List (List Nat) := [[0], [0, 10, 26], [0, 6, 16, 32], [0, 6, 16, 22, 32]]
private def cp32_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32)]
private def cp32_b1r : List (Nat × Refute) := []
private def cp32_b2r : List (Nat × Nat × Refute) := []
private def cp32_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp32_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 10 false, .ok 3 10 false, .ok 3 0 true, .ok 2 0 true, .ok 2 0 true, .ok 2 10 false, .ok 3 6 true, .ok 3 0 false, .ok 3 6 true, .ok 3 0 false]

-- ConnPair 33: r=6, |C|=5, |wits|=14
private def cp33_b1 : Nat → Bool | 10 | 12 | 16 | 18 => true | _ => false
private def cp33_b2 (_ _ : Nat) : Bool := false
private def cp33_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 2, 4, 6]
  | 4 => [0, 2, 4, 6, 8]
  | _ => []
private def cp33_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 2, 4, 6], [0, 2, 4, 6, 8]]
private def cp33_links : List (Nat × Nat) := [(2, 4), (2, 40), (14, 28), (38, 40)]
private def cp33_b1r : List (Nat × Refute) := []
private def cp33_b2r : List (Nat × Nat × Refute) := []
private def cp33_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp33_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 1 0 true, .ok 3 4 true, .ok 4 4 true, .ok 3 0 false, .ok 3 4 true, .ok 4 0 false, .ok 3 0 false, .ok 4 6 true, .ok 4 6 true, .ok 4 0 false, .ok 4 0 false]

-- ConnPair 34: r=6, |C|=4, |wits|=9
private def cp34_b1 : Nat → Bool | 6 | 8 | 14 | 20 => true | _ => false
private def cp34_b2 (_ _ : Nat) : Bool := false
private def cp34_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 12, 24]
  | _ => []
private def cp34_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 12, 24]]
private def cp34_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (12, 24), (12, 30), (16, 26), (16, 32), (18, 30)]
private def cp34_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 6 12))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp34_b2r : List (Nat × Nat × Refute) := []
private def cp34_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp34_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 3 0 false, .ok 3 12 true, .ok 2 16 false, .ok 2 0 true, .ok 3 0 true]

-- ConnPair 35: r=6, |C|=4, |wits|=13
private def cp35_b1 : Nat → Bool | 10 | 12 | 14 | 16 | 18 => true | _ => false
private def cp35_b2 (_ _ : Nat) : Bool := false
private def cp35_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 2, 4, 6]
  | 3 => [0, 2, 4, 6, 8]
  | _ => []
private def cp35_C : List (List Nat) := [[0], [0, 2, 4], [0, 2, 4, 6], [0, 2, 4, 6, 8]]
private def cp35_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40)]
private def cp35_b1r : List (Nat × Refute) := []
private def cp35_b2r : List (Nat × Nat × Refute) := []
private def cp35_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp35_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 4 true, .ok 3 4 true, .ok 2 0 false, .ok 2 4 true, .ok 3 0 false, .ok 2 0 false, .ok 3 6 true, .ok 3 6 true, .ok 3 0 false, .ok 3 0 false]

-- ConnPair 36: r=6, |C|=4, |wits|=7
private def cp36_b1 : Nat → Bool | 6 | 8 | 12 | 18 | 20 => true | _ => false
private def cp36_b2 (_ _ : Nat) : Bool := false
private def cp36_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 10, 26]
  | _ => []
private def cp36_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 10, 26]]
private def cp36_links : List (Nat × Nat) := [(2, 4), (2, 40), (14, 28), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp36_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp36_b2r : List (Nat × Nat × Refute) := []
private def cp36_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp36_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 1 0 true, .ok 3 0 false, .ok 3 16 false, .ok 3 0 true]

-- ConnPair 37: r=6, |C|=4, |wits|=7
private def cp37_b1 : Nat → Bool | 6 | 10 | 16 => true | _ => false
private def cp37_b2 (_ _ : Nat) : Bool := false
private def cp37_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 12, 24]
  | _ => []
private def cp37_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 12, 24]]
private def cp37_links : List (Nat × Nat) := [(2, 4), (2, 40), (14, 28), (38, 40), (12, 24), (12, 30), (18, 30)]
private def cp37_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 6 12)))]
private def cp37_b2r : List (Nat × Nat × Refute) := []
private def cp37_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp37_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 1 0 true, .ok 3 0 false, .ok 3 12 true, .ok 3 0 true]

-- ConnPair 38: r=6, |C|=3, |wits|=6
private def cp38_b1 : Nat → Bool | 2 | 4 | 6 | 14 => true | _ => false
private def cp38_b2 (_ _ : Nat) : Bool := false
private def cp38_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 12, 24]
  | _ => []
private def cp38_C : List (List Nat) := [[0], [0, 10, 26], [0, 12, 24]]
private def cp38_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32), (12, 24), (12, 30), (18, 30)]
private def cp38_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 10 16) (.doneB 6 6 12)))]
private def cp38_b2r : List (Nat × Nat × Refute) := []
private def cp38_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp38_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 0 false, .ok 2 12 true, .ok 2 0 true]

-- ConnPair 39: r=6, |C|=4, |wits|=7
private def cp39_b1 : Nat → Bool | 6 | 8 | 12 | 18 | 20 => true | _ => false
private def cp39_b2 (_ _ : Nat) : Bool := false
private def cp39_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 14, 28]
  | _ => []
private def cp39_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 14, 28]]
private def cp39_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (14, 28), (16, 26), (16, 32)]
private def cp39_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp39_b2r : List (Nat × Nat × Refute) := []
private def cp39_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp39_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 3 0 false, .ok 2 16 false, .ok 2 0 true]

-- ConnPair 40: r=6, |C|=3, |wits|=6
private def cp40_b1 : Nat → Bool | 6 | 10 | 14 | 16 => true | _ => false
private def cp40_b2 (_ _ : Nat) : Bool := false
private def cp40_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 12, 24]
  | _ => []
private def cp40_C : List (List Nat) := [[0], [0, 2, 4], [0, 12, 24]]
private def cp40_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (12, 24), (12, 30), (18, 30)]
private def cp40_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 6 12)))]
private def cp40_b2r : List (Nat × Nat × Refute) := []
private def cp40_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp40_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 2 12 true, .ok 2 0 true]

-- ConnPair 41: r=6, |C|=4, |wits|=7
private def cp41_b1 : Nat → Bool | 2 | 4 | 6 => true | _ => false
private def cp41_b2 (_ _ : Nat) : Bool := false
private def cp41_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 14, 28]
  | 3 => [0, 12, 24]
  | _ => []
private def cp41_C : List (List Nat) := [[0], [0, 10, 26], [0, 14, 28], [0, 12, 24]]
private def cp41_links : List (Nat × Nat) := [(10, 26), (14, 28), (16, 26), (16, 32), (12, 24), (12, 30), (18, 30)]
private def cp41_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 10 16) (.doneB 6 6 12)))]
private def cp41_b2r : List (Nat × Nat × Refute) := []
private def cp41_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp41_wits : List StepWit := [.ok 1 0 false, .ok 2 0 false, .ok 1 16 false, .ok 1 0 true, .ok 3 0 false, .ok 3 12 true, .ok 3 0 true]

-- ConnPair 42: r=6, |C|=3, |wits|=6
private def cp42_b1 : Nat → Bool | 6 | 8 | 12 | 14 | 18 | 20 => true | _ => false
private def cp42_b2 (_ _ : Nat) : Bool := false
private def cp42_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | _ => []
private def cp42_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26]]
private def cp42_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp42_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp42_b2r : List (Nat × Nat × Refute) := []
private def cp42_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp42_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true]

-- ConnPair 43: r=6, |C|=4, |wits|=7
private def cp43_b1 : Nat → Bool | 2 | 4 | 6 => true | _ => false
private def cp43_b2 (_ _ : Nat) : Bool := false
private def cp43_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 12, 24]
  | 3 => [0, 14, 28]
  | _ => []
private def cp43_C : List (List Nat) := [[0], [0, 10, 26], [0, 12, 24], [0, 14, 28]]
private def cp43_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32), (12, 24), (12, 30), (14, 28), (18, 30)]
private def cp43_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 10 16) (.doneB 6 6 12)))]
private def cp43_b2r : List (Nat × Nat × Refute) := []
private def cp43_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp43_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 0 false, .ok 2 12 true, .ok 3 0 false, .ok 2 0 true]

-- ConnPair 44: r=6, |C|=4, |wits|=14
private def cp44_b1 : Nat → Bool | 2 | 4 | 12 | 18 => true | _ => false
private def cp44_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 20
  | 20 => b == 6
  | _ => false
private def cp44_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 14, 28]
  | 3 => [0, 6, 16, 32]
  | _ => []
private def cp44_C : List (List Nat) := [[0], [0, 10, 26], [0, 14, 28], [0, 6, 16, 32]]
private def cp44_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32), (14, 28)]
private def cp44_b1r : List (Nat × Refute) := []
private def cp44_b2r : List (Nat × Nat × Refute) := [(6, 20, (.forceB 6 10 16 (.split 20 (.doneA 20 10 10) (.doneB 20 6 14))))]
private def cp44_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp44_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 0 false, .ok 3 10 false, .b2 10 16 10 32, .b2 0 20 0 36, .ok 3 0 true, .ok 3 0 true, .ok 3 10 false, .b2 0 6 6 26, .b2 0 6 0 22, .b2 0 6 6 26, .b2 0 6 0 22]

-- ConnPair 45: r=6, |C|=7, |wits|=32
private def cp45_b1 : Nat → Bool | 2 | 4 | 10 | 16 => true | _ => false
private def cp45_b2 (a b : Nat) : Bool :=
  match a with
  | 3 => b == 6
  | 6 => b == 3
  | _ => false
private def cp45_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 12, 27]
  | 2 => [0, 14, 28]
  | 3 => [0, 3, 15, 30]
  | 4 => [0, 3, 15, 18, 30]
  | 5 => [0, 1, 13, 14, 28]
  | 6 => [0, 3, 12, 15, 27, 30]
  | _ => []
private def cp45_C : List (List Nat) := [[0], [0, 12, 27], [0, 14, 28], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 1, 13, 14, 28], [0, 3, 12, 15, 27, 30]]
private def cp45_links : List (Nat × Nat) := [(12, 27), (14, 28), (15, 27), (15, 30)]
private def cp45_b1r : List (Nat × Refute) := []
private def cp45_b2r : List (Nat × Nat × Refute) := [(3, 6, (.forceA 3 12 15 (.split 6 (.doneA 6 3 3) (.doneB 6 6 12))))]
private def cp45_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp45_wits : List StepWit := [.ok 1 0 false, .ok 2 0 false, .ok 1 15 false, .ok 1 0 true, .ok 3 12 false, .ok 4 12 false, .ok 4 0 true, .ok 3 0 true, .ok 3 0 true, .ok 5 13 true, .ok 3 12 false, .ok 5 14 false, .ok 5 0 true, .ok 5 0 false, .ok 6 0 false, .ok 4 3 true, .ok 4 0 false, .ok 6 3 true, .ok 4 3 true, .ok 4 0 false, .b2 0 3 12 18, .ok 6 15 false, .ok 6 3 true, .ok 6 15 false, .ok 6 3 true, .b2 0 3 0 6, .b2 0 3 12 18, .b2 0 3 12 18, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 12 18]

-- ConnPair 46: r=6, |C|=7, |wits|=45
private def cp46_b1 : Nat → Bool | 12 | 15 => true | _ => false
private def cp46_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 8 || b == 18 || b == 20
  | 8 => b == 6
  | 18 => b == 6
  | 20 => b == 6
  | _ => false
private def cp46_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 14, 28]
  | 4 => [0, 2, 4, 6]
  | 5 => [0, 2, 4, 18, 28]
  | 6 => [0, 6, 16, 32]
  | _ => []
private def cp46_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 14, 28], [0, 2, 4, 6], [0, 2, 4, 18, 28], [0, 6, 16, 32]]
private def cp46_links : List (Nat × Nat) := [(2, 4), (2, 40), (10, 26), (16, 26), (16, 32), (38, 40), (14, 28)]
private def cp46_b1r : List (Nat × Refute) := []
private def cp46_b2r : List (Nat × Nat × Refute) := [(6, 8, (.forceB 6 2 4 (.split 8 (.doneA 8 8 16) (.doneB 8 6 14)))), (6, 18, (.forceB 6 2 4 (.split 18 (.doneA 18 2 16) (.doneB 18 18 6)))), (6, 20, (.forceB 6 2 4 (.split 20 (.doneA 20 20 2) (.doneB 20 6 14))))]
private def cp46_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp46_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true, .ok 1 0 true, .ok 3 0 false, .ok 4 4 true, .b2 2 10 4 10, .b2 2 38 4 38, .ok 4 0 false, .ok 5 0 false, .ok 4 4 true, .b2 0 6 0 8, .ok 4 0 false, .b2 0 20 0 36, .b2 2 10 4 10, .ok 6 10 false, .b2 10 16 10 32, .b2 0 20 0 36, .ok 6 0 true, .b2 0 6 0 8, .ok 5 24 false, .ok 6 0 true, .ok 6 10 false, .b2 0 6 6 40, .b2 0 6 2 10, .b2 0 6 4 38, .b2 0 6 6 40, .b2 0 6 0 8, .b2 0 6 0 8, .b2 0 6 0 8, .b2 0 6 0 22, .b2 0 18 4 10, .b2 0 18 0 36, .b2 0 18 22 28, .b2 0 18 18 24, .b2 0 6 6 26, .b2 0 6 6 26, .b2 0 6 6 40, .b2 0 6 0 8, .b2 0 6 0 22, .b2 0 6 0 22, .b2 0 6 6 26, .b2 0 6 0 22]

-- ConnPair 47: r=6, |C|=7, |wits|=32
private def cp47_b1 : Nat → Bool | 2 | 4 | 10 | 16 => true | _ => false
private def cp47_b2 (a b : Nat) : Bool :=
  match a with
  | 3 => b == 6
  | 6 => b == 3
  | _ => false
private def cp47_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 12, 27]
  | 2 => [0, 14, 28]
  | 3 => [0, 3, 15, 30]
  | 4 => [0, 3, 15, 18, 30]
  | 5 => [0, 1, 13, 14, 28]
  | 6 => [0, 3, 12, 15, 27, 30]
  | _ => []
private def cp47_C : List (List Nat) := [[0], [0, 12, 27], [0, 14, 28], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 1, 13, 14, 28], [0, 3, 12, 15, 27, 30]]
private def cp47_links : List (Nat × Nat) := [(12, 27), (15, 27), (15, 30), (14, 28)]
private def cp47_b1r : List (Nat × Refute) := []
private def cp47_b2r : List (Nat × Nat × Refute) := [(3, 6, (.forceB 3 12 15 (.split 6 (.doneA 6 6 12) (.doneB 6 3 3))))]
private def cp47_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp47_wits : List StepWit := [.ok 1 0 false, .ok 1 15 false, .ok 1 0 true, .ok 2 0 false, .ok 3 12 false, .ok 4 12 false, .ok 4 0 true, .ok 3 0 true, .ok 3 0 true, .ok 3 12 false, .ok 5 13 true, .ok 5 14 false, .ok 5 0 true, .ok 5 0 false, .ok 6 0 false, .ok 4 3 true, .ok 4 0 false, .ok 6 3 true, .ok 4 3 true, .ok 4 0 false, .b2 0 3 12 18, .ok 6 15 false, .ok 6 3 true, .ok 6 15 false, .ok 6 3 true, .b2 0 3 0 6, .b2 0 3 12 18, .b2 0 3 12 18, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 12 18]

-- ConnPair 48: r=6, |C|=5, |wits|=27
private def cp48_b1 : Nat → Bool | 2 | 4 | 10 | 14 | 16 => true | _ => false
private def cp48_b2 (a b : Nat) : Bool :=
  match a with
  | 3 => b == 6
  | 6 => b == 3
  | _ => false
private def cp48_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 12, 27]
  | 2 => [0, 3, 15, 30]
  | 3 => [0, 3, 15, 18, 30]
  | 4 => [0, 3, 12, 15, 27, 30]
  | _ => []
private def cp48_C : List (List Nat) := [[0], [0, 12, 27], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 3, 12, 15, 27, 30]]
private def cp48_links : List (Nat × Nat) := [(12, 27), (15, 27), (15, 30)]
private def cp48_b1r : List (Nat × Refute) := []
private def cp48_b2r : List (Nat × Nat × Refute) := [(3, 6, (.forceA 3 12 15 (.split 6 (.doneA 6 3 3) (.doneB 6 6 12))))]
private def cp48_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp48_wits : List StepWit := [.ok 1 0 false, .ok 1 15 false, .ok 1 0 true, .ok 2 12 false, .ok 3 12 false, .ok 3 0 true, .ok 2 0 true, .ok 2 0 true, .ok 2 12 false, .ok 4 0 false, .ok 3 3 true, .ok 3 0 false, .ok 4 3 true, .ok 3 3 true, .ok 3 0 false, .b2 0 3 12 18, .ok 4 15 false, .ok 4 3 true, .ok 4 15 false, .ok 4 3 true, .b2 0 3 0 6, .b2 0 3 12 18, .b2 0 3 12 18, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 3 39, .b2 0 3 12 18]

-- ConnPair 49: r=6, |C|=2, |wits|=1
private def cp49_b1 : Nat → Bool | 2 | 4 | 10 | 12 | 15 | 16 => true | _ => false
private def cp49_b2 (_ _ : Nat) : Bool := false
private def cp49_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 14, 28]
  | _ => []
private def cp49_C : List (List Nat) := [[0], [0, 14, 28]]
private def cp49_links : List (Nat × Nat) := [(14, 28)]
private def cp49_b1r : List (Nat × Refute) := []
private def cp49_b2r : List (Nat × Nat × Refute) := []
private def cp49_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp49_wits : List StepWit := [.ok 1 0 false]

-- ConnPair 50: r=6, |C|=5, |wits|=14
private def cp50_b1 : Nat → Bool | 2 | 4 | 12 | 15 => true | _ => false
private def cp50_b2 (_ _ : Nat) : Bool := false
private def cp50_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 14, 28]
  | 3 => [0, 6, 16, 32]
  | 4 => [0, 6, 16, 22, 32]
  | _ => []
private def cp50_C : List (List Nat) := [[0], [0, 10, 26], [0, 14, 28], [0, 6, 16, 32], [0, 6, 16, 22, 32]]
private def cp50_links : List (Nat × Nat) := [(10, 26), (14, 28), (16, 26), (16, 32)]
private def cp50_b1r : List (Nat × Refute) := []
private def cp50_b2r : List (Nat × Nat × Refute) := []
private def cp50_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp50_wits : List StepWit := [.ok 1 0 false, .ok 2 0 false, .ok 1 16 false, .ok 1 0 true, .ok 3 10 false, .ok 4 10 false, .ok 4 0 true, .ok 3 0 true, .ok 3 0 true, .ok 3 10 false, .ok 4 6 true, .ok 4 0 false, .ok 4 6 true, .ok 4 0 false]

-- ConnPair 51: r=6, |C|=7, |wits|=31
private def cp51_b1 : Nat → Bool | 6 | 8 | 13 | 14 | 20 => true | _ => false
private def cp51_b2 (a b : Nat) : Bool :=
  match a with
  | 1 => b == 11 || b == 17
  | 11 => b == 1
  | 17 => b == 1
  | _ => false
private def cp51_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 12, 27]
  | 3 => [0, 10, 26]
  | 4 => [0, 3, 15, 30]
  | 5 => [0, 3, 15, 18, 30]
  | 6 => [0, 3, 12, 15, 27, 30]
  | _ => []
private def cp51_C : List (List Nat) := [[0], [0, 2, 4], [0, 12, 27], [0, 10, 26], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 3, 12, 15, 27, 30]]
private def cp51_links : List (Nat × Nat) := [(2, 4), (2, 40), (12, 27), (15, 27), (15, 30), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp51_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 6 12) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (13, (.split 13 (.doneA 13 2 15) (.doneB 13 13 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp51_b2r : List (Nat × Nat × Refute) := [(1, 11, (.forceB 1 1 2 (.split 11 (.doneA 11 4 15) (.doneB 11 1 10)))), (1, 17, (.forceB 1 1 2 (.split 17 (.doneA 17 2 15) (.doneB 17 1 16))))]
private def cp51_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp51_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 2 15 false, .ok 2 0 true, .ok 1 0 true, .ok 3 0 false, .ok 3 16 false, .ok 3 0 true, .ok 4 12 false, .ok 5 12 false, .ok 5 0 true, .ok 4 0 true, .ok 4 0 true, .ok 4 12 false, .b2 0 11 11 12, .b2 0 1 0 11, .b2 0 1 0 17, .b2 10 27 26 27, .b2 0 25 25 26, .b2 0 11 0 41, .ok 6 0 false, .ok 5 3 true, .ok 5 0 false, .ok 6 3 true, .ok 5 3 true, .ok 5 0 false, .ok 6 15 false, .ok 6 3 true, .ok 6 15 false, .ok 6 3 true]

-- ConnPair 52: r=6, |C|=4, |wits|=13
private def cp52_b1 : Nat → Bool | 2 | 4 | 12 | 14 | 15 => true | _ => false
private def cp52_b2 (_ _ : Nat) : Bool := false
private def cp52_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 6, 16, 32]
  | 3 => [0, 6, 16, 22, 32]
  | _ => []
private def cp52_C : List (List Nat) := [[0], [0, 10, 26], [0, 6, 16, 32], [0, 6, 16, 22, 32]]
private def cp52_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32)]
private def cp52_b1r : List (Nat × Refute) := []
private def cp52_b2r : List (Nat × Nat × Refute) := []
private def cp52_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp52_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 10 false, .ok 3 10 false, .ok 3 0 true, .ok 2 0 true, .ok 2 0 true, .ok 2 10 false, .ok 3 6 true, .ok 3 0 false, .ok 3 6 true, .ok 3 0 false]

-- ConnPair 53: r=6, |C|=5, |wits|=14
private def cp53_b1 : Nat → Bool | 10 | 12 | 15 | 16 => true | _ => false
private def cp53_b2 (_ _ : Nat) : Bool := false
private def cp53_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 2, 4, 6]
  | 4 => [0, 2, 4, 6, 8]
  | _ => []
private def cp53_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 2, 4, 6], [0, 2, 4, 6, 8]]
private def cp53_links : List (Nat × Nat) := [(2, 4), (2, 40), (14, 28), (38, 40)]
private def cp53_b1r : List (Nat × Refute) := []
private def cp53_b2r : List (Nat × Nat × Refute) := []
private def cp53_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp53_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 1 0 true, .ok 3 4 true, .ok 4 4 true, .ok 3 0 false, .ok 3 4 true, .ok 4 0 false, .ok 3 0 false, .ok 4 6 true, .ok 4 6 true, .ok 4 0 false, .ok 4 0 false]

-- ConnPair 54: r=6, |C|=7, |wits|=31
private def cp54_b1 : Nat → Bool | 1 | 6 | 8 | 14 | 20 => true | _ => false
private def cp54_b2 (a b : Nat) : Bool :=
  match a with
  | 11 => b == 13
  | 13 => b == 11 || b == 17
  | 17 => b == 13
  | _ => false
private def cp54_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 12, 27]
  | 4 => [0, 3, 15, 30]
  | 5 => [0, 3, 15, 18, 30]
  | 6 => [0, 3, 12, 15, 27, 30]
  | _ => []
private def cp54_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 12, 27], [0, 3, 15, 30], [0, 3, 15, 18, 30], [0, 3, 12, 15, 27, 30]]
private def cp54_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (12, 27), (15, 27), (15, 30), (16, 26), (16, 32)]
private def cp54_b1r : List (Nat × Refute) := [(1, (.split 1 (.doneA 1 1 2) (.doneB 1 15 16))), (6, (.split 6 (.doneA 6 2 4) (.doneB 6 6 12))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp54_b2r : List (Nat × Nat × Refute) := [(11, 13, (.forceA 11 15 16 (.split 13 (.doneA 13 2 11) (.doneB 13 13 16)))), (13, 17, (.forceA 13 13 16 (.split 17 (.doneA 17 4 13) (.doneB 17 10 15))))]
private def cp54_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp54_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 3 0 false, .ok 3 15 false, .ok 3 0 true, .ok 2 16 false, .ok 2 0 true, .b2 2 15 2 27, .b2 0 17 0 29, .b2 0 31 2 31, .ok 4 12 false, .ok 5 12 false, .ok 5 0 true, .ok 4 0 true, .b2 0 29 0 31, .b2 0 25 0 29, .b2 0 25 12 25, .ok 4 0 true, .ok 4 12 false, .ok 6 0 false, .ok 5 3 true, .ok 5 0 false, .ok 6 3 true, .ok 5 3 true, .ok 5 0 false, .ok 6 15 false, .ok 6 3 true, .ok 6 15 false, .ok 6 3 true]

-- ConnPair 55: r=6, |C|=4, |wits|=13
private def cp55_b1 : Nat → Bool | 10 | 12 | 14 | 15 | 16 => true | _ => false
private def cp55_b2 (_ _ : Nat) : Bool := false
private def cp55_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 2, 4, 6]
  | 3 => [0, 2, 4, 6, 8]
  | _ => []
private def cp55_C : List (List Nat) := [[0], [0, 2, 4], [0, 2, 4, 6], [0, 2, 4, 6, 8]]
private def cp55_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40)]
private def cp55_b1r : List (Nat × Refute) := []
private def cp55_b2r : List (Nat × Nat × Refute) := []
private def cp55_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp55_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 4 true, .ok 3 4 true, .ok 2 0 false, .ok 2 4 true, .ok 3 0 false, .ok 2 0 false, .ok 3 6 true, .ok 3 6 true, .ok 3 0 false, .ok 3 0 false]

-- ConnPair 56: r=6, |C|=5, |wits|=9
private def cp56_b1 : Nat → Bool | 6 | 8 | 12 | 15 | 20 => true | _ => false
private def cp56_b2 (_ _ : Nat) : Bool := false
private def cp56_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 10, 26]
  | 4 => [0, 2, 4, 18, 28]
  | _ => []
private def cp56_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 10, 26], [0, 2, 4, 18, 28]]
private def cp56_links : List (Nat × Nat) := [(2, 4), (2, 40), (14, 28), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp56_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp56_b2r : List (Nat × Nat × Refute) := []
private def cp56_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp56_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 2 0 false, .ok 1 0 true, .ok 3 0 false, .ok 3 16 false, .ok 3 0 true, .ok 4 0 false, .ok 4 24 false]

-- ConnPair 57: r=6, |C|=5, |wits|=9
private def cp57_b1 : Nat → Bool | 6 | 8 | 12 | 15 | 20 => true | _ => false
private def cp57_b2 (_ _ : Nat) : Bool := false
private def cp57_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | 3 => [0, 14, 28]
  | 4 => [0, 2, 4, 18, 28]
  | _ => []
private def cp57_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26], [0, 14, 28], [0, 2, 4, 18, 28]]
private def cp57_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (14, 28), (16, 26), (16, 32)]
private def cp57_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp57_b2r : List (Nat × Nat × Refute) := []
private def cp57_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp57_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 3 0 false, .ok 2 16 false, .ok 2 0 true, .ok 4 0 false, .ok 4 24 false]

-- ConnPair 58: r=6, |C|=3, |wits|=6
private def cp58_b1 : Nat → Bool | 6 | 8 | 12 | 14 | 15 | 20 => true | _ => false
private def cp58_b2 (_ _ : Nat) : Bool := false
private def cp58_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 10, 26]
  | _ => []
private def cp58_C : List (List Nat) := [[0], [0, 2, 4], [0, 10, 26]]
private def cp58_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (10, 26), (16, 26), (16, 32)]
private def cp58_b1r : List (Nat × Refute) := [(6, (.split 6 (.doneA 6 2 4) (.doneB 6 10 16))), (8, (.split 8 (.doneA 8 4 4) (.doneB 8 8 16))), (20, (.split 20 (.doneA 20 20 2) (.doneB 20 10 10)))]
private def cp58_b2r : List (Nat × Nat × Refute) := []
private def cp58_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp58_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 2 16 false, .ok 2 0 true]

-- ConnPair 59: r=6, |C|=4, |wits|=14
private def cp59_b1 : Nat → Bool | 10 | 12 | 15 | 16 => true | _ => false
private def cp59_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 8
  | 8 => b == 6
  | _ => false
private def cp59_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2, 4]
  | 2 => [0, 14, 28]
  | 3 => [0, 2, 4, 6]
  | _ => []
private def cp59_C : List (List Nat) := [[0], [0, 2, 4], [0, 14, 28], [0, 2, 4, 6]]
private def cp59_links : List (Nat × Nat) := [(2, 4), (2, 40), (38, 40), (14, 28)]
private def cp59_b1r : List (Nat × Refute) := []
private def cp59_b2r : List (Nat × Nat × Refute) := [(6, 8, (.forceB 6 2 4 (.split 8 (.doneA 8 4 4) (.doneB 8 6 14))))]
private def cp59_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp59_wits : List StepWit := [.ok 1 0 false, .ok 1 2 true, .ok 1 0 true, .ok 2 0 false, .ok 3 4 true, .b2 2 38 4 38, .ok 3 0 false, .ok 3 4 true, .b2 0 6 0 8, .ok 3 0 false, .b2 0 6 6 40, .b2 0 6 6 40, .b2 0 6 0 8, .b2 0 6 0 8]

-- ConnPair 60: r=6, |C|=4, |wits|=14
private def cp60_b1 : Nat → Bool | 2 | 4 | 12 | 15 => true | _ => false
private def cp60_b2 (a b : Nat) : Bool :=
  match a with
  | 6 => b == 20
  | 20 => b == 6
  | _ => false
private def cp60_getC : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 10, 26]
  | 2 => [0, 14, 28]
  | 3 => [0, 6, 16, 32]
  | _ => []
private def cp60_C : List (List Nat) := [[0], [0, 10, 26], [0, 14, 28], [0, 6, 16, 32]]
private def cp60_links : List (Nat × Nat) := [(10, 26), (16, 26), (16, 32), (14, 28)]
private def cp60_b1r : List (Nat × Refute) := []
private def cp60_b2r : List (Nat × Nat × Refute) := [(6, 20, (.forceB 6 10 16 (.split 20 (.doneA 20 10 10) (.doneB 20 6 14))))]
private def cp60_b3r : List (Nat × Nat × Nat × Refute) := []
private def cp60_wits : List StepWit := [.ok 1 0 false, .ok 1 16 false, .ok 1 0 true, .ok 2 0 false, .ok 3 10 false, .b2 10 16 10 32, .b2 0 20 0 36, .ok 3 0 true, .ok 3 0 true, .ok 3 10 false, .b2 0 6 6 26, .b2 0 6 0 22, .b2 0 6 6 26, .b2 0 6 0 22]

structure ConnBundle where
  info : ConnMeta
  C : List (List Nat)
  links : List (Nat × Nat)
  b1 : Nat → Bool
  b2 : Nat → Nat → Bool
  getC : Nat → List Nat
  b1r : List (Nat × Refute)
  b2r : List (Nat × Nat × Refute)
  b3r : List (Nat × Nat × Nat × Refute)
  wits : List StepWit

def connBundle : Fin 61 → ConnBundle

  | ⟨0, _⟩ => ⟨connMetas[0]!, cp0_C, cp0_links, cp0_b1, cp0_b2, cp0_getC, cp0_b1r, cp0_b2r, cp0_b3r, cp0_wits⟩
  | ⟨1, _⟩ => ⟨connMetas[1]!, cp1_C, cp1_links, cp1_b1, cp1_b2, cp1_getC, cp1_b1r, cp1_b2r, cp1_b3r, cp1_wits⟩
  | ⟨2, _⟩ => ⟨connMetas[2]!, cp2_C, cp2_links, cp2_b1, cp2_b2, cp2_getC, cp2_b1r, cp2_b2r, cp2_b3r, cp2_wits⟩
  | ⟨3, _⟩ => ⟨connMetas[3]!, cp3_C, cp3_links, cp3_b1, cp3_b2, cp3_getC, cp3_b1r, cp3_b2r, cp3_b3r, cp3_wits⟩
  | ⟨4, _⟩ => ⟨connMetas[4]!, cp4_C, cp4_links, cp4_b1, cp4_b2, cp4_getC, cp4_b1r, cp4_b2r, cp4_b3r, cp4_wits⟩
  | ⟨5, _⟩ => ⟨connMetas[5]!, cp5_C, cp5_links, cp5_b1, cp5_b2, cp5_getC, cp5_b1r, cp5_b2r, cp5_b3r, cp5_wits⟩
  | ⟨6, _⟩ => ⟨connMetas[6]!, cp6_C, cp6_links, cp6_b1, cp6_b2, cp6_getC, cp6_b1r, cp6_b2r, cp6_b3r, cp6_wits⟩
  | ⟨7, _⟩ => ⟨connMetas[7]!, cp7_C, cp7_links, cp7_b1, cp7_b2, cp7_getC, cp7_b1r, cp7_b2r, cp7_b3r, cp7_wits⟩
  | ⟨8, _⟩ => ⟨connMetas[8]!, cp8_C, cp8_links, cp8_b1, cp8_b2, cp8_getC, cp8_b1r, cp8_b2r, cp8_b3r, cp8_wits⟩
  | ⟨9, _⟩ => ⟨connMetas[9]!, cp9_C, cp9_links, cp9_b1, cp9_b2, cp9_getC, cp9_b1r, cp9_b2r, cp9_b3r, cp9_wits⟩
  | ⟨10, _⟩ => ⟨connMetas[10]!, cp10_C, cp10_links, cp10_b1, cp10_b2, cp10_getC, cp10_b1r, cp10_b2r, cp10_b3r, cp10_wits⟩
  | ⟨11, _⟩ => ⟨connMetas[11]!, cp11_C, cp11_links, cp11_b1, cp11_b2, cp11_getC, cp11_b1r, cp11_b2r, cp11_b3r, cp11_wits⟩
  | ⟨12, _⟩ => ⟨connMetas[12]!, cp12_C, cp12_links, cp12_b1, cp12_b2, cp12_getC, cp12_b1r, cp12_b2r, cp12_b3r, cp12_wits⟩
  | ⟨13, _⟩ => ⟨connMetas[13]!, cp13_C, cp13_links, cp13_b1, cp13_b2, cp13_getC, cp13_b1r, cp13_b2r, cp13_b3r, cp13_wits⟩
  | ⟨14, _⟩ => ⟨connMetas[14]!, cp14_C, cp14_links, cp14_b1, cp14_b2, cp14_getC, cp14_b1r, cp14_b2r, cp14_b3r, cp14_wits⟩
  | ⟨15, _⟩ => ⟨connMetas[15]!, cp15_C, cp15_links, cp15_b1, cp15_b2, cp15_getC, cp15_b1r, cp15_b2r, cp15_b3r, cp15_wits⟩
  | ⟨16, _⟩ => ⟨connMetas[16]!, cp16_C, cp16_links, cp16_b1, cp16_b2, cp16_getC, cp16_b1r, cp16_b2r, cp16_b3r, cp16_wits⟩
  | ⟨17, _⟩ => ⟨connMetas[17]!, cp17_C, cp17_links, cp17_b1, cp17_b2, cp17_getC, cp17_b1r, cp17_b2r, cp17_b3r, cp17_wits⟩
  | ⟨18, _⟩ => ⟨connMetas[18]!, cp18_C, cp18_links, cp18_b1, cp18_b2, cp18_getC, cp18_b1r, cp18_b2r, cp18_b3r, cp18_wits⟩
  | ⟨19, _⟩ => ⟨connMetas[19]!, cp19_C, cp19_links, cp19_b1, cp19_b2, cp19_getC, cp19_b1r, cp19_b2r, cp19_b3r, cp19_wits⟩
  | ⟨20, _⟩ => ⟨connMetas[20]!, cp20_C, cp20_links, cp20_b1, cp20_b2, cp20_getC, cp20_b1r, cp20_b2r, cp20_b3r, cp20_wits⟩
  | ⟨21, _⟩ => ⟨connMetas[21]!, cp21_C, cp21_links, cp21_b1, cp21_b2, cp21_getC, cp21_b1r, cp21_b2r, cp21_b3r, cp21_wits⟩
  | ⟨22, _⟩ => ⟨connMetas[22]!, cp22_C, cp22_links, cp22_b1, cp22_b2, cp22_getC, cp22_b1r, cp22_b2r, cp22_b3r, cp22_wits⟩
  | ⟨23, _⟩ => ⟨connMetas[23]!, cp23_C, cp23_links, cp23_b1, cp23_b2, cp23_getC, cp23_b1r, cp23_b2r, cp23_b3r, cp23_wits⟩
  | ⟨24, _⟩ => ⟨connMetas[24]!, cp24_C, cp24_links, cp24_b1, cp24_b2, cp24_getC, cp24_b1r, cp24_b2r, cp24_b3r, cp24_wits⟩
  | ⟨25, _⟩ => ⟨connMetas[25]!, cp25_C, cp25_links, cp25_b1, cp25_b2, cp25_getC, cp25_b1r, cp25_b2r, cp25_b3r, cp25_wits⟩
  | ⟨26, _⟩ => ⟨connMetas[26]!, cp26_C, cp26_links, cp26_b1, cp26_b2, cp26_getC, cp26_b1r, cp26_b2r, cp26_b3r, cp26_wits⟩
  | ⟨27, _⟩ => ⟨connMetas[27]!, cp27_C, cp27_links, cp27_b1, cp27_b2, cp27_getC, cp27_b1r, cp27_b2r, cp27_b3r, cp27_wits⟩
  | ⟨28, _⟩ => ⟨connMetas[28]!, cp28_C, cp28_links, cp28_b1, cp28_b2, cp28_getC, cp28_b1r, cp28_b2r, cp28_b3r, cp28_wits⟩
  | ⟨29, _⟩ => ⟨connMetas[29]!, cp29_C, cp29_links, cp29_b1, cp29_b2, cp29_getC, cp29_b1r, cp29_b2r, cp29_b3r, cp29_wits⟩
  | ⟨30, _⟩ => ⟨connMetas[30]!, cp30_C, cp30_links, cp30_b1, cp30_b2, cp30_getC, cp30_b1r, cp30_b2r, cp30_b3r, cp30_wits⟩
  | ⟨31, _⟩ => ⟨connMetas[31]!, cp31_C, cp31_links, cp31_b1, cp31_b2, cp31_getC, cp31_b1r, cp31_b2r, cp31_b3r, cp31_wits⟩
  | ⟨32, _⟩ => ⟨connMetas[32]!, cp32_C, cp32_links, cp32_b1, cp32_b2, cp32_getC, cp32_b1r, cp32_b2r, cp32_b3r, cp32_wits⟩
  | ⟨33, _⟩ => ⟨connMetas[33]!, cp33_C, cp33_links, cp33_b1, cp33_b2, cp33_getC, cp33_b1r, cp33_b2r, cp33_b3r, cp33_wits⟩
  | ⟨34, _⟩ => ⟨connMetas[34]!, cp34_C, cp34_links, cp34_b1, cp34_b2, cp34_getC, cp34_b1r, cp34_b2r, cp34_b3r, cp34_wits⟩
  | ⟨35, _⟩ => ⟨connMetas[35]!, cp35_C, cp35_links, cp35_b1, cp35_b2, cp35_getC, cp35_b1r, cp35_b2r, cp35_b3r, cp35_wits⟩
  | ⟨36, _⟩ => ⟨connMetas[36]!, cp36_C, cp36_links, cp36_b1, cp36_b2, cp36_getC, cp36_b1r, cp36_b2r, cp36_b3r, cp36_wits⟩
  | ⟨37, _⟩ => ⟨connMetas[37]!, cp37_C, cp37_links, cp37_b1, cp37_b2, cp37_getC, cp37_b1r, cp37_b2r, cp37_b3r, cp37_wits⟩
  | ⟨38, _⟩ => ⟨connMetas[38]!, cp38_C, cp38_links, cp38_b1, cp38_b2, cp38_getC, cp38_b1r, cp38_b2r, cp38_b3r, cp38_wits⟩
  | ⟨39, _⟩ => ⟨connMetas[39]!, cp39_C, cp39_links, cp39_b1, cp39_b2, cp39_getC, cp39_b1r, cp39_b2r, cp39_b3r, cp39_wits⟩
  | ⟨40, _⟩ => ⟨connMetas[40]!, cp40_C, cp40_links, cp40_b1, cp40_b2, cp40_getC, cp40_b1r, cp40_b2r, cp40_b3r, cp40_wits⟩
  | ⟨41, _⟩ => ⟨connMetas[41]!, cp41_C, cp41_links, cp41_b1, cp41_b2, cp41_getC, cp41_b1r, cp41_b2r, cp41_b3r, cp41_wits⟩
  | ⟨42, _⟩ => ⟨connMetas[42]!, cp42_C, cp42_links, cp42_b1, cp42_b2, cp42_getC, cp42_b1r, cp42_b2r, cp42_b3r, cp42_wits⟩
  | ⟨43, _⟩ => ⟨connMetas[43]!, cp43_C, cp43_links, cp43_b1, cp43_b2, cp43_getC, cp43_b1r, cp43_b2r, cp43_b3r, cp43_wits⟩
  | ⟨44, _⟩ => ⟨connMetas[44]!, cp44_C, cp44_links, cp44_b1, cp44_b2, cp44_getC, cp44_b1r, cp44_b2r, cp44_b3r, cp44_wits⟩
  | ⟨45, _⟩ => ⟨connMetas[45]!, cp45_C, cp45_links, cp45_b1, cp45_b2, cp45_getC, cp45_b1r, cp45_b2r, cp45_b3r, cp45_wits⟩
  | ⟨46, _⟩ => ⟨connMetas[46]!, cp46_C, cp46_links, cp46_b1, cp46_b2, cp46_getC, cp46_b1r, cp46_b2r, cp46_b3r, cp46_wits⟩
  | ⟨47, _⟩ => ⟨connMetas[47]!, cp47_C, cp47_links, cp47_b1, cp47_b2, cp47_getC, cp47_b1r, cp47_b2r, cp47_b3r, cp47_wits⟩
  | ⟨48, _⟩ => ⟨connMetas[48]!, cp48_C, cp48_links, cp48_b1, cp48_b2, cp48_getC, cp48_b1r, cp48_b2r, cp48_b3r, cp48_wits⟩
  | ⟨49, _⟩ => ⟨connMetas[49]!, cp49_C, cp49_links, cp49_b1, cp49_b2, cp49_getC, cp49_b1r, cp49_b2r, cp49_b3r, cp49_wits⟩
  | ⟨50, _⟩ => ⟨connMetas[50]!, cp50_C, cp50_links, cp50_b1, cp50_b2, cp50_getC, cp50_b1r, cp50_b2r, cp50_b3r, cp50_wits⟩
  | ⟨51, _⟩ => ⟨connMetas[51]!, cp51_C, cp51_links, cp51_b1, cp51_b2, cp51_getC, cp51_b1r, cp51_b2r, cp51_b3r, cp51_wits⟩
  | ⟨52, _⟩ => ⟨connMetas[52]!, cp52_C, cp52_links, cp52_b1, cp52_b2, cp52_getC, cp52_b1r, cp52_b2r, cp52_b3r, cp52_wits⟩
  | ⟨53, _⟩ => ⟨connMetas[53]!, cp53_C, cp53_links, cp53_b1, cp53_b2, cp53_getC, cp53_b1r, cp53_b2r, cp53_b3r, cp53_wits⟩
  | ⟨54, _⟩ => ⟨connMetas[54]!, cp54_C, cp54_links, cp54_b1, cp54_b2, cp54_getC, cp54_b1r, cp54_b2r, cp54_b3r, cp54_wits⟩
  | ⟨55, _⟩ => ⟨connMetas[55]!, cp55_C, cp55_links, cp55_b1, cp55_b2, cp55_getC, cp55_b1r, cp55_b2r, cp55_b3r, cp55_wits⟩
  | ⟨56, _⟩ => ⟨connMetas[56]!, cp56_C, cp56_links, cp56_b1, cp56_b2, cp56_getC, cp56_b1r, cp56_b2r, cp56_b3r, cp56_wits⟩
  | ⟨57, _⟩ => ⟨connMetas[57]!, cp57_C, cp57_links, cp57_b1, cp57_b2, cp57_getC, cp57_b1r, cp57_b2r, cp57_b3r, cp57_wits⟩
  | ⟨58, _⟩ => ⟨connMetas[58]!, cp58_C, cp58_links, cp58_b1, cp58_b2, cp58_getC, cp58_b1r, cp58_b2r, cp58_b3r, cp58_wits⟩
  | ⟨59, _⟩ => ⟨connMetas[59]!, cp59_C, cp59_links, cp59_b1, cp59_b2, cp59_getC, cp59_b1r, cp59_b2r, cp59_b3r, cp59_wits⟩
  | ⟨60, _⟩ => ⟨connMetas[60]!, cp60_C, cp60_links, cp60_b1, cp60_b2, cp60_getC, cp60_b1r, cp60_b2r, cp60_b3r, cp60_wits⟩
  | ⟨_ + 61, h⟩ => absurd h (by omega)

def checkConnBundle (b : ConnBundle) : Bool :=
  checkConnHead b.info.Fa b.info.Fb b.info.r b.C b.links b.b1r b.b2r b.b3r &&
  ((List.range' 1 21).all fun d => !(b.b1 d) || b.info.Fother.elem d || b.b1r.any (fun (d', _) => d' == d)) &&
  ((List.range' 1 21).all fun d1 => (List.range' 1 21).all fun d2 =>
    !(b.b2 d1 d2) || b.b2r.any (fun (x, y, _) => (x == d1 && y == d2) || (x == d2 && y == d1))) &&
  ((List.range b.C.length).all fun i => b.C[i]? == some (b.getC i)) &&
  checkConnSteps b.b1 b.b2 b.b3r b.getC b.links b.C b.wits

private theorem cert_connPair_0 : checkConnBundle (connBundle ⟨0, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_1 : checkConnBundle (connBundle ⟨1, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_2 : checkConnBundle (connBundle ⟨2, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_3 : checkConnBundle (connBundle ⟨3, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_4 : checkConnBundle (connBundle ⟨4, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_5 : checkConnBundle (connBundle ⟨5, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_6 : checkConnBundle (connBundle ⟨6, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_7 : checkConnBundle (connBundle ⟨7, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_8 : checkConnBundle (connBundle ⟨8, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_9 : checkConnBundle (connBundle ⟨9, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_10 : checkConnBundle (connBundle ⟨10, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_11 : checkConnBundle (connBundle ⟨11, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_12 : checkConnBundle (connBundle ⟨12, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_13 : checkConnBundle (connBundle ⟨13, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_14 : checkConnBundle (connBundle ⟨14, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_15 : checkConnBundle (connBundle ⟨15, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_16 : checkConnBundle (connBundle ⟨16, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_17 : checkConnBundle (connBundle ⟨17, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_18 : checkConnBundle (connBundle ⟨18, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_19 : checkConnBundle (connBundle ⟨19, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_20 : checkConnBundle (connBundle ⟨20, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_21 : checkConnBundle (connBundle ⟨21, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_22 : checkConnBundle (connBundle ⟨22, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_23 : checkConnBundle (connBundle ⟨23, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_24 : checkConnBundle (connBundle ⟨24, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_25 : checkConnBundle (connBundle ⟨25, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_26 : checkConnBundle (connBundle ⟨26, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_27 : checkConnBundle (connBundle ⟨27, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_28 : checkConnBundle (connBundle ⟨28, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_29 : checkConnBundle (connBundle ⟨29, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_30 : checkConnBundle (connBundle ⟨30, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_31 : checkConnBundle (connBundle ⟨31, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_32 : checkConnBundle (connBundle ⟨32, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_33 : checkConnBundle (connBundle ⟨33, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_34 : checkConnBundle (connBundle ⟨34, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_35 : checkConnBundle (connBundle ⟨35, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_36 : checkConnBundle (connBundle ⟨36, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_37 : checkConnBundle (connBundle ⟨37, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_38 : checkConnBundle (connBundle ⟨38, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_39 : checkConnBundle (connBundle ⟨39, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_40 : checkConnBundle (connBundle ⟨40, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_41 : checkConnBundle (connBundle ⟨41, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_42 : checkConnBundle (connBundle ⟨42, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_43 : checkConnBundle (connBundle ⟨43, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_44 : checkConnBundle (connBundle ⟨44, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_45 : checkConnBundle (connBundle ⟨45, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_46 : checkConnBundle (connBundle ⟨46, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_47 : checkConnBundle (connBundle ⟨47, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_48 : checkConnBundle (connBundle ⟨48, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_49 : checkConnBundle (connBundle ⟨49, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_50 : checkConnBundle (connBundle ⟨50, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_51 : checkConnBundle (connBundle ⟨51, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_52 : checkConnBundle (connBundle ⟨52, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_53 : checkConnBundle (connBundle ⟨53, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_54 : checkConnBundle (connBundle ⟨54, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_55 : checkConnBundle (connBundle ⟨55, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_56 : checkConnBundle (connBundle ⟨56, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_57 : checkConnBundle (connBundle ⟨57, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_58 : checkConnBundle (connBundle ⟨58, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_59 : checkConnBundle (connBundle ⟨59, by decide⟩) = true := by decide +kernel
private theorem cert_connPair_60 : checkConnBundle (connBundle ⟨60, by decide⟩) = true := by decide +kernel

theorem cert_all_connBundles (i : Fin 61) : checkConnBundle (connBundle i) = true := by
  match i with

  | ⟨0, _⟩ => exact cert_connPair_0
  | ⟨1, _⟩ => exact cert_connPair_1
  | ⟨2, _⟩ => exact cert_connPair_2
  | ⟨3, _⟩ => exact cert_connPair_3
  | ⟨4, _⟩ => exact cert_connPair_4
  | ⟨5, _⟩ => exact cert_connPair_5
  | ⟨6, _⟩ => exact cert_connPair_6
  | ⟨7, _⟩ => exact cert_connPair_7
  | ⟨8, _⟩ => exact cert_connPair_8
  | ⟨9, _⟩ => exact cert_connPair_9
  | ⟨10, _⟩ => exact cert_connPair_10
  | ⟨11, _⟩ => exact cert_connPair_11
  | ⟨12, _⟩ => exact cert_connPair_12
  | ⟨13, _⟩ => exact cert_connPair_13
  | ⟨14, _⟩ => exact cert_connPair_14
  | ⟨15, _⟩ => exact cert_connPair_15
  | ⟨16, _⟩ => exact cert_connPair_16
  | ⟨17, _⟩ => exact cert_connPair_17
  | ⟨18, _⟩ => exact cert_connPair_18
  | ⟨19, _⟩ => exact cert_connPair_19
  | ⟨20, _⟩ => exact cert_connPair_20
  | ⟨21, _⟩ => exact cert_connPair_21
  | ⟨22, _⟩ => exact cert_connPair_22
  | ⟨23, _⟩ => exact cert_connPair_23
  | ⟨24, _⟩ => exact cert_connPair_24
  | ⟨25, _⟩ => exact cert_connPair_25
  | ⟨26, _⟩ => exact cert_connPair_26
  | ⟨27, _⟩ => exact cert_connPair_27
  | ⟨28, _⟩ => exact cert_connPair_28
  | ⟨29, _⟩ => exact cert_connPair_29
  | ⟨30, _⟩ => exact cert_connPair_30
  | ⟨31, _⟩ => exact cert_connPair_31
  | ⟨32, _⟩ => exact cert_connPair_32
  | ⟨33, _⟩ => exact cert_connPair_33
  | ⟨34, _⟩ => exact cert_connPair_34
  | ⟨35, _⟩ => exact cert_connPair_35
  | ⟨36, _⟩ => exact cert_connPair_36
  | ⟨37, _⟩ => exact cert_connPair_37
  | ⟨38, _⟩ => exact cert_connPair_38
  | ⟨39, _⟩ => exact cert_connPair_39
  | ⟨40, _⟩ => exact cert_connPair_40
  | ⟨41, _⟩ => exact cert_connPair_41
  | ⟨42, _⟩ => exact cert_connPair_42
  | ⟨43, _⟩ => exact cert_connPair_43
  | ⟨44, _⟩ => exact cert_connPair_44
  | ⟨45, _⟩ => exact cert_connPair_45
  | ⟨46, _⟩ => exact cert_connPair_46
  | ⟨47, _⟩ => exact cert_connPair_47
  | ⟨48, _⟩ => exact cert_connPair_48
  | ⟨49, _⟩ => exact cert_connPair_49
  | ⟨50, _⟩ => exact cert_connPair_50
  | ⟨51, _⟩ => exact cert_connPair_51
  | ⟨52, _⟩ => exact cert_connPair_52
  | ⟨53, _⟩ => exact cert_connPair_53
  | ⟨54, _⟩ => exact cert_connPair_54
  | ⟨55, _⟩ => exact cert_connPair_55
  | ⟨56, _⟩ => exact cert_connPair_56
  | ⟨57, _⟩ => exact cert_connPair_57
  | ⟨58, _⟩ => exact cert_connPair_58
  | ⟨59, _⟩ => exact cert_connPair_59
  | ⟨60, _⟩ => exact cert_connPair_60
  | ⟨_ + 61, h⟩ => omega

/-! ### Part C.4: 34-Partition Pair Method Table & Final `< 546` Bound Check -/

inductive PairMethod where
  | clean
  | triv (cap : Nat)
  | deg (cap dA dB : Nat) (idxA idxB : Option Nat)
  | conn (cap : Nat) (connIdx : Fin 61) (swapped : Bool)

def partPairMethods : List (List (Nat × Nat × PairMethod)) := [

  [(0, 1, .deg 9 4 4 (some 0) (some 1)), (0, 2, .deg 8 4 3 (some 2) none), (0, 3, .deg 8 4 3 (some 2) none), (0, 4, .deg 8 4 3 (some 2) none), (1, 2, .conn 6 ⟨0, by decide⟩ true), (1, 3, .conn 6 ⟨0, by decide⟩ true), (1, 4, .conn 6 ⟨0, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 3) (some 4)), (0, 2, .deg 8 4 3 (some 5) none), (0, 3, .deg 8 4 3 (some 5) none), (0, 4, .deg 8 4 3 (some 5) none), (1, 2, .deg 7 3 3 (some 6) none), (1, 3, .deg 7 3 3 (some 6) none), (1, 4, .conn 6 ⟨1, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 7) (some 8)), (0, 2, .deg 8 4 3 (some 9) none), (0, 3, .deg 8 4 3 (some 9) none), (0, 4, .deg 8 4 3 (some 9) none), (1, 2, .deg 7 3 3 (some 10) none), (1, 3, .deg 7 3 3 (some 10) none), (1, 4, .conn 6 ⟨2, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 11) (some 12)), (0, 2, .deg 8 4 3 (some 13) (some 14)), (0, 3, .deg 8 4 3 (some 9) none), (0, 4, .deg 8 4 3 (some 9) none), (1, 2, .deg 7 3 3 (some 15) (some 16)), (1, 3, .conn 6 ⟨1, by decide⟩ true), (1, 4, .conn 6 ⟨1, by decide⟩ true), (2, 3, .conn 6 ⟨3, by decide⟩ true), (2, 4, .conn 6 ⟨3, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 17) (some 18)), (0, 2, .deg 8 4 3 (some 19) none), (0, 3, .deg 8 4 3 (some 19) none), (0, 4, .deg 8 4 3 (some 19) none), (1, 2, .conn 6 ⟨4, by decide⟩ true), (1, 3, .conn 6 ⟨4, by decide⟩ true), (1, 4, .conn 6 ⟨4, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨5, by decide⟩ false), (0, 2, .deg 8 4 3 (some 20) (some 21)), (0, 3, .deg 8 4 3 (some 19) none), (0, 4, .deg 8 4 3 (some 19) none), (1, 2, .deg 8 4 3 (some 22) (some 23)), (1, 3, .conn 6 ⟨6, by decide⟩ true), (1, 4, .conn 6 ⟨6, by decide⟩ true), (2, 3, .conn 6 ⟨7, by decide⟩ true), (2, 4, .conn 6 ⟨7, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨8, by decide⟩ false), (0, 2, .deg 8 4 3 (some 24) none), (0, 3, .deg 8 4 3 (some 24) none), (0, 4, .deg 8 4 3 (some 24) none), (1, 2, .conn 6 ⟨9, by decide⟩ true), (1, 3, .conn 6 ⟨9, by decide⟩ true), (1, 4, .conn 6 ⟨9, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 25) (some 26)), (0, 2, .deg 8 4 3 (some 27) none), (0, 3, .deg 8 4 3 (some 27) none), (0, 4, .deg 8 4 3 (some 27) none), (1, 2, .conn 6 ⟨10, by decide⟩ true), (1, 3, .conn 6 ⟨10, by decide⟩ true), (1, 4, .conn 6 ⟨10, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 28) (some 29)), (0, 2, .deg 8 4 3 (some 30) none), (0, 3, .deg 8 4 3 (some 30) none), (0, 4, .deg 8 4 3 (some 30) none), (1, 2, .deg 7 3 3 (some 31) none), (1, 3, .conn 6 ⟨11, by decide⟩ true), (1, 4, .conn 6 ⟨11, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 8 ⟨12, by decide⟩ false), (0, 2, .deg 8 4 3 (some 32) (some 33)), (0, 3, .deg 8 4 3 (some 30) none), (0, 4, .deg 8 4 3 (some 30) none), (1, 2, .conn 6 ⟨13, by decide⟩ false), (1, 3, .conn 6 ⟨10, by decide⟩ true), (1, 4, .conn 6 ⟨10, by decide⟩ true), (2, 3, .conn 6 ⟨14, by decide⟩ true), (2, 4, .conn 6 ⟨14, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 34) (some 35)), (0, 2, .deg 8 4 3 (some 36) none), (0, 3, .deg 8 4 3 (some 36) none), (0, 4, .conn 6 ⟨16, by decide⟩ true), (1, 2, .conn 6 ⟨15, by decide⟩ true), (1, 3, .conn 6 ⟨15, by decide⟩ true), (1, 4, .conn 6 ⟨15, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 37) (some 38)), (0, 2, .deg 9 4 4 (some 39) (some 40)), (0, 3, .conn 6 ⟨16, by decide⟩ true), (0, 4, .conn 6 ⟨16, by decide⟩ true), (1, 2, .conn 6 ⟨17, by decide⟩ false), (1, 3, .conn 6 ⟨18, by decide⟩ true), (1, 4, .conn 6 ⟨18, by decide⟩ true), (2, 3, .conn 6 ⟨19, by decide⟩ true), (2, 4, .conn 6 ⟨19, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 41) (some 42)), (0, 2, .deg 8 4 3 (some 43) none), (0, 3, .deg 8 4 3 (some 43) none), (0, 4, .deg 8 4 3 (some 43) none), (1, 2, .conn 6 ⟨20, by decide⟩ true), (1, 3, .conn 6 ⟨20, by decide⟩ true), (1, 4, .conn 6 ⟨20, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 44) (some 45)), (0, 2, .deg 9 4 4 (some 46) (some 47)), (0, 3, .conn 7 ⟨22, by decide⟩ true), (0, 4, .conn 7 ⟨22, by decide⟩ true), (1, 2, .conn 6 ⟨21, by decide⟩ false), (1, 3, .conn 6 ⟨18, by decide⟩ true), (1, 4, .conn 6 ⟨18, by decide⟩ true), (2, 3, .conn 6 ⟨23, by decide⟩ true), (2, 4, .conn 6 ⟨23, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 48) (some 49)), (0, 2, .deg 8 4 3 (some 50) none), (0, 3, .deg 8 4 3 (some 50) none), (0, 4, .conn 6 ⟨25, by decide⟩ true), (1, 2, .conn 7 ⟨24, by decide⟩ true), (1, 3, .conn 7 ⟨24, by decide⟩ true), (1, 4, .conn 7 ⟨24, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨26, by decide⟩ false), (0, 2, .conn 6 ⟨27, by decide⟩ false), (0, 3, .deg 8 4 3 (some 50) none), (0, 4, .deg 8 4 3 (some 50) none), (1, 2, .deg 8 4 3 (some 51) (some 52)), (1, 3, .conn 7 ⟨28, by decide⟩ true), (1, 4, .conn 7 ⟨28, by decide⟩ true), (2, 3, .conn 6 ⟨29, by decide⟩ true), (2, 4, .conn 6 ⟨29, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 53) (some 54)), (0, 2, .deg 8 4 3 (some 55) none), (0, 3, .deg 8 4 3 (some 55) none), (0, 4, .deg 8 4 3 (some 55) none), (1, 2, .conn 6 ⟨30, by decide⟩ true), (1, 3, .conn 6 ⟨30, by decide⟩ true), (1, 4, .conn 6 ⟨30, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨31, by decide⟩ false), (0, 2, .deg 8 4 3 (some 56) (some 57)), (0, 3, .deg 8 4 3 (some 55) none), (0, 4, .deg 8 4 3 (some 55) none), (1, 2, .deg 8 4 3 (some 58) (some 59)), (1, 3, .conn 6 ⟨32, by decide⟩ true), (1, 4, .conn 6 ⟨32, by decide⟩ true), (2, 3, .conn 6 ⟨29, by decide⟩ true), (2, 4, .conn 6 ⟨29, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 60) (some 61)), (0, 2, .conn 6 ⟨33, by decide⟩ true), (0, 3, .conn 6 ⟨33, by decide⟩ true), (0, 4, .conn 6 ⟨33, by decide⟩ true), (1, 2, .deg 8 4 3 (some 62) none), (1, 3, .deg 8 4 3 (some 62) none), (1, 4, .deg 8 4 3 (some 62) none), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨34, by decide⟩ false), (0, 2, .deg 8 4 3 (some 63) (some 64)), (0, 3, .conn 6 ⟨35, by decide⟩ true), (0, 4, .conn 6 ⟨35, by decide⟩ true), (1, 2, .deg 8 4 3 (some 65) (some 66)), (1, 3, .deg 8 4 3 (some 62) none), (1, 4, .deg 8 4 3 (some 62) none), (2, 3, .conn 6 ⟨29, by decide⟩ true), (2, 4, .conn 6 ⟨29, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨36, by decide⟩ false), (0, 2, .conn 6 ⟨37, by decide⟩ false), (0, 3, .deg 8 4 3 (some 67) none), (0, 4, .deg 8 4 3 (some 67) none), (1, 2, .conn 6 ⟨38, by decide⟩ false), (1, 3, .conn 6 ⟨32, by decide⟩ true), (1, 4, .conn 6 ⟨32, by decide⟩ true), (2, 3, .triv 8), (2, 4, .triv 8), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨39, by decide⟩ false), (0, 2, .conn 6 ⟨40, by decide⟩ false), (0, 3, .conn 6 ⟨35, by decide⟩ true), (0, 4, .conn 6 ⟨35, by decide⟩ true), (1, 2, .conn 6 ⟨41, by decide⟩ false), (1, 3, .deg 8 4 3 (some 68) none), (1, 4, .deg 8 4 3 (some 68) none), (2, 3, .triv 8), (2, 4, .triv 8), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨42, by decide⟩ false), (0, 2, .deg 9 4 4 (some 69) (some 70)), (0, 3, .conn 6 ⟨35, by decide⟩ true), (0, 4, .conn 6 ⟨35, by decide⟩ true), (1, 2, .conn 6 ⟨43, by decide⟩ false), (1, 3, .conn 6 ⟨32, by decide⟩ true), (1, 4, .conn 6 ⟨32, by decide⟩ true), (2, 3, .deg 8 4 3 (some 71) none), (2, 4, .deg 8 4 3 (some 71) none), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨42, by decide⟩ false), (0, 2, .conn 6 ⟨40, by decide⟩ false), (0, 3, .deg 8 4 3 (some 63) (some 64)), (0, 4, .conn 6 ⟨35, by decide⟩ true), (1, 2, .conn 6 ⟨38, by decide⟩ false), (1, 3, .conn 6 ⟨44, by decide⟩ false), (1, 4, .conn 6 ⟨32, by decide⟩ true), (2, 3, .deg 8 4 3 (some 51) (some 52)), (2, 4, .triv 8), (3, 4, .triv 7)],
  [(0, 1, .deg 9 4 4 (some 72) (some 73)), (0, 2, .deg 8 4 3 (some 74) none), (0, 3, .deg 8 4 3 (some 74) none), (0, 4, .deg 8 4 3 (some 74) none), (1, 2, .conn 6 ⟨45, by decide⟩ true), (1, 3, .conn 6 ⟨45, by decide⟩ true), (1, 4, .conn 6 ⟨45, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 75) (some 76)), (0, 2, .conn 6 ⟨46, by decide⟩ false), (0, 3, .deg 8 4 3 (some 74) none), (0, 4, .deg 8 4 3 (some 74) none), (1, 2, .conn 6 ⟨47, by decide⟩ false), (1, 3, .conn 6 ⟨48, by decide⟩ true), (1, 4, .conn 6 ⟨48, by decide⟩ true), (2, 3, .triv 7), (2, 4, .conn 6 ⟨49, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 77) (some 78)), (0, 2, .deg 8 4 3 (some 79) none), (0, 3, .deg 8 4 3 (some 79) none), (0, 4, .deg 8 4 3 (some 79) none), (1, 2, .conn 6 ⟨50, by decide⟩ true), (1, 3, .conn 6 ⟨50, by decide⟩ true), (1, 4, .conn 6 ⟨50, by decide⟩ true), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨51, by decide⟩ false), (0, 2, .deg 8 4 3 (some 80) (some 81)), (0, 3, .deg 8 4 3 (some 79) none), (0, 4, .deg 8 4 3 (some 79) none), (1, 2, .deg 8 4 3 (some 82) (some 83)), (1, 3, .conn 6 ⟨52, by decide⟩ true), (1, 4, .conn 6 ⟨52, by decide⟩ true), (2, 3, .conn 6 ⟨49, by decide⟩ true), (2, 4, .conn 6 ⟨49, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .deg 9 4 4 (some 84) (some 85)), (0, 2, .conn 6 ⟨53, by decide⟩ true), (0, 3, .conn 6 ⟨53, by decide⟩ true), (0, 4, .conn 6 ⟨53, by decide⟩ true), (1, 2, .deg 8 4 3 (some 86) none), (1, 3, .deg 8 4 3 (some 86) none), (1, 4, .deg 8 4 3 (some 86) none), (2, 3, .clean), (2, 4, .clean), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨54, by decide⟩ false), (0, 2, .deg 8 4 3 (some 87) (some 88)), (0, 3, .conn 6 ⟨55, by decide⟩ true), (0, 4, .conn 6 ⟨55, by decide⟩ true), (1, 2, .deg 8 4 3 (some 89) (some 90)), (1, 3, .deg 8 4 3 (some 86) none), (1, 4, .deg 8 4 3 (some 86) none), (2, 3, .conn 6 ⟨49, by decide⟩ true), (2, 4, .conn 6 ⟨49, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨56, by decide⟩ false), (0, 2, .deg 9 4 4 (some 91) (some 92)), (0, 3, .deg 8 4 3 (some 95) none), (0, 4, .conn 6 ⟨53, by decide⟩ true), (1, 2, .deg 9 4 4 (some 93) (some 94)), (1, 3, .conn 6 ⟨52, by decide⟩ true), (1, 4, .conn 6 ⟨52, by decide⟩ true), (2, 3, .conn 6 ⟨48, by decide⟩ true), (2, 4, .conn 6 ⟨48, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨57, by decide⟩ false), (0, 2, .deg 9 4 4 (some 96) (some 97)), (0, 3, .conn 6 ⟨55, by decide⟩ true), (0, 4, .conn 6 ⟨55, by decide⟩ true), (1, 2, .deg 9 4 4 (some 98) (some 99)), (1, 3, .deg 8 4 3 (some 100) none), (1, 4, .conn 6 ⟨50, by decide⟩ true), (2, 3, .conn 6 ⟨48, by decide⟩ true), (2, 4, .conn 6 ⟨48, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨58, by decide⟩ false), (0, 2, .deg 9 4 4 (some 101) (some 102)), (0, 3, .conn 6 ⟨55, by decide⟩ true), (0, 4, .conn 6 ⟨55, by decide⟩ true), (1, 2, .deg 9 4 4 (some 103) (some 104)), (1, 3, .conn 6 ⟨52, by decide⟩ true), (1, 4, .conn 6 ⟨52, by decide⟩ true), (2, 3, .deg 8 4 3 (some 105) none), (2, 4, .conn 6 ⟨45, by decide⟩ true), (3, 4, .clean)],
  [(0, 1, .conn 6 ⟨58, by decide⟩ false), (0, 2, .deg 9 4 4 (some 96) (some 97)), (0, 3, .conn 6 ⟨59, by decide⟩ false), (0, 4, .conn 6 ⟨55, by decide⟩ true), (1, 2, .deg 9 4 4 (some 93) (some 94)), (1, 3, .conn 6 ⟨60, by decide⟩ false), (1, 4, .conn 6 ⟨52, by decide⟩ true), (2, 3, .conn 6 ⟨47, by decide⟩ false), (2, 4, .conn 6 ⟨48, by decide⟩ true), (3, 4, .triv 7)],
]

def sameSet (A B : List Nat) : Bool :=
  A.all (fun x => B.elem x) && B.all (fun x => A.elem x)

def order42 (d : Nat) : Nat := 42 / Nat.gcd 42 d

def pairCapOf : PairMethod → Nat
  | .clean => 5
  | .triv c => c
  | .deg c _ _ _ _ => c
  | .conn c _ _ => c

def computePartBStep (Fs covs : List (List Nat)) (pms : List (Nat × Nat × PairMethod))
    (m : Nat) (acc : Array Nat) : Nat :=
  let mono (i : Nat) : Nat := if (Fs[i]!).isEmpty then 2 else 3
  let cost (i : Nat) : Nat := (covs[i]!).length
  let pairCap (a b : Nat) : Nat :=
    match pms.find? (fun (x, y, _) => (x == a && y == b) || (x == b && y == a)) with
    | some (_, _, pm) => pairCapOf pm
    | none => 999
  let bits := (List.range 5).filter fun i => (m / (2 ^ i)) % 2 == 1
  match bits with
  | [] => 1
  | [i] => mono i
  | [a, b] => pairCap a b
  | _ =>
    let s := 1 + (bits.map fun i => acc[m - 2 ^ i]! + cost i).sum
    let cut := bits.any fun i => (covs[i]!).any fun d => order42 d > s
    if cut then s - 1 else s

def computePartBGo (Fs covs : List (List Nat)) (pms : List (Nat × Nat × PairMethod)) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, acc => acc
  | rem + 1, m, acc =>
    computePartBGo Fs covs pms rem (m + 1) (acc.push (computePartBStep Fs covs pms m acc))

def computePartB (Fs covs : List (List Nat)) (pms : List (Nat × Nat × PairMethod)) : Array Nat :=
  computePartBGo Fs covs pms 31 0 #[]

def evalPart34 (p : Nat) : Bool :=
  match partF[p]?, partCover[p]?, partPairMethods[p]? with
  | some Fs, some covs, some pms =>
    let mono (i : Nat) : Nat := if (Fs[i]!).isEmpty then 2 else 3
    let cost (i : Nat) : Nat := (covs[i]!).length
    -- Verify every pair method matches Fs!
    let pmOk := (List.range 5).all fun a => (List.range 5).all fun b =>
      if a < b then
        match pms.find? (fun (x, y, _) => x == a && y == b) with
        | none => false
        | some (_, _, pm) =>
          let Fa := Fs[a]!; let Fb := Fs[b]!
          let Fother := dedup (((List.range 5).filterMap fun k => if k != a && k != b then Fs[k]? else none).flatten)
          match pm with
          | .clean => Fa.isEmpty && Fb.isEmpty
          | .triv c => c == 1 + mono a + cost b + mono b + cost a
          | .deg c dA dB iA iB =>
            c == 1 + dA + dB &&
            (match iA with
             | none => Fa.isEmpty && dA == max (mono a) (mono b)
             | some k => match degSpecs[k]? with
               | none => false
               | some sp => sameSet sp.Fa Fa && sameSet sp.Fb Fb && sameSet sp.Fother Fother && sp.bound == dA) &&
            (match iB with
             | none => Fb.isEmpty && dB == max (mono a) (mono b)
             | some k => match degSpecs[k]? with
               | none => false
               | some sp => sameSet sp.Fa Fb && sameSet sp.Fb Fa && sameSet sp.Fother Fother && sp.bound == dB)
          | .conn c ci sw =>
            let m := (connBundle ci).info
            let (Xa, Xb) := if sw then (Fb, Fa) else (Fa, Fb)
            sameSet m.Fa Xa && sameSet m.Fb Xb && sameSet m.Fother Fother && m.r == c && c ≥ 6
      else true
    let B := computePartB Fs covs pms
    let deg4 (i : Nat) : Nat := B[31 - 2 ^ i]! + cost i
    let sumEven := ((List.range 5).map fun i => 2 * (deg4 i / 2)).sum
    let hasOdd := (List.range 5).any fun i => deg4 i % 2 == 1
    let maxNonZero := sumEven + (if hasOdd then 1 else 0)
    pmOk && (maxNonZero < 545)
  | _, _, _ => false

theorem cert_all_parts34 : (List.range 34).all evalPart34 = true := by decide +kernel

end ClassicalSchur.Initial13ExclusionCert

