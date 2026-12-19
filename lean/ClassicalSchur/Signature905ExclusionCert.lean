/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/

/-!
# Zero-Mathlib Finite Certificates for `BlueprintS6.no_signature905`

All finite `decide +kernel` checks for excluding the `signature905` split support
`[65, 182, 234, 247]` under `MixedPairCore.NoFive` (`S(5) ≤ 160`) alone — with
**zero** BFS closure tables, **zero** walk certificates, and **zero** Ramsey axioms:
1. Three-multiplier pullback positivity and index lists (`u ∈ {1, 29, 17}`).
2. Exact geometric classification of triangles with `≥ 2` edges in `[65, 182, 234, 247]`.
3. Complete anchored-triangle lists, vertex covers, and `m_i ≤ 3` (`no-K_4`) checks.
4. Thirteen tiny local-neighborhood (`|V_i| ≤ 8`) 2-colour degree and 1-step coset checks.
-/

namespace ClassicalSchur.Signature905ExclusionCert

/-- Canonical representative in `0..273` of `r mod 546`. -/
def rep546 (r : Nat) : Nat :=
  let m := r % 546
  if m ≤ 273 then m else 546 - m

/-- Pullback label `min((u * i) % 546, 546 - (u * i) % 546)`. -/
def pull546 (u i : Nat) : Nat := rep546 (u * i)

/-- The `signature905` split support. -/
def sig905Support : List Nat := [65, 182, 234, 247]

/-- Signed elements of `ZMod 546` whose canonical label lies in `sig905Support`. -/
def sig905Signed : List Nat := [65, 182, 234, 247, 299, 312, 364, 481]

/-! ## Section 1: Pullback positivity and index certificates (`u ∈ {1, 29, 17}`) -/

theorem cert_pos_1 :
    (List.range' 1 161).all (fun i => decide (0 < 1 * i % 546)) = true := by
  decide +kernel

theorem cert_pos_29 :
    (List.range' 1 161).all (fun i => decide (0 < 29 * i % 546)) = true := by
  decide +kernel

theorem cert_pos_17 :
    (List.range' 1 161).all (fun i => decide (0 < 17 * i % 546)) = true := by
  decide +kernel

theorem cert_idx_1 :
    (List.range' 1 161).all (fun i =>
      !(decide (pull546 1 i ∈ sig905Support)) || decide (i ∈ ([65] : List Nat))) = true := by
  decide +kernel

theorem cert_idx_29 :
    (List.range' 1 161).all (fun i =>
      !(decide (pull546 29 i ∈ sig905Support)) || decide (i ∈ ([65] : List Nat))) = true := by
  decide +kernel

theorem cert_idx_17 :
    (List.range' 1 161).all (fun i =>
      !(decide (pull546 17 i ∈ sig905Support)) || decide (i ∈ ([78, 143] : List Nat))) = true := by
  decide +kernel

/-! ## Section 2: Geometric triangle classification on `sig905Support` -/

abbrev Tri := Nat × Nat × Nat

def sort3 (a b c : Nat) : Tri :=
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  let (b, c) := if b ≤ c then (b, c) else (c, b)
  let (a, b) := if a ≤ b then (a, b) else (b, a)
  (a, b, c)

def cdiff (a b : Nat) : Nat := rep546 (b + 546 - a)

def canonTri (a b c : Nat) : Tri :=
  sort3 (cdiff a b) (cdiff b c) (cdiff a c)

/-- The 12 geometric canonical diff-triples with `≥ 2` entries in `[65, 182, 234, 247]`. -/
def sig905GeomTris : List Tri :=
  [(65, 65, 130), (78, 234, 234), (52, 247, 247), (182, 182, 182), (65, 117, 182),
   (13, 234, 247), (52, 182, 234), (65, 169, 234), (65, 182, 247),
   (65, 234, 247), (117, 182, 247), (130, 182, 234)]

theorem cert_geom_classify :
    sig905Signed.all (fun x =>
      sig905Signed.all (fun y =>
        let z := (x + y) % 546
        decide (z = 0) || sig905GeomTris.contains (sort3 (rep546 x) (rep546 y) (rep546 z)))) = true := by
  decide +kernel

/-! ## Section 3: Anchored triangles, vertex covers, and `m_i ≤ 3` checks -/

def ancA  : List (Nat × Nat) := [(65, 130), (65, 481), (416, 481)]
def ancB  : List (Nat × Nat) := [(78, 312), (234, 312), (234, 468)]
def ancC  : List (Nat × Nat) := [(52, 299), (247, 299), (247, 494)]
def ancE  : List (Nat × Nat) := [(182, 364)]
def ancAe : List (Nat × Nat) := [(65, 182), (65, 429), (117, 182), (117, 481), (364, 429), (364, 481)]

def triA  : Tri := (65, 65, 130)
def triB  : Tri := (78, 234, 234)
def triC  : Tri := (52, 247, 247)
def triE  : Tri := (182, 182, 182)
def triAe : Tri := (65, 117, 182)

def checkAncComplete (tri : Tri) (anc : List (Nat × Nat)) : Bool :=
  let (a, b, c) := tri
  let cand := [a, 546 - a, b, 546 - b, c, 546 - c]
  cand.all (fun x =>
    cand.all (fun y =>
      !(decide (0 < x && x < y && y < 546 && canonTri 0 x y == tri)) || anc.contains (x, y)))

theorem cert_ancA_complete  : checkAncComplete triA ancA = true := by decide +kernel
theorem cert_ancB_complete  : checkAncComplete triB ancB = true := by decide +kernel
theorem cert_ancC_complete  : checkAncComplete triC ancC = true := by decide +kernel
theorem cert_ancE_complete  : checkAncComplete triE ancE = true := by decide +kernel
theorem cert_ancAe_complete : checkAncComplete triAe ancAe = true := by decide +kernel

def checkCover (anc : List (Nat × Nat)) (cov : List Nat) : Bool :=
  anc.all (fun p => cov.contains p.1 || cov.contains p.2)

def checkNoK4 (tris : List Tri) (anc : List (Nat × Nat)) : Bool :=
  let verts := anc.foldl (fun acc p =>
    let acc := if acc.contains p.1 then acc else p.1 :: acc
    if acc.contains p.2 then acc else p.2 :: acc) []
  verts.all (fun x =>
    verts.all (fun y =>
      verts.all (fun z =>
        !(decide (x < y && y < z) &&
          tris.contains (canonTri 0 x y) &&
          tris.contains (canonTri 0 x z) &&
          tris.contains (canonTri 0 y z) &&
          tris.contains (canonTri x y z)))))

theorem cert_noK4_AeAe : checkNoK4 [triA, triE, triAe] (ancA ++ ancE ++ ancAe) = true := by decide +kernel
theorem cert_noK4_AB   : checkNoK4 [triA, triB] (ancA ++ ancB) = true := by decide +kernel
theorem cert_noK4_AC   : checkNoK4 [triA, triC] (ancA ++ ancC) = true := by decide +kernel
theorem cert_noK4_BC   : checkNoK4 [triB, triC] (ancB ++ ancC) = true := by decide +kernel
theorem cert_noK4_Be   : checkNoK4 [triB, triE] (ancB ++ ancE) = true := by decide +kernel
theorem cert_noK4_Ce   : checkNoK4 [triC, triE] (ancC ++ ancE) = true := by decide +kernel

theorem cert_cov_A    : checkCover ancA [65, 416] = true := by decide +kernel
theorem cert_cov_B    : checkCover ancB [78, 234] = true := by decide +kernel
theorem cert_cov_C    : checkCover ancC [52, 247] = true := by decide +kernel
theorem cert_cov_E    : checkCover ancE [182] = true := by decide +kernel
theorem cert_cov_Ae   : checkCover (ancA ++ ancE) [65, 182, 416] = true := by decide +kernel
theorem cert_cov_Be   : checkCover (ancB ++ ancE) [78, 182, 234] = true := by decide +kernel
theorem cert_cov_Ce   : checkCover (ancC ++ ancE) [52, 182, 247] = true := by decide +kernel
theorem cert_cov_AB   : checkCover (ancA ++ ancB) [65, 78, 234, 416] = true := by decide +kernel
theorem cert_cov_AC   : checkCover (ancA ++ ancC) [52, 65, 247, 416] = true := by decide +kernel
theorem cert_cov_BC   : checkCover (ancB ++ ancC) [52, 78, 234, 247] = true := by decide +kernel
theorem cert_cov_AeAe : checkCover (ancA ++ ancE ++ ancAe) [65, 117, 364, 416] = true := by decide +kernel

/-! ## Section 4: Local `V_i` (`≤ 8` vertices) 2-colour degree & 1-step coset checker -/

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertSorted x ys

def sortUnique (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x => insertSorted x acc) []

def unionSorted (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => insertSorted x acc) a

def ancVerts (anc : List (Nat × Nat)) : List Nat :=
  sortUnique (anc.foldl (fun acc p => p.1 :: p.2 :: acc) [])

def allDiffs : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := allDiffs xs
    xs.foldl (fun acc y => insertSorted (cdiff x y) acc) rest

def buildForbAux (tris : List Tri) : List Nat → List Tri
  | [] => []
  | a :: xs =>
    let rec go2 : List Nat → List Tri
      | [] => []
      | b :: ys =>
        let cur := ys.foldl (fun acc c =>
          let tr := canonTri a b c
          if tris.contains tr then acc else tr :: acc) []
        cur ++ go2 ys
    go2 xs ++ buildForbAux tris xs

def propClause (col : Bool) (c : Tri) (s0 s1 : List Nat) : Option (List Nat × List Nat) :=
  let (a, b, d) := c
  let cur := if col then s1 else s0
  let opp := if col then s0 else s1
  let ha := cur.contains a
  let hb := cur.contains b
  let hd := cur.contains d
  if ha && hb && hd then none
  else if ha && hb then
    if opp.contains d then some (s0, s1)
    else some (if col then (d :: s0, s1) else (s0, d :: s1))
  else if ha && hd then
    if opp.contains b then some (s0, s1)
    else some (if col then (b :: s0, s1) else (s0, b :: s1))
  else if hb && hd then
    if opp.contains a then some (s0, s1)
    else some (if col then (a :: s0, s1) else (s0, a :: s1))
  else some (s0, s1)

def propList (col : Bool) : List Tri → List Nat → List Nat → Option (List Nat × List Nat)
  | [], s0, s1 => some (s0, s1)
  | c :: cs, s0, s1 =>
    match propClause col c s0 s1 with
    | none => none
    | some (s0', s1') => propList col cs s0' s1'

def hasOverlap (s0 s1 : List Nat) : Bool :=
  s0.any (fun d => s1.contains d)

def propLoop : Nat → List Tri → List Tri → List Nat → List Nat → Option (List Nat × List Nat)
  | 0, _, _, s0, s1 => if hasOverlap s0 s1 then none else some (s0, s1)
  | k + 1, c0, c1, s0, s1 =>
    if hasOverlap s0 s1 then none
    else
      match propList false c0 s0 s1 with
      | none => none
      | some (a0, a1) =>
        match propList true c1 a0 a1 with
        | none => none
        | some (b0, b1) =>
          if hasOverlap b0 b1 then none
          else if b0.length == s0.length && b1.length == s1.length then some (b0, b1)
          else propLoop k c0 c1 b0 b1

def findFree (s0 s1 : List Nat) : List Nat → Option Nat
  | [] => none
  | d :: ds => if !s0.contains d && !s1.contains d then some d else findFree s0 s1 ds

def isUnsat : Nat → List Tri → List Tri → List Nat → List Nat → List Nat → Bool
  | depth, c0, c1, free, s0, s1 =>
    match propLoop 6 c0 c1 s0 s1 with
    | none => true
    | some (s0', s1') =>
      match depth with
      | 0 => false
      | d' + 1 =>
        match findFree s0' s1' free with
        | none => false
        | some u =>
          isUnsat d' c0 c1 free (u :: s0') s1' &&
          isUnsat d' c0 c1 free s0' (u :: s1')

/-- Check that `xs` cannot be Cayley `{ci, cj}`-coloured with `f0` forced to `ci` and `f1` forced to `cj`. -/
def checkUnsatWith (trisI trisJ : List Tri) (banI banJ f0 f1 xs : List Nat) : Bool :=
  let ds := allDiffs xs
  let s0 := ds.filter (fun d => banJ.contains d || f0.contains d)
  let s1 := ds.filter (fun d => banI.contains d || f1.contains d)
  if hasOverlap s0 s1 then true
  else
    let c0 := buildForbAux trisI xs
    let c1 := buildForbAux trisJ xs
    isUnsat 4 c0 c1 ds s0 s1

/-- All subsets of `xs` (sorted sublists). -/
def allSublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let rest := allSublists xs
    rest ++ rest.map (x :: ·)

/-- Differences `(u, v)` (`u < v` in `U`) NOT belonging to `ancI` (forced to colour `cj` in `X_i`). -/
def nonAncDiffs (ancI : List (Nat × Nat)) : List Nat → List Nat
  | [] => []
  | u :: rest =>
    let cur := rest.foldl (fun acc v =>
      if ancI.contains (u, v) then acc else insertSorted (cdiff u v) acc) []
    unionSorted cur (nonAncDiffs ancI rest)

/-- Verify `|W| = 2, |U| = 2` is impossible for side `i` (gives `|W| = 2 → |X_i| ≤ 3`). -/
def checkNoW2 (trisI trisJ : List Tri) (ancI ancJ : List (Nat × Nat)) (banI banJ : List Nat) : Bool :=
  let Vi := ancVerts ancI
  ancI.all (fun p =>
    let u1 := p.1; let u2 := p.2
    ancJ.all (fun q =>
      let w1 := (u1 + q.1) % 546
      let w2 := (u1 + q.2) % 546
      if w1 == 0 || w2 == 0 || Vi.contains w1 || Vi.contains w2 || w1 == u2 || w2 == u2 then true
      else if !trisJ.contains (canonTri u2 w1 w2) then true
      else
        let f0 := sortUnique [cdiff 0 u1, cdiff 0 u2, cdiff 0 w1, cdiff 0 w2, cdiff u1 u2]
        let f1 := sortUnique [cdiff u1 w1, cdiff u1 w2, cdiff u2 w1, cdiff u2 w2, cdiff w1 w2]
        checkUnsatWith trisI trisJ banI banJ f0 f1 (sortUnique [0, u1, u2, w1, w2])))

/-- Verify `|W| = 1, |U| ≥ minU` is impossible for side `i` (gives `|W| = 1 → |X_i| ≤ minU`). -/
def checkNoW1 (trisI trisJ : List Tri) (ancI ancJ : List (Nat × Nat))
    (banI banJ : List Nat) (minU : Nat) : Bool :=
  let Vi := ancVerts ancI
  (allSublists Vi).all (fun U =>
    if U.length != minU then true
    else
      let f0U := sortUnique (U.map (cdiff 0 ·))
      let f1U := nonAncDiffs ancI U
      if checkUnsatWith trisI trisJ banI banJ f0U f1U (insertSorted 0 U) then true
      else
      let cands := U.foldl (fun acc u =>
        U.foldl (fun acc v =>
          if u < v then
            ancJ.foldl (fun acc q =>
              let w1 := (u + q.1) % 546
              let w2 := (u + q.2) % 546
              let acc := if w1 != 0 && !Vi.contains w1 && trisJ.contains (canonTri u v w1) then insertSorted w1 acc else acc
              if w2 != 0 && !Vi.contains w2 && trisJ.contains (canonTri u v w2) then insertSorted w2 acc else acc) acc
          else acc) acc) []
      cands.all (fun w =>
        let f0 := insertSorted (cdiff 0 w) f0U
        let f1 := U.foldl (fun acc u => insertSorted (cdiff u w) acc) f1U
        checkUnsatWith trisI trisJ banI banJ f0 f1 (insertSorted 0 (insertSorted w U))))

/-- Verify every valid subset `U ⊆ V_i` of size `≥ 4` belongs to `bigU` (and every `U ∈ bigU` has `len ≤ maxD`). -/
def checkBigU (trisI trisJ : List Tri) (ancI : List (Nat × Nat))
    (banI banJ : List Nat) (bigU : List (List Nat)) (maxD : Nat) : Bool :=
  bigU.all (fun U => decide (U.length ≤ maxD)) &&
  (allSublists (ancVerts ancI)).all (fun U =>
    if U.length < 4 then true
    else if bigU.contains U then true
    else
      let f0 := sortUnique (U.map (cdiff 0 ·))
      let f1 := nonAncDiffs ancI U
      checkUnsatWith trisI trisJ banI banJ f0 f1 (insertSorted 0 U))

/-- Verify no disjoint `U0 ∈ ui, V0 ∈ uj` of size 4 yields a valid 9-set `{0} ∪ U0 ∪ V0`. -/
def checkNo9 (trisI trisJ : List Tri) (banI banJ : List Nat)
    (ui uj : List (List Nat)) : Bool :=
  ui.all (fun U0 =>
    uj.all (fun V0 =>
      if U0.any (fun u => V0.contains u) then true
      else
        let f0 := sortUnique (U0.map (cdiff 0 ·))
        let f1 := sortUnique (V0.map (cdiff 0 ·))
        checkUnsatWith trisI trisJ banI banJ f0 f1 (insertSorted 0 (unionSorted U0 V0))))

/-- Shift a list of vertices by `+ u (mod 546)`. -/
def shiftAdd (u : Nat) (xs : List Nat) : List Nat :=
  sortUnique (xs.map (fun w => (u + w) % 546))

/-- Verify that a candidate `U0 ∈ ui` CANNOT occur as `X_i(0)` in an 8-set where every `u ∈ U0`
    has either `X_i(u) = u + Uu` (`Uu ∈ ui`) or `X_j(u) = u + Vu` (`Vu ∈ uj`). -/
def checkU0Killed8 (trisI trisJ : List Tri) (banI banJ : List Nat)
    (ui uj : List (List Nat)) (U0 : List Nat) : Bool :=
  let base := insertSorted 0 U0
  let f0Base := sortUnique (U0.map (cdiff 0 ·))
  let forced0 := banJ.filter (fun d => !banI.contains d)
  let optsFor (u : Nat) : List (List Nat × List Nat × List Nat) :=
    let oi := ui.foldl (fun acc Uu =>
      let sh := shiftAdd u Uu
      if !sh.contains 0 then acc
      else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc
      else
        let un := unionSorted base sh
        if un.length > 8 then acc
        else
          let f0u := unionSorted f0Base (sortUnique (sh.map (cdiff u ·)))
          if checkUnsatWith trisI trisJ banI banJ f0u [] un then acc
          else (sh, f0u, []) :: acc) []
    let oj := uj.foldl (fun acc Vu =>
      let sh := shiftAdd u Vu
      if sh.contains 0 then acc
      else if sh.any (fun w => w != 0 && forced0.contains (cdiff 0 w) && !U0.contains w) then acc
      else
        let un := unionSorted base sh
        if un.length > 8 then acc
        else
          let f1u := sortUnique (sh.map (cdiff u ·))
          if checkUnsatWith trisI trisJ banI banJ f0Base f1u un then acc
          else (sh, f0Base, f1u) :: acc) oi
    oj
  let rec dfs (curSet curF0 curF1 : List Nat) : List Nat → Bool
    | [] => checkUnsatWith trisI trisJ banI banJ curF0 curF1 curSet
    | u :: rest =>
      (optsFor u).all (fun opt =>
        let ns := unionSorted curSet opt.1
        if ns.length > 8 then true
        else dfs ns (unionSorted curF0 opt.2.1) (unionSorted curF1 opt.2.2) rest)
  dfs base f0Base [] U0

/-- Verify that every `U0 ∈ ui` NOT containing `step` is killed at `|X| = 8` (or if `step = 0`, EVERY `U0 ∈ ui` is killed!). -/
def checkSurv8Step (trisI trisJ : List Tri) (banI banJ : List Nat)
    (ui uj : List (List Nat)) (step : Nat) : Bool :=
  ui.all (fun U0 =>
    (decide (step ≠ 0) && U0.contains step) || checkU0Killed8 trisI trisJ banI banJ ui uj U0)

/-! ## Section 5: The 6 `HS6` certificates (`deg_i ≤ 3 ∧ deg_j ≤ 3 → B ≤ 6`) -/

theorem cert_hs6_AeAe_cl_195 :
    checkBigU [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [52, 78, 195, 234, 247] [52, 65, 78, 117, 130, 182, 195, 234, 247] [] 3 = true := by
  decide +kernel

theorem cert_hs6_A_cl_260 :
    checkBigU [(65, 65, 130)] [] [(65, 130), (65, 481), (416, 481)] [260] [65, 130, 260] [] 3 = true := by
  decide +kernel

theorem cert_hs6_C_cl_104 :
    checkBigU [(52, 247, 247)] [] [(52, 299), (247, 299), (247, 494)] [104] [52, 104, 247] [] 3 = true := by
  decide +kernel

theorem cert_hs6_B_cl_156 :
    checkBigU [(78, 234, 234)] [] [(78, 312), (234, 312), (234, 468)] [156] [78, 156, 234] [] 3 = true := by
  decide +kernel

theorem cert_hs6_C_cl_195 :
    checkBigU [(52, 247, 247)] [] [(52, 299), (247, 299), (247, 494)] [195] [52, 195, 247] [] 3 = true := by
  decide +kernel

theorem cert_hs6_e_cl :
    checkBigU [(182, 182, 182)] [] [(182, 364)] [] [182] [] 3 = true := by
  decide +kernel

/-! ## Section 6: The 6 `B ≤ 7` certificates (local `V_i` + 1-step coset closure) -/

def bigU_Ae_BC_i : List (List Nat) := [[65, 130, 182, 364], [65, 130, 416, 481], [65, 182, 364, 481], [182, 364, 416, 481]]
def bigU_Ae_BC_j : List (List Nat) := [[52, 78, 299, 312], [52, 234, 299, 312], [52, 234, 299, 468], [52, 247, 299, 494], [78, 234, 312, 468], [78, 247, 299, 312], [78, 247, 312, 494], [234, 247, 299, 312], [234, 247, 299, 468], [234, 247, 312, 494], [234, 247, 468, 494]]
theorem cert_b7_Ae_BC :
    (checkNoW2 [(65, 65, 130), (182, 182, 182)] [(78, 234, 234), (52, 247, 247)] [(65, 130), (65, 481), (182, 364), (416, 481)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [52, 78, 234, 247] [65, 130, 182] &&
    checkNoW1 [(65, 65, 130), (182, 182, 182)] [(78, 234, 234), (52, 247, 247)] [(65, 130), (65, 481), (182, 364), (416, 481)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [52, 78, 234, 247] [65, 130, 182] 3 &&
    checkNoW2 [(78, 234, 234), (52, 247, 247)] [(65, 65, 130), (182, 182, 182)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [(65, 130), (65, 481), (182, 364), (416, 481)] [65, 130, 182] [52, 78, 234, 247] &&
    checkNoW1 [(78, 234, 234), (52, 247, 247)] [(65, 65, 130), (182, 182, 182)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [(65, 130), (65, 481), (182, 364), (416, 481)] [65, 130, 182] [52, 78, 234, 247] 3 &&
    checkBigU [(65, 65, 130), (182, 182, 182)] [(78, 234, 234), (52, 247, 247)] [(65, 130), (65, 481), (182, 364), (416, 481)] [52, 78, 234, 247] [65, 130, 182] bigU_Ae_BC_i 4 &&
    checkBigU [(78, 234, 234), (52, 247, 247)] [(65, 65, 130), (182, 182, 182)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [65, 130, 182] [52, 78, 234, 247] bigU_Ae_BC_j 4 &&
    checkNo9 [(65, 65, 130), (182, 182, 182)] [(78, 234, 234), (52, 247, 247)] [52, 78, 234, 247] [65, 130, 182] bigU_Ae_BC_i bigU_Ae_BC_j &&
    checkSurv8Step [(65, 65, 130), (182, 182, 182)] [(78, 234, 234), (52, 247, 247)] [52, 78, 234, 247] [65, 130, 182] bigU_Ae_BC_i bigU_Ae_BC_j 78 &&
    checkSurv8Step [(78, 234, 234), (52, 247, 247)] [(65, 65, 130), (182, 182, 182)] [65, 130, 182] [52, 78, 234, 247] bigU_Ae_BC_j bigU_Ae_BC_i 78) = true := by
  decide +kernel

def bigU_Be_AC_i : List (List Nat) := [[78, 182, 312, 364], [78, 234, 312, 468], [182, 234, 312, 364], [182, 234, 364, 468]]
def bigU_Be_AC_j : List (List Nat) := [[52, 65, 130, 299], [52, 65, 299, 481], [52, 247, 299, 494], [52, 299, 416, 481], [65, 130, 247, 299], [65, 130, 247, 494], [65, 130, 416, 481], [65, 247, 299, 481], [65, 247, 481, 494], [247, 299, 416, 481], [247, 416, 481, 494]]
theorem cert_b7_Be_AC :
    (checkNoW2 [(78, 234, 234), (182, 182, 182)] [(65, 65, 130), (52, 247, 247)] [(78, 312), (182, 364), (234, 312), (234, 468)] [(52, 299), (65, 130), (65, 481), (247, 299), (247, 494), (416, 481)] [65, 130, 52, 247] [78, 234, 182] &&
    checkNoW1 [(78, 234, 234), (182, 182, 182)] [(65, 65, 130), (52, 247, 247)] [(78, 312), (182, 364), (234, 312), (234, 468)] [(52, 299), (65, 130), (65, 481), (247, 299), (247, 494), (416, 481)] [65, 130, 52, 247] [78, 234, 182] 3 &&
    checkNoW2 [(65, 65, 130), (52, 247, 247)] [(78, 234, 234), (182, 182, 182)] [(52, 299), (65, 130), (65, 481), (247, 299), (247, 494), (416, 481)] [(78, 312), (182, 364), (234, 312), (234, 468)] [78, 234, 182] [65, 130, 52, 247] &&
    checkNoW1 [(65, 65, 130), (52, 247, 247)] [(78, 234, 234), (182, 182, 182)] [(52, 299), (65, 130), (65, 481), (247, 299), (247, 494), (416, 481)] [(78, 312), (182, 364), (234, 312), (234, 468)] [78, 234, 182] [65, 130, 52, 247] 3 &&
    checkBigU [(78, 234, 234), (182, 182, 182)] [(65, 65, 130), (52, 247, 247)] [(78, 312), (182, 364), (234, 312), (234, 468)] [65, 130, 52, 247] [78, 234, 182] bigU_Be_AC_i 4 &&
    checkBigU [(65, 65, 130), (52, 247, 247)] [(78, 234, 234), (182, 182, 182)] [(52, 299), (65, 130), (65, 481), (247, 299), (247, 494), (416, 481)] [78, 234, 182] [65, 130, 52, 247] bigU_Be_AC_j 4 &&
    checkNo9 [(78, 234, 234), (182, 182, 182)] [(65, 65, 130), (52, 247, 247)] [65, 130, 52, 247] [78, 234, 182] bigU_Be_AC_i bigU_Be_AC_j &&
    checkSurv8Step [(78, 234, 234), (182, 182, 182)] [(65, 65, 130), (52, 247, 247)] [65, 130, 52, 247] [78, 234, 182] bigU_Be_AC_i bigU_Be_AC_j 78 &&
    checkSurv8Step [(65, 65, 130), (52, 247, 247)] [(78, 234, 234), (182, 182, 182)] [78, 234, 182] [65, 130, 52, 247] bigU_Be_AC_j bigU_Be_AC_i 78) = true := by
  decide +kernel

def bigU_Ce_AB_i : List (List Nat) := [[52, 182, 299, 364], [52, 247, 299, 494], [182, 247, 299, 364], [182, 247, 364, 494]]
def bigU_Ce_AB_j : List (List Nat) := [[65, 78, 130, 312], [65, 78, 312, 481], [65, 130, 234, 312], [65, 130, 234, 468], [65, 130, 416, 481], [65, 234, 312, 481], [65, 234, 468, 481], [78, 234, 312, 468], [78, 312, 416, 481], [234, 312, 416, 481], [234, 416, 468, 481]]
theorem cert_b7_Ce_AB :
    (checkNoW2 [(52, 247, 247), (182, 182, 182)] [(65, 65, 130), (78, 234, 234)] [(52, 299), (182, 364), (247, 299), (247, 494)] [(65, 130), (65, 481), (78, 312), (234, 312), (234, 468), (416, 481)] [65, 130, 78, 234] [52, 247, 182] &&
    checkNoW1 [(52, 247, 247), (182, 182, 182)] [(65, 65, 130), (78, 234, 234)] [(52, 299), (182, 364), (247, 299), (247, 494)] [(65, 130), (65, 481), (78, 312), (234, 312), (234, 468), (416, 481)] [65, 130, 78, 234] [52, 247, 182] 3 &&
    checkNoW2 [(65, 65, 130), (78, 234, 234)] [(52, 247, 247), (182, 182, 182)] [(65, 130), (65, 481), (78, 312), (234, 312), (234, 468), (416, 481)] [(52, 299), (182, 364), (247, 299), (247, 494)] [52, 247, 182] [65, 130, 78, 234] &&
    checkNoW1 [(65, 65, 130), (78, 234, 234)] [(52, 247, 247), (182, 182, 182)] [(65, 130), (65, 481), (78, 312), (234, 312), (234, 468), (416, 481)] [(52, 299), (182, 364), (247, 299), (247, 494)] [52, 247, 182] [65, 130, 78, 234] 3 &&
    checkBigU [(52, 247, 247), (182, 182, 182)] [(65, 65, 130), (78, 234, 234)] [(52, 299), (182, 364), (247, 299), (247, 494)] [65, 130, 78, 234] [52, 247, 182] bigU_Ce_AB_i 4 &&
    checkBigU [(65, 65, 130), (78, 234, 234)] [(52, 247, 247), (182, 182, 182)] [(65, 130), (65, 481), (78, 312), (234, 312), (234, 468), (416, 481)] [52, 247, 182] [65, 130, 78, 234] bigU_Ce_AB_j 4 &&
    checkNo9 [(52, 247, 247), (182, 182, 182)] [(65, 65, 130), (78, 234, 234)] [65, 130, 78, 234] [52, 247, 182] bigU_Ce_AB_i bigU_Ce_AB_j &&
    checkSurv8Step [(52, 247, 247), (182, 182, 182)] [(65, 65, 130), (78, 234, 234)] [65, 130, 78, 234] [52, 247, 182] bigU_Ce_AB_i bigU_Ce_AB_j 78 &&
    checkSurv8Step [(65, 65, 130), (78, 234, 234)] [(52, 247, 247), (182, 182, 182)] [52, 247, 182] [65, 130, 78, 234] bigU_Ce_AB_j bigU_Ce_AB_i 78) = true := by
  decide +kernel

def bigU_AeAe_B_i : List (List Nat) := [[65, 130, 416, 481]]
def bigU_AeAe_B_j : List (List Nat) := [[78, 234, 312, 468]]
theorem cert_b7_AeAe_B :
    (checkNoW2 [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [(78, 312), (234, 312), (234, 468)] [52, 78, 234, 247, 13, 195, 260] [52, 65, 117, 130, 182, 247, 156] &&
    checkNoW1 [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [(78, 312), (234, 312), (234, 468)] [52, 78, 234, 247, 13, 195, 260] [52, 65, 117, 130, 182, 247, 156] 3 &&
    checkNoW2 [(78, 234, 234)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 312), (234, 312), (234, 468)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [52, 65, 117, 130, 182, 247, 156] [52, 78, 234, 247, 13, 195, 260] &&
    checkNoW1 [(78, 234, 234)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 312), (234, 312), (234, 468)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [52, 65, 117, 130, 182, 247, 156] [52, 78, 234, 247, 13, 195, 260] 3 &&
    checkBigU [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [52, 78, 234, 247, 13, 195, 260] [52, 65, 117, 130, 182, 247, 156] bigU_AeAe_B_i 4 &&
    checkBigU [(78, 234, 234)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 312), (234, 312), (234, 468)] [52, 65, 117, 130, 182, 247, 156] [52, 78, 234, 247, 13, 195, 260] bigU_AeAe_B_j 4 &&
    checkNo9 [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234)] [52, 78, 234, 247, 13, 195, 260] [52, 65, 117, 130, 182, 247, 156] bigU_AeAe_B_i bigU_AeAe_B_j &&
    checkSurv8Step [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234)] [52, 78, 234, 247, 13, 195, 260] [52, 65, 117, 130, 182, 247, 156] bigU_AeAe_B_i bigU_AeAe_B_j 78 &&
    checkSurv8Step [(78, 234, 234)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [52, 65, 117, 130, 182, 247, 156] [52, 78, 234, 247, 13, 195, 260] bigU_AeAe_B_j bigU_AeAe_B_i 78) = true := by
  decide +kernel

def bigU_AeAe_C_i : List (List Nat) := [[65, 117, 130, 182], [65, 117, 182, 364], [65, 117, 182, 481], [65, 117, 364, 481], [65, 130, 182, 429], [65, 182, 364, 429], [65, 182, 364, 481], [65, 182, 429, 481], [65, 364, 429, 481], [117, 182, 364, 481], [117, 364, 416, 481], [182, 364, 429, 481], [364, 416, 429, 481], [65, 117, 182, 364, 481], [65, 182, 364, 429, 481]]
def bigU_AeAe_C_j : List (List Nat) := []
theorem cert_b7_AeAe_C :
    (checkNoW2 [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 247, 247)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [(52, 299), (247, 299), (247, 494)] [52, 78, 234, 247, 13, 195, 260] [65, 78, 117, 130, 182, 234, 104, 195] &&
    checkNoW1 [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 247, 247)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [(52, 299), (247, 299), (247, 494)] [52, 78, 234, 247, 13, 195, 260] [65, 78, 117, 130, 182, 234, 104, 195] 3 &&
    checkNoW2 [(52, 247, 247)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 299), (247, 299), (247, 494)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [65, 78, 117, 130, 182, 234, 104, 195] [52, 78, 234, 247, 13, 195, 260] &&
    checkNoW1 [(52, 247, 247)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 299), (247, 299), (247, 494)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [65, 78, 117, 130, 182, 234, 104, 195] [52, 78, 234, 247, 13, 195, 260] 3 &&
    checkBigU [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 247, 247)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [52, 78, 234, 247, 13, 195, 260] [65, 78, 117, 130, 182, 234, 104, 195] bigU_AeAe_C_i 5 &&
    checkBigU [(52, 247, 247)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 299), (247, 299), (247, 494)] [65, 78, 117, 130, 182, 234, 104, 195] [52, 78, 234, 247, 13, 195, 260] bigU_AeAe_C_j 3 &&
    checkSurv8Step [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 247, 247)] [52, 78, 234, 247, 13, 195, 260] [65, 78, 117, 130, 182, 234, 104, 195] bigU_AeAe_C_i bigU_AeAe_C_j 182) = true := by
  decide +kernel

def bigU_AeAe_cl_i : List (List Nat) := [[65, 130, 416, 481]]
def bigU_AeAe_cl_j : List (List Nat) := []
theorem cert_b7_AeAe_cl :
    (checkBigU [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [52, 78, 234, 247, 13, 195, 260] [52, 65, 78, 117, 130, 182, 234, 247] bigU_AeAe_cl_i 4 &&
    checkSurv8Step [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [] [52, 78, 234, 247, 13, 195, 260] [52, 65, 78, 117, 130, 182, 234, 247] bigU_AeAe_cl_i bigU_AeAe_cl_j 0) = true := by
  decide +kernel

/-! ## Section 7: The `B ≤ 10` certificate for `AeAe_BC` (`deg_0 ≤ 6`, unique 6-set, `deg_1 ≤ 4`) -/

def bigU_AeAe_BC_j : List (List Nat) := [[52, 234, 299, 468], [78, 234, 312, 468], [78, 247, 312, 494]]
def uniq6_AeAe_BC : List Nat := [65, 117, 182, 364, 429, 481]

theorem cert_b10_AeAe_BC :
    (checkNoW1 [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234), (52, 247, 247)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [52, 78, 234, 247, 13, 195, 260] [65, 117, 130, 182, 104, 156, 195, 260] 5 &&
     (allSublists (ancVerts [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)])).all (fun U =>
       if U.length != 6 then true
       else if U == uniq6_AeAe_BC then true
       else
         let f0 := sortUnique (U.map (cdiff 0 ·))
         let f1 := nonAncDiffs [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] U
         checkUnsatWith [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(78, 234, 234), (52, 247, 247)] [52, 78, 234, 247, 13, 195, 260] [65, 117, 130, 182, 104, 156, 195, 260] f0 f1 (insertSorted 0 U)) &&
     checkNoW1 [(78, 234, 234), (52, 247, 247)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [(65, 130), (65, 182), (65, 429), (65, 481), (117, 182), (117, 481), (182, 364), (364, 429), (364, 481), (416, 481)] [65, 117, 130, 182, 104, 156, 195, 260] [52, 78, 234, 247, 13, 195, 260] 4 &&
     checkBigU [(78, 234, 234), (52, 247, 247)] [(65, 65, 130), (182, 182, 182), (65, 117, 182)] [(52, 299), (78, 312), (234, 312), (234, 468), (247, 299), (247, 494)] [65, 117, 130, 182, 104, 156, 195, 260] [52, 78, 234, 247, 13, 195, 260] bigU_AeAe_BC_j 4) = true := by
  decide +kernel


end ClassicalSchur.Signature905ExclusionCert
