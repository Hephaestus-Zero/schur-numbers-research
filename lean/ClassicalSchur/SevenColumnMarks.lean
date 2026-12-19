/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Init

/-! Finite checks on the two 48-mark patterns used in the modulo-seven
column argument. Positions are numbered from zero in a cycle of length 78.
These checks alone do not establish any four-split row exclusion. -/
namespace ClassicalSchur.SevenColumnMarks

def period0 : List Nat := [1,2,3,4,7,8,9,12,13,14,17,18,19,22,23,24]
def period1 : List Nat := [0,2,3,5,7,9,10,12,14,16,17,19,21,22,23,24]

def marks (period : List Nat) : List Nat :=
  (List.range 78).filter (fun i => period.contains (i % 26))

def low0 : List Nat := [2,28,33]
def low1 : List Nat := [8,15,34]

def centeredLowFree (period low : List Nat) : Bool :=
  (List.range 26).all fun i => low.all fun x => low.all fun y =>
    !(period.contains ((i + 26 - x % 26) % 26) &&
      period.contains i && period.contains ((i + y) % 26))

theorem marks0_card : (marks period0).length = 48 := by decide
theorem marks1_card : (marks period1).length = 48 := by decide
theorem marks0_centered_low_free : centeredLowFree period0 low0 = true := by decide
theorem marks1_centered_low_free : centeredLowFree period1 low1 = true := by decide

def forced0 : List Nat := [4,12,17,22,35,43,45,50,56,61,66,74,76]
def forced1 : List Nat := [10,16,23,29,30,44,48,49,55,62,63,68,70]

def folded (d : Nat) : Nat := min d (78-d)

def addNeeded (low : List Nat) (d : Nat) : List Nat :=
  let f := folded d
  if low.contains f then [] else [f, 78-f]

def hasSum (s : List Nat) : Bool :=
  s.any fun a => s.any fun b => s.contains (a+b)

theorem hasSum_sound {s : List Nat} (h : hasSum s = true) :
    ∃ a ∈ s, ∃ b ∈ s, a+b ∈ s := by
  obtain ⟨a, ha, hb⟩ := List.any_eq_true.mp h
  obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp hb
  exact ⟨a, ha, b, hb, by simpa using hc⟩

def startExists (period : List Nat) (x y : Nat) : Bool :=
  (List.range 26).any fun i =>
    period.contains i && period.contains ((i+x)%26) && period.contains ((i+x+y)%26)

theorem start_of_marks {period : List Nat} {i x y : Nat}
    (hi : i ∈ marks period) (hx : i+x ∈ marks period)
    (hy : i+x+y ∈ marks period) : startExists period x y = true := by
  simp [marks] at hi hx hy
  unfold startExists
  apply List.any_eq_true.mpr
  refine ⟨i % 26, by simpa using Nat.mod_lt i (by decide : 0 < 26), ?_⟩
  simp only [Bool.and_eq_true, List.contains_iff_mem]
  refine ⟨⟨hi.2, ?_⟩, ?_⟩
  · simpa [Nat.add_mod] using hx.2
  · simpa [Nat.add_mod] using hy.2

/-- Every ordered mark triangle has an ordinary-sum obstruction among the
forced high sites and both orientations of its non-low differences. -/
def markTriangleCheck (period low forced : List Nat) : Bool :=
  (List.range 78).all fun x => (List.range 78).all fun y =>
    if 0 < x ∧ 0 < y ∧ x+y < 78 && startExists period x y then
      hasSum (forced ++ addNeeded low x ++ addNeeded low y ++ addNeeded low (x+y))
    else true

theorem triangle_check_sound {period low forced : List Nat}
    (h : markTriangleCheck period low forced = true) {x y : Nat}
    (hx : 0 < x) (hy : 0 < y) (hxy : x+y < 78)
    (hstart : startExists period x y = true) :
    hasSum (forced ++ addNeeded low x ++ addNeeded low y ++ addNeeded low (x+y)) = true := by
  have hx78 : x < 78 := by omega
  have hy78 : y < 78 := by omega
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h x (by simpa using hx78)) y (by simpa using hy78)
  simpa [hx, hy, hxy, hstart] using h'

/-- A distance which already forces a sum can be discharged before
enumerating pairs. The residual check only considers surviving distances. -/
private def survivors (low forced : List Nat) : List Nat :=
  (List.range 78).filter fun d => !hasSum (forced ++ addNeeded low d)

private def residualCheck (period low forced : List Nat) : Bool :=
  let ds := survivors low forced
  ds.all fun x => ds.all fun y =>
    if 0 < x ∧ 0 < y ∧ x+y ∈ ds ∧ startExists period x y then
      hasSum (forced ++ addNeeded low x ++ addNeeded low y ++ addNeeded low (x+y))
    else true

private theorem hasSum_mono {s t : List Nat} (h : hasSum s = true) (sub : s ⊆ t) :
    hasSum t = true := by
  obtain ⟨a, ha, b, hb, hab⟩ := hasSum_sound h
  exact List.any_eq_true.mpr ⟨a, sub ha, List.any_eq_true.mpr ⟨b, sub hb, by
    simpa using sub hab⟩⟩

private theorem checked_of_residual {period low forced : List Nat}
    (h : residualCheck period low forced = true) :
    markTriangleCheck period low forced = true := by
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  split
  · next hxy =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hxy
    obtain ⟨hxp, hyp, hlt, hstart⟩ := hxy
    apply Decidable.byContradiction
    intro bad
    have keep (d : Nat) (hd : d ∈ List.range 78) (he : d = x ∨ d = y ∨ d = x+y) :
        d ∈ survivors low forced := by
      refine List.mem_filter.mpr ⟨hd, ?_⟩
      cases test : hasSum (forced ++ addNeeded low d) with
      | false => rfl
      | true =>
        exfalso
        apply bad
        apply hasSum_mono test
        intro a ha
        rcases List.mem_append.mp ha with hf | hd
        · simp [hf]
        · rcases he with rfl | rfl | rfl <;> simp [hd]
    have hx' := keep x hx (Or.inl rfl)
    have hy' := keep y hy (Or.inr (Or.inl rfl))
    have hs := keep (x+y) (List.mem_range.mpr hlt) (Or.inr (Or.inr rfl))
    have ok := List.all_eq_true.mp (List.all_eq_true.mp h x hx') y hy'
    apply bad
    simpa [hxp, hyp, hs, hstart] using ok
  · rfl

set_option maxRecDepth 32768 in
theorem marks0_triangle_check : markTriangleCheck period0 low0 forced0 = true :=
  checked_of_residual (by decide +kernel)

set_option maxRecDepth 32768 in
theorem marks1_triangle_check : markTriangleCheck period1 low1 forced1 = true :=
  checked_of_residual (by decide +kernel)

/-- The finite test yields the stated absence of centred triples in the
26-cycle. It does not rule out every triangle with two low-labelled edges. -/
theorem centered_low_free (period low : List Nat)
    (h : centeredLowFree period low = true) {i x y : Nat}
    (hi : i < 26) (hx : x ∈ low) (hy : y ∈ low) :
    ¬ (((i + 26 - x % 26) % 26) ∈ period ∧ i ∈ period ∧
      ((i + y) % 26) ∈ period) := by
  have h' := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp h i (by simpa using hi)) x hx) y hy
  rintro ⟨ha, hb, hc⟩
  simp [ha, hb, hc] at h'

end ClassicalSchur.SevenColumnMarks
