/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenColumnMarks
import ClassicalSchur.ColouringRules

/-! Conditional bridge from the checked marks to the absence of marked
triangles. The caller supplies the endpoint-colour implications and the
colours of the forced sites; those geometric facts are separate obligations. -/
namespace ClassicalSchur.SevenMarkedTriangles
open SevenColumnMarks

private theorem needed_bounds {low : List Nat} {d q : Nat}
    (hd : 0 < d ∧ d < 78) (hq : q ∈ addNeeded low d) : 0 < q ∧ q < 78 := by
  have hf : 0 < folded d ∧ folded d < 78 := by
    unfold folded
    omega
  simp only [addNeeded] at hq
  split at hq
  · simp at hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega

private theorem needed_colour {low : List Nat} {d q : Nat} {c : Nat → Fin 6} {C : Fin 6}
    (h : folded d ∉ low → c (7 * folded d) = C ∧ c (7 * (78 - folded d)) = C)
    (hq : q ∈ addNeeded low d) : c (7*q) = C := by
  simp only [addNeeded] at hq
  split at hq
  · simp at hq
  · rename_i hn
    have hn' : folded d ∉ low := by simpa using hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (h hn').1
    · exact (h hn').2

/-- If the forced and required endpoint sites have colour `C`, the checked
mark triangle would produce a monochromatic Schur triple through 545. -/
theorem no_marked_triangle
    {period low forced : List Nat} {c : Nat → Fin 6} {C : Fin 6}
    (hc : SchurColoring 545 c)
    (hcheck : markTriangleCheck period low forced = true)
    (hforcedBounds : ∀ q ∈ forced, 0 < q ∧ q < 78)
    (hforced : ∀ q ∈ forced, c (7*q) = C)
    {i x y : Nat} (hx : 0 < x) (hy : 0 < y) (hxy : x+y < 78)
    (hi : i ∈ marks period) (hj : i+x ∈ marks period) (hk : i+x+y ∈ marks period)
    (h1 : folded x ∉ low → c (7*folded x) = C ∧ c (7*(78-folded x)) = C)
    (h2 : folded y ∉ low → c (7*folded y) = C ∧ c (7*(78-folded y)) = C)
    (h3 : folded (x+y) ∉ low → c (7*folded (x+y)) = C ∧ c (7*(78-folded (x+y))) = C) : False := by
  let s := forced ++ addNeeded low x ++ addNeeded low y ++ addNeeded low (x+y)
  have hs : hasSum s = true := triangle_check_sound hcheck hx hy hxy (start_of_marks hi hj hk)
  have hbounds : ∀ q ∈ s, 0 < q ∧ q < 78 := by
    intro q hq
    simp only [s, List.mem_append] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact hforcedBounds q hq
    · exact needed_bounds (by omega) hq
    · exact needed_bounds (by omega) hq
    · exact needed_bounds (by omega) hq
  have hcolour : ∀ q ∈ s, c (7*q) = C := by
    intro q hq
    simp only [s, List.mem_append] at hq
    rcases hq with ((hq | hq) | hq) | hq
    · exact hforced q hq
    · exact needed_colour h1 hq
    · exact needed_colour h2 hq
    · exact needed_colour h3 hq
  obtain ⟨a, ha, b, hb, hab⟩ := hasSum_sound hs
  have ha' := hbounds a ha
  have hb' := hbounds b hb
  have hab' := hbounds (a+b) hab
  have hcol : c (7*a) = c (7*b) := (hcolour a ha).trans (hcolour b hb).symm
  have hne := hc (7*a) (7*b) (by omega) (by omega) (by omega) hcol
  apply hne
  simpa [Nat.mul_add] using (hcolour (a+b) hab).trans (hcolour a ha).symm

/-- For a difference-colouring of the 78-cycle, the checked marks contain no
`C`-coloured triangle whenever each non-low `C` edge forces both endpoint
sites to have colour `C`. -/
theorem no_mono_mark_triangle
    {period low forced : List Nat} {c : Nat → Fin 6} {C : Fin 6} {edge : Nat → Fin 6}
    (hc : SchurColoring 545 c)
    (hcheck : markTriangleCheck period low forced = true)
    (hforcedBounds : ∀ q ∈ forced, 0 < q ∧ q < 78)
    (hforced : ∀ q ∈ forced, c (7*q) = C)
    (hend : ∀ d, 0 < d → d < 78 → edge d = C → folded d ∉ low →
      c (7*folded d) = C ∧ c (7*(78-folded d)) = C)
    {i j k : Nat} (hij : i < j) (hjk : j < k) (hk78 : k < 78)
    (hi : i ∈ marks period) (hj : j ∈ marks period) (hk : k ∈ marks period) :
    ¬ (edge (j-i) = C ∧ edge (k-j) = C ∧ edge (k-i) = C) := by
  rintro ⟨he1, he2, he3⟩
  have e1 : i + (j-i) = j := by omega
  have e2 : i + (j-i) + (k-j) = k := by omega
  have e3 : (j-i) + (k-j) = k-i := by omega
  apply no_marked_triangle hc hcheck hforcedBounds hforced
    (x := j-i) (y := k-j) (by omega) (by omega) (by omega)
    hi (by simpa [e1] using hj) (by simpa [e2] using hk)
  · exact hend _ (by omega) (by omega) he1
  · exact hend _ (by omega) (by omega) he2
  · rw [e3]
    exact hend _ (by omega) (by omega) he3

end ClassicalSchur.SevenMarkedTriangles
