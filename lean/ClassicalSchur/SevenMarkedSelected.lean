/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenMarkedTriangles
import ClassicalSchur.MixedPairCore
import ClassicalSchur.SevenPullback

/-! Adapters for selected difference colours and translated 78-cycles. -/
namespace ClassicalSchur.SevenMarkedSelected
open SevenColumnMarks MixedPairCore SevenMarkedTriangles

def edge (c : Nat → Fin 6) (d : Nat) : Fin 6 :=
  c (selected (n := 546) c (7 * folded d))

/-- Non-central differences outside the low mixed labels have matching
endpoints; the central edge is assumed to have a colour other than C. -/
theorem selected_endpoints {c : Nat → Fin 6} {C : Fin 6} {low : List Nat}
    (hcentral : edge c 26 ≠ C)
    (hmatched : ∀ q, 0 < q → q ≤ 39 → q ∉ low → q ≠ 26 →
      c (7*q) = c (546 - 7*q))
    {d : Nat} (hd : 0 < d) (hd78 : d < 78)
    (he : edge c d = C) (hn : folded d ∉ low) :
    c (7*folded d) = C ∧ c (7*(78-folded d)) = C := by
  have hf : 0 < folded d ∧ folded d ≤ 39 := by unfold folded; omega
  have hne : folded d ≠ 26 := by
    intro h
    apply hcentral
    change c (selected (n := 546) c (7 * folded d)) = C at he
    change c (selected (n := 546) c (7 * folded 26)) = C
    rw [h] at he
    exact he
  have hm := hmatched (folded d) hf.1 hf.2 hn hne
  have hs : 546 - 7*folded d = 7*(78-folded d) := by omega
  have hh : c (7*folded d) = C := by
    unfold edge selected at he
    split at he
    · exact hm.trans he
    · exact he
  exact ⟨hh, by rw [← hs, ← hm]; exact hh⟩

def dist (x y : Nat) : Nat := folded (if x ≤ y then y-x else x-y)

theorem dist_comm (x y : Nat) : dist x y = dist y x := by
  unfold dist
  by_cases h : x ≤ y
  · by_cases he : x = y
    · subst y; simp
    · have hn : ¬ y ≤ x := by omega
      simp [h, hn]
  · have hn : y ≤ x := by omega
    simp [h, hn]

theorem dist_translate {x y : Nat} (hx : x < 78) (hy : y < 78) (t : Nat) :
    dist ((x+t)%78) ((y+t)%78) = dist x y := by
  unfold dist folded
  have ht : t % 78 < 78 := Nat.mod_lt _ (by decide)
  have ha : (x+t)%78 = (x+t%78)%78 := by simp [Nat.add_mod]
  have hb : (y+t)%78 = (y+t%78)%78 := by simp [Nat.add_mod]
  rw [ha, hb]
  simp only [Nat.min_def]
  split_ifs <;> omega

theorem edge_central {c : Nat → Fin 6} (hc : Proper 546 c)
    (h364 : c 364 = c 546) : edge c 26 = c 182 := by
  have h182 : c 182 ≠ c 546 := by
    intro h
    apply hc 182 364 (by omega) (by omega) (by omega)
    exact ⟨h.trans h364.symm, by simpa using h364⟩
  simp [edge, folded, selected, h182]

/-- A support cover supplies the matched-endpoint hypothesis used above. -/
theorem matched_of_support {c : Nat → Fin 6} {low : List Nat}
    (hD : ∀ q, 0 < q → q ≤ 39 → Mixed 546 c (7*q) → q ∈ low ∨ q = 26) :
    ∀ q, 0 < q → q ≤ 39 → q ∉ low → q ≠ 26 →
      c (7*q) = c (546 - 7*q) := by
  intro q hq hb hn hc
  by_contra hm
  exact (hD q hq hb hm).elim hn hc

theorem central_ne {c : Nat → Fin 6} {C : Fin 6} (hc : Proper 546 c)
    (h364 : c 364 = c 546) (hne : c 182 ≠ C) : edge c 26 ≠ C := by
  rw [edge_central hc h364]
  exact hne

theorem edge_dist_of_lt (c : Nat → Fin 6) {i j : Nat} (hij : i < j) (hj : j < 78) :
    edge c (dist i j) = edge c (j-i) := by
  have h : folded (folded (j-i)) = folded (j-i) := by unfold folded; omega
  simp [edge, dist, (show i ≤ j by omega), h]

/-- Translated marked triples cannot have all three selected difference
edges in colour C under the explicit matched and forced-site hypotheses. -/
theorem no_translated_triangle
    {period low forced : List Nat} {c : Nat → Fin 6} {C : Fin 6}
    (hc : SchurColoring 545 c)
    (hcheck : markTriangleCheck period low forced = true)
    (hforcedBounds : ∀ q ∈ forced, 0 < q ∧ q < 78)
    (hforced : ∀ q ∈ forced, c (7*q) = C)
    (hcentral : edge c 26 ≠ C)
    (hmatched : ∀ q, 0 < q → q ≤ 39 → q ∉ low → q ≠ 26 →
      c (7*q) = c (546 - 7*q))
    {i j k : Nat} (hij : i < j) (hjk : j < k) (hk78 : k < 78)
    (hi : i ∈ marks period) (hj : j ∈ marks period) (hk : k ∈ marks period)
    (t : Nat) :
    ¬ (edge c (dist ((i+t)%78) ((j+t)%78)) = C ∧
       edge c (dist ((j+t)%78) ((k+t)%78)) = C ∧
       edge c (dist ((i+t)%78) ((k+t)%78)) = C) := by
  intro h
  have hi78 : i < 78 := by omega
  have hj78 : j < 78 := by omega
  rw [dist_translate hi78 hj78, dist_translate hj78 hk78,
    dist_translate hi78 hk78, edge_dist_of_lt c hij hj78,
    edge_dist_of_lt c hjk hk78, edge_dist_of_lt c (by omega) hk78] at h
  exact no_mono_mark_triangle hc hcheck hforcedBounds hforced
    (fun _ hd hb he hn => selected_endpoints hcentral hmatched hd hb he hn)
    hij hjk hk78 hi hj hk h

/-- The same result for three distinct mark preimages in any order. -/
theorem no_unordered_translated_triangle
    {period low forced : List Nat} {c : Nat → Fin 6} {C : Fin 6}
    (hc : SchurColoring 545 c)
    (hcheck : markTriangleCheck period low forced = true)
    (hforcedBounds : ∀ q ∈ forced, 0 < q ∧ q < 78)
    (hforced : ∀ q ∈ forced, c (7*q) = C)
    (hcentral : edge c 26 ≠ C)
    (hmatched : ∀ q, 0 < q → q ≤ 39 → q ∉ low → q ≠ 26 →
      c (7*q) = c (546 - 7*q))
    {i j k : Nat} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ∈ marks period) (hj : j ∈ marks period) (hk : k ∈ marks period)
    (t : Nat) :
    ¬ (edge c (dist ((i+t)%78) ((j+t)%78)) = C ∧
       edge c (dist ((j+t)%78) ((k+t)%78)) = C ∧
       edge c (dist ((i+t)%78) ((k+t)%78)) = C) := by
  have bound {v : Nat} (hv : v ∈ marks period) : v < 78 := by
    simpa [marks] using (List.mem_filter.mp hv).1
  let E (a b : Nat) := edge c (dist ((a+t)%78) ((b+t)%78)) = C
  have symm {a b : Nat} : E a b → E b a := by
    dsimp [E]
    rw [dist_comm]
    exact id
  have bad {a b d : Nat} (hab : a < b) (hbd : b < d)
      (ha : a ∈ marks period) (hb : b ∈ marks period) (hd : d ∈ marks period) :
      ¬ (E a b ∧ E b d ∧ E a d) :=
    no_translated_triangle hc hcheck hforcedBounds hforced hcentral hmatched
      hab hbd (bound hd) ha hb hd t
  intro ⟨h1,h2,h3⟩
  have orders : (i < j ∧ j < k) ∨ (i < k ∧ k < j) ∨ (j < i ∧ i < k) ∨
      (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨ (k < j ∧ j < i) := by omega
  rcases orders with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact bad a b hi hj hk ⟨h1,h2,h3⟩
  · exact bad a b hi hk hj ⟨h3,symm h2,h1⟩
  · exact bad a b hj hi hk ⟨symm h1,h3,h2⟩
  · exact bad a b hj hk hi ⟨h2,symm h3,symm h1⟩
  · exact bad a b hk hi hj ⟨symm h3,h1,symm h2⟩
  · exact bad a b hk hj hi ⟨symm h2,symm h1,symm h3⟩

def translatedMono (c : Nat → Fin 6) (C : Fin 6) (t i j k : Nat) : Prop :=
  edge c (dist ((i+t)%78) ((j+t)%78)) = C ∧
  edge c (dist ((j+t)%78) ((k+t)%78)) = C ∧
  edge c (dist ((i+t)%78) ((k+t)%78)) = C

private theorem coloring545 {c : Nat → Fin 6} (hc : Proper 546 c) : SchurColoring 545 c := by
  intro a b ha hb hab hcol hs
  exact hc a b (by omega) (by omega) (by omega) ⟨hcol,hcol.symm.trans hs.symm⟩

/-- The first listed support and its forced labels give the translated
48-mark exclusion, under the listed orientation and `NoFive`. -/
theorem support0_no_translated_triangle {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport0)
    (h14 : c 14 = c 546) (h196 : c 196 = c 546) (h231 : c 231 = c 546)
    (h364 : c 364 = c 546)
    {i j k : Nat} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ∈ marks period0) (hj : j ∈ marks period0) (hk : k ∈ marks period0) (t : Nat) :
    ¬ translatedMono c (c 315) t i j k := by
  have hsupport : ∀ q, 0 < q → q ≤ 39 → Mixed 546 c (7*q) → q ∈ low0 ∨ q = 26 := by
    intro q hq hb hm
    have hh := hD (7*q) (Reflection546.mem_labels.mpr ⟨by omega, by omega⟩) hm
    simp [Reflection546.sevenSupport0] at hh
    simp [low0]
    omega
  have hb : ∀ q ∈ forced0, 0 < q ∧ q < 78 := by
    intro q hq
    simp [forced0] at hq
    omega
  have hne := (Reflection546.seven_support0_distinct hc hfive hD h14 h196 h231 h364).1.symm
  exact no_unordered_translated_triangle (coloring545 hc) marks0_triangle_check hb
    (Reflection546.seven_support0_forced hc hfive hD h14 h196 h231)
    (central_ne hc h364 hne) (matched_of_support hsupport) hij hjk hik hi hj hk t

/-- The corresponding exclusion for the second listed support. -/
theorem support1_no_translated_triangle {c : Nat → Fin 6}
    (hc : Proper 546 c) (hfive : NoFive)
    (hD : ∀ a ∈ Reflection546.labels, Mixed 546 c a → a ∈ Reflection546.sevenSupport1)
    (h56 : c 56 = c 546) (h105 : c 105 = c 546) (h238 : c 238 = c 546)
    (h364 : c 364 = c 546)
    {i j k : Nat} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : i ∈ marks period1) (hj : j ∈ marks period1) (hk : k ∈ marks period1) (t : Nat) :
    ¬ translatedMono c (c 441) t i j k := by
  have hsupport : ∀ q, 0 < q → q ≤ 39 → Mixed 546 c (7*q) → q ∈ low1 ∨ q = 26 := by
    intro q hq hb hm
    have hh := hD (7*q) (Reflection546.mem_labels.mpr ⟨by omega, by omega⟩) hm
    simp [Reflection546.sevenSupport1] at hh
    simp [low1]
    omega
  have hb : ∀ q ∈ forced1, 0 < q ∧ q < 78 := by
    intro q hq
    simp [forced1] at hq
    omega
  have hne := (Reflection546.seven_support1_distinct hc hfive hD h56 h105 h238 h364).1.symm
  exact no_unordered_translated_triangle (coloring545 hc) marks1_triangle_check hb
    (Reflection546.seven_support1_forced hc hfive hD h56 h105 h238)
    (central_ne hc h364 hne) (matched_of_support hsupport) hij hjk hik hi hj hk t

end ClassicalSchur.SevenMarkedSelected
