/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules
import ClassicalSchur.MixedPairCore

/-!
# The 162-site multiplier test modulo 546

The multiplier argument in `research/five-split-strengthening/threshold.md` applies
to every choice of nonterminal endpoints. The numerical assumption is that there
is no five-colouring of the interval through 162.
-/

namespace ClassicalSchur.Multiplier162

open MixedPairCore

/-- The five-colouring premise at the length needed for the 162-site test. -/
def NoFive162 : Prop :=
  ∀ f : ℕ → Fin 5, ¬ Proper 162 f

theorem noFive162_of_schurNumber_le (h : schurNumber 5 ≤ 161) : NoFive162 := by
  intro f hf
  have hproper : SchurColoring 162 f := by
    intro a b ha hb hab he hz
    exact hf a b ha hb hab ⟨he, he.symm.trans hz.symm⟩
  have hle : 162 ≤ schurNumber 5 :=
    le_csSup (bddAbove_schurColoring 5) ⟨f, hproper⟩
  omega

theorem schurNumber_le_of_noFive162 (h : NoFive162) : schurNumber 5 ≤ 161 := by
  apply csSup_le'
  rintro n ⟨f, hf⟩
  by_contra hn
  apply h f
  have h162 := hf.mono (show 162 ≤ n by omega)
  intro a b ha hb hab hcol
  exact h162 a b ha hb hab hcol.1 (hcol.1.trans hcol.2).symm

/-- Pulling a colouring back to an interval gives a monochromatic sum
whenever the interval admits no proper colouring with that palette. -/
theorem exists_ordered_mono_sum {k m : ℕ}
    (hbound : ∀ f : ℕ → Fin k, ¬ Proper m f) (f : ℕ → Fin k) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b ≤ m ∧ f a = f b ∧ f b = f (a + b) := by
  by_contra h
  apply hbound f
  intro a b ha hb hab hcol
  apply h
  rcases le_total a b with hle | hle
  · exact ⟨a, b, ha, hle, hab, hcol.1, hcol.2⟩
  · rw [add_comm a b] at hab hcol
    exact ⟨b, a, hb, hle, hab, hcol.1.symm, hcol.1.trans hcol.2⟩

/-- Three distinct vertices whose three edges have one colour. -/
structure MonoTriangle {V C : Type*} (edge : V → V → C) (x y z : V) : Prop where
  xy_ne : x ≠ y
  yz_ne : y ≠ z
  xz_ne : x ≠ z
  xy_eq_yz : edge x y = edge y z
  yz_eq_xz : edge y z = edge x z

/-- The Schur sum in a pullback forms a triangle in the difference colouring.
The positive multiples on the pullback interval must be nonzero. -/
theorem exists_mono_triangle_nsmul {G : Type*} [AddGroup G] {k m : ℕ}
    (hbound : ∀ f : ℕ → Fin k, ¬ Proper m f) (colour : G → Fin k) (u : G)
    (hnonzero : ∀ i : ℕ, 0 < i → i ≤ m → i • u ≠ 0) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b ≤ m ∧
      MonoTriangle (fun x y => colour (y - x)) 0 (a • u) ((a + b) • u) := by
  obtain ⟨a, b, ha, hab, hm, habc, hbc⟩ :=
    exists_ordered_mono_sum hbound (fun i => colour (i • u))
  have he : (a + b) • u - a • u = b • u := by
    rw [add_comm a b, add_nsmul, add_sub_cancel_right]
  refine ⟨a, b, ha, hab, hm, ?_⟩
  refine ⟨(hnonzero a ha (by omega)).symm, ?_,
    (hnonzero (a + b) (by omega) hm).symm, ?_, ?_⟩
  · intro h
    apply hnonzero b (by omega) (by omega)
    rw [← he, h, sub_self]
  · simpa only [sub_zero, he] using habc
  · simpa only [sub_zero, he] using hbc

/-- The only additive orders modulo 546 that exceed 161. -/
theorem order_cases {u : ZMod 546} (hu : 161 < addOrderOf u) :
    addOrderOf u = 182 ∨ addOrderOf u = 273 ∨ addOrderOf u = 546 := by
  have hd : addOrderOf u ∣ 546 := by
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨q, hq⟩ := hd
  have hq' : q ≤ 3 := by
    by_contra h
    have hle := Nat.mul_le_mul (show 162 ≤ addOrderOf u by omega) (show 4 ≤ q by omega)
    omega
  obtain rfl | rfl | rfl : q = 1 ∨ q = 2 ∨ q = 3 := by
    have hqpos : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hq)
    omega
  · right
    right
    omega
  · right
    left
    omega
  · left
    omega

/-- Every positive multiple in the 162-site pullback is nonzero. -/
theorem nsmul_ne_zero {u : ZMod 546} (hu : 161 < addOrderOf u)
    {i : ℕ} (hi : 0 < i) (him : i ≤ 162) : i • u ≠ 0 := by
  intro hz
  have hle := Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz)
  rcases order_cases hu with hord | hord | hord <;> omega

/-- The unsigned label of an edge of the cyclic graph modulo 546. -/
def edgeLabel (x y : ZMod 546) : ℕ :=
  rep 546 (y - x).val

theorem edgeLabel_symm (x y : ZMod 546) : edgeLabel x y = edgeLabel y x := by
  by_cases hxy : x = y
  · rw [hxy]
  have hn : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hval := ZMod.val_lt (y - x)
  have he : x - y = -(y - x) := by rw [neg_sub]
  unfold edgeLabel rep
  let : NeZero (y - x) := ⟨hn⟩
  rw [he, ZMod.val_neg_of_ne_zero,
    show 546 - (546 - (y - x).val) = (y - x).val by omega, min_comm]

/-- The sorted list of edge labels, retaining repeated labels. -/
def triangleType (x y z : ZMod 546) : List ℕ :=
  [edgeLabel x y, edgeLabel y z, edgeLabel x z].mergeSort

/-- The exact type set of the monochromatic triangles in a projected graph. -/
def monoTypes (d : ℕ → Fin 6) : Set (List ℕ) :=
  {t | ∃ x y z : ZMod 546, MonoTriangle (fun x y => d (edgeLabel x y)) x y z ∧
    t = triangleType x y z}

/-- The test type associated to the multiplier and its two summands. -/
def multiplierType (u : ZMod 546) (a b : ℕ) : List ℕ :=
  [rep 546 (a • u).val, rep 546 (b • u).val, rep 546 ((a + b) • u).val].mergeSort

theorem triangleType_nsmul (u : ZMod 546) (a b : ℕ) :
    triangleType 0 (a • u) ((a + b) • u) = multiplierType u a b := by
  have he : (a + b) • u - a • u = b • u := by
    rw [add_comm a b, add_nsmul, add_sub_cancel_right]
  simp only [triangleType, multiplierType, edgeLabel, sub_zero, he]

theorem multiplierType_natCast (u a b : ℕ) :
    multiplierType (u : ZMod 546) a b =
      [pull 546 u a, pull 546 u b, pull 546 u (a + b)].mergeSort := by
  have hval (i : ℕ) : (i • (u : ZMod 546)).val = u * i % 546 := by
    rw [nsmul_eq_mul, mul_comm, ← Nat.cast_mul, ZMod.val_natCast]
  simp only [multiplierType, hval, pull]

/-- In the cyclic projection, any label colouring that avoids the terminal
colour on the pullback gives a monochromatic triangle of multiplier type. -/
theorem exists_mono_triangle {d : ℕ → Fin 6} {terminal : Fin 6} {u : ZMod 546}
    (hfive : NoFive162) (hu : 161 < addOrderOf u)
    (havoid : ∀ i : ℕ, 0 < i → i ≤ 162 → d (rep 546 (i • u).val) ≠ terminal) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b ≤ 162 ∧
      MonoTriangle (fun x y => d (edgeLabel x y)) 0 (a • u) ((a + b) • u) := by
  let f (r : ZMod 546) := ColourPresence.encode terminal (d (rep 546 r.val))
  obtain ⟨a, b, ha, hab, hsum, htri⟩ :=
    exists_mono_triangle_nsmul hfive f u (fun _ hi hib => nsmul_ne_zero hu hi hib)
  have he : (a + b) • u - a • u = b • u := by
    rw [add_comm a b, add_nsmul, add_sub_cancel_right]
  have ha' : d (edgeLabel 0 (a • u)) ≠ terminal := by
    simpa only [edgeLabel, sub_zero] using havoid a ha (by omega)
  have hb' : d (edgeLabel (a • u) ((a + b) • u)) ≠ terminal := by
    simpa only [edgeLabel, he] using havoid b (by omega) (by omega)
  have hc' : d (edgeLabel 0 ((a + b) • u)) ≠ terminal := by
    simpa only [edgeLabel, sub_zero] using havoid (a + b) (by omega) hsum
  exact ⟨a, b, ha, hab, hsum, htri.xy_ne, htri.yz_ne, htri.xz_ne,
    ColourPresence.encode_injective ha' hb' htri.xy_eq_yz,
    ColourPresence.encode_injective hb' hc' htri.yz_eq_xz⟩

/-- The multiplier passes the test for any label colouring avoiding the
terminal colour on the positive unsigned labels. -/
theorem passes_test_of_nonterminal {d : ℕ → Fin 6} {terminal : Fin 6} {u : ZMod 546}
    (hfive : NoFive162) (hu : 161 < addOrderOf u)
    (hd : ∀ q : ℕ, 0 < q → q ≤ 273 → d q ≠ terminal) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b ≤ 162 ∧
      multiplierType u a b ∈ monoTypes d := by
  have havoid (i : ℕ) (hi : 0 < i) (him : i ≤ 162) :
      d (rep 546 (i • u).val) ≠ terminal := by
    have hpos := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (nsmul_ne_zero hu hi him))
    have hlt := ZMod.val_lt (i • u)
    have h := rep_bounds hpos hlt
    have hb : rep 546 (i • u).val ≤ 273 := by unfold rep; omega
    exact hd _ h.1 hb
  obtain ⟨a, b, ha, hab, hsum, htri⟩ := exists_mono_triangle hfive hu havoid
  exact ⟨a, b, ha, hab, hsum, 0, a • u, (a + b) • u, htri, (triangleType_nsmul u a b).symm⟩

/-- Every eligible endpoint choice passes the 162-site test for every
multiplier whose order exceeds 161. -/
theorem passes_test {c : ℕ → Fin 6} {endpoint : ℕ → ℕ} {u : ZMod 546}
    (hfive : NoFive162) (hu : 161 < addOrderOf u)
    (hchoice : ∀ q : ℕ, 0 < q → q ≤ 273 →
      (endpoint q = q ∨ endpoint q = 546 - q) ∧ c (endpoint q) ≠ c 546) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b ≤ 162 ∧
      multiplierType u a b ∈ monoTypes (c ∘ endpoint) :=
  passes_test_of_nonterminal hfive hu (fun q hq hq' => (hchoice q hq hq').2)

/-- The project's standard endpoint selection gives one eligible projection
for each proper word. -/
theorem passes_test_selected {c : ℕ → Fin 6} {u : ZMod 546}
    (hc : Proper 546 c) (hfive : NoFive162) (hu : 161 < addOrderOf u) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ b ∧ a + b ≤ 162 ∧
      multiplierType u a b ∈ monoTypes (c ∘ selected (n := 546) c) := by
  apply passes_test_of_nonterminal hfive hu (terminal := c 546)
  intro q hq hq'
  exact (selected_available hc hq (by omega)).1

end ClassicalSchur.Multiplier162
