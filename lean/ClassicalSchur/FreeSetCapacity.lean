/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.MixedPairCore
import ClassicalSchur.Basic

/-!
# Capacities of difference-free sets on the 546-cycle

Fix a colouring `c` of `[1, 546]`. For a set `A` of colours, a set `X` of
residues modulo 546 is `A`-free when no difference `t` of two of its points
has `c t ∈ A` or `c (546 - t) ∈ A`. `Cap c A n` says every `A`-free set has
at most `n` points.

* `cap_all`: under properness, a set free of every colour other than
  `c 546` has at most one point.
* `cap_pivot`: fix a point `x` of an `A`-free set. Sort the other points by
  the colour of their difference from `x`. Outside a set `R` of reserved
  differences, the points of one colour `b` form an `(A ∪ {b})`-free set,
  provided `R` meets every conflict pair of colour `b`. A packing of `R` by
  pairs with a forbidden difference saves one point per pair.
* `cap_pivot_div`: if the bound of `cap_pivot` were attained, every
  reserved difference outside the packing would translate the set into
  itself. So the set is a union of cosets of the subgroup these differences
  generate, and its size is a multiple of the subgroup's order.
* `colour_sites_card` bounds the sites of one colour by the capacity of
  that colour plus a cover of its conflict pairs.
* `card_mod_two_of_symm` gives the parity of a set closed under
  `t ↦ 546 - t`.

The hypotheses are semantic statements about `c`. Checking them for a
particular colouring of finitely many sites is left to the callers.
-/

namespace ClassicalSchur.FreeSetCapacity

open MixedPairCore

/-- The forward difference from `x` to `y` on the 546-cycle. -/
def gap (x y : Fin 546) : ℕ := (y.val + 546 - x.val) % 546

/-- The residue reached from `x` by the forward difference `t`. -/
def shift (x : Fin 546) (t : ℕ) : Fin 546 := ⟨(x.val + t) % 546, Nat.mod_lt _ (by decide)⟩

theorem gap_lt (x y : Fin 546) : gap x y < 546 := Nat.mod_lt _ (by decide)

theorem gap_pos {x y : Fin 546} (h : x ≠ y) : 0 < gap x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hne : x.val ≠ y.val := fun e => h (Fin.ext e)
  unfold gap
  omega

theorem gap_swap {x y : Fin 546} (h : x ≠ y) : gap y x = 546 - gap x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hne : x.val ≠ y.val := fun e => h (Fin.ext e)
  unfold gap
  omega

theorem shift_gap (x y : Fin 546) : shift x (gap x y) = y := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  simp only [shift, gap]
  omega

theorem gap_shift (x : Fin 546) {t : ℕ} (ht : t < 546) : gap x (shift x t) = t := by
  have hx := x.isLt
  simp only [shift, gap]
  omega

theorem shift_shift (x : Fin 546) (a b : ℕ) : shift (shift x a) b = shift x (a + b) := by
  apply Fin.ext
  simp only [shift]
  omega

theorem shift_mod (x : Fin 546) (a : ℕ) : shift x (a % 546) = shift x a := by
  apply Fin.ext
  simp only [shift]
  omega

theorem shift_zero (x : Fin 546) : shift x 0 = x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [shift]
  omega

theorem gap_eq_sub {x y z : Fin 546} (h : gap x y < gap x z) :
    gap y z = gap x z - gap x y := by
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  unfold gap at h ⊢
  omega

theorem gap_zero (y : Fin 546) : gap 0 y = y.val := by
  have hy := y.isLt
  simp only [gap, Fin.val_zero]
  omega

/-- No difference of two points of `X` has an endpoint colour in `A`. -/
def Free (c : ℕ → Fin 6) (A : Finset (Fin 6)) (X : Finset (Fin 546)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c (gap x y) ∉ A ∧ c (546 - gap x y) ∉ A

/-- Every `A`-free set has at most `n` points. -/
def Cap (c : ℕ → Fin 6) (A : Finset (Fin 6)) (n : ℕ) : Prop :=
  ∀ X, Free c A X → X.card ≤ n

theorem Free.anti {c : ℕ → Fin 6} {A B : Finset (Fin 6)} {X : Finset (Fin 546)}
    (hAB : A ⊆ B) (h : Free c B X) : Free c A X :=
  fun x hx y hy hxy =>
    ⟨fun m => (h x hx y hy hxy).1 (hAB m), fun m => (h x hx y hy hxy).2 (hAB m)⟩

theorem Free.subset {c : ℕ → Fin 6} {A : Finset (Fin 6)} {X Y : Finset (Fin 546)}
    (hYX : Y ⊆ X) (h : Free c A X) : Free c A Y :=
  fun x hx y hy hxy => h x (hYX hx) y (hYX hy) hxy

theorem Cap.mono {c : ℕ → Fin 6} {A B : Finset (Fin 6)} {n : ℕ}
    (hAB : A ⊆ B) (h : Cap c A n) : Cap c B n :=
  fun X hX => h X (hX.anti hAB)

theorem Cap.le {c : ℕ → Fin 6} {A : Finset (Fin 6)} {n m : ℕ}
    (hnm : n ≤ m) (h : Cap c A n) : Cap c A m :=
  fun X hX => (h X hX).trans hnm

theorem Cap.congr {c : ℕ → Fin 6} {A B : Finset (Fin 6)} {n : ℕ}
    (hAB : A = B) (h : Cap c A n) : Cap c B n := hAB ▸ h

/-- If every difference has an endpoint colour in `A`, an `A`-free set has
at most one point. -/
theorem cap_one {c : ℕ → Fin 6} {A : Finset (Fin 6)}
    (hall : ∀ t, 0 < t → t < 546 → c t ∈ A ∨ c (546 - t) ∈ A) : Cap c A 1 := by
  intro X hX
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hxy
  have h := hX x hx y hy hxy
  rcases hall (gap x y) (gap_pos hxy) (gap_lt x y) with h' | h'
  · exact h.1 h'
  · exact h.2 h'

/-- Under properness `t` and `546 - t` are never both coloured `c 546`. -/
theorem cap_all {c : ℕ → Fin 6} (hc : Proper 546 c) :
    Cap c (Finset.univ.erase (c 546)) 1 := by
  apply cap_one
  intro t ht htn
  by_cases h : c t = c 546
  · right
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro h'
    exact hc t (546 - t) (by omega) (by omega) (by omega)
      ⟨h.trans h'.symm, by rw [show t + (546 - t) = 546 by omega]; exact h'⟩
  · left
    simp [h]

/-- The reserved differences `Cb` meet every conflict pair of colour `b`:
two differences `u < v` of colour `b` whose own difference `v - u` would
fail the extra condition only through `546 - (v - u)`. -/
def Cover (c : ℕ → Fin 6) (A : Finset (Fin 6)) (b : Fin 6) (Cb : Finset ℕ) : Prop :=
  ∀ u v, 0 < u → u < v → v < 546 → c u = b → c v = b →
    c (546 - u) ∉ A → c (546 - v) ∉ A → c (v - u) ∉ A → c (v - u) ≠ b →
    c (546 - v) ≠ b → c (546 - (v - u)) = b → u ∈ Cb ∨ v ∈ Cb

/-- The points of `X` whose difference from `x` has colour `b`, outside the
reserved differences `Cb`. -/
def classAt (c : ℕ → Fin 6) (X : Finset (Fin 546)) (x : Fin 546) (b : Fin 6)
    (Cb : Finset ℕ) : Finset (Fin 546) :=
  X.filter fun y => y ≠ x ∧ c (gap x y) = b ∧ gap x y ∉ Cb

theorem mem_classAt {c : ℕ → Fin 6} {X : Finset (Fin 546)} {x y : Fin 546} {b : Fin 6}
    {Cb : Finset ℕ} :
    y ∈ classAt c X x b Cb ↔ y ∈ X ∧ y ≠ x ∧ c (gap x y) = b ∧ gap x y ∉ Cb := by
  simp [classAt]

private theorem class_pair {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)}
    {X : Finset (Fin 546)} {x : Fin 546} {b : Fin 6} {Cb : Finset ℕ}
    (hX : Free c A X) (hx : x ∈ X) (hcov : Cover c A b Cb) {y z : Fin 546}
    (hy : y ∈ classAt c X x b Cb) (hz : z ∈ classAt c X x b Cb)
    (hlt : gap x y < gap x z) :
    c (gap y z) ∉ insert b A ∧ c (546 - gap y z) ∉ insert b A := by
  obtain ⟨hyX, hyx, hyb, hyC⟩ := mem_classAt.mp hy
  obtain ⟨hzX, hzx, hzb, hzC⟩ := mem_classAt.mp hz
  have hu : 0 < gap x y := gap_pos (Ne.symm hyx)
  have hv : gap x z < 546 := gap_lt x z
  have hyz : y ≠ z := by
    intro e
    subst e
    omega
  have hgap : gap y z = gap x z - gap x y := gap_eq_sub hlt
  have hfree := hX y hyX z hzX hyz
  have hxy := hX x hx y hyX (Ne.symm hyx)
  have hxz := hX x hx z hzX (Ne.symm hzx)
  rw [hgap] at hfree ⊢
  generalize gap x y = u at *
  generalize gap x z = v at *
  have hw : c (v - u) ≠ b := by
    intro h
    exact hc u (v - u) (by omega) (by omega) (by omega)
      ⟨hyb.trans h.symm, by rw [show u + (v - u) = v by omega]; exact h.trans hzb.symm⟩
  have hw' : c (546 - (v - u)) ≠ b := by
    intro h
    by_cases hv' : c (546 - v) = b
    · exact hc (546 - v) u (by omega) (by omega) (by omega)
        ⟨hv'.trans hyb.symm,
          by rw [show 546 - v + u = 546 - (v - u) by omega]; exact hyb.trans h.symm⟩
    · rcases hcov u v hu hlt hv hyb hzb hxy.2 hxz.2 hfree.1 hw hv' h with h1 | h1
      · exact hyC h1
      · exact hzC h1
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, not_or]
    exact ⟨hw, hfree.1⟩
  · simp only [Finset.mem_insert, not_or]
    exact ⟨hw', hfree.2⟩

/-- Outside a cover of its conflict pairs, a colour class at a pivot is free
of one more colour. -/
theorem class_free {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)}
    {X : Finset (Fin 546)} {x : Fin 546} {b : Fin 6} {Cb : Finset ℕ}
    (hX : Free c A X) (hx : x ∈ X) (hcov : Cover c A b Cb) :
    Free c (insert b A) (classAt c X x b Cb) := by
  intro y hy z hz hyz
  have hne : gap x y ≠ gap x z := by
    intro e
    apply hyz
    rw [← shift_gap x y, ← shift_gap x z, e]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact class_pair hc hX hx hcov hy hz h
  · have h' := class_pair hc hX hx hcov hz hy h
    have hs : gap y z = 546 - gap z y := gap_swap hyz.symm
    have hlt := gap_lt z y
    rw [hs, show 546 - (546 - gap z y) = gap z y by omega]
    exact ⟨h'.2, h'.1⟩

/-- The pivot count: one point, the classes outside the reserved
differences, and the points at reserved differences. -/
theorem pivot_card {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)}
    {X : Finset (Fin 546)} {x : Fin 546} (hX : Free c A X) (hx : x ∈ X)
    (R : Finset ℕ) (C : Fin 6 → Finset ℕ) (F : Fin 6 → ℕ)
    (hF : ∀ b, b ∉ A → b ≠ c 546 → Cap c (insert b A) (F b))
    (hRL : ∀ t, 0 < t → t < 546 → c t = c 546 → c (546 - t) ∉ A → t ∈ R)
    (hCR : ∀ b, C b ⊆ R)
    (hcov : ∀ b, b ∉ A → b ≠ c 546 → Cover c A b (C b)) :
    X.card ≤ 1 + (∑ b ∈ (Finset.univ \ A).erase (c 546), F b) +
      (X.filter fun y => y ≠ x ∧ gap x y ∈ R).card := by
  classical
  set B := (Finset.univ \ A).erase (c 546) with hB
  set XR := X.filter fun y => y ≠ x ∧ gap x y ∈ R with hXR
  have hsub : X ⊆ ({x} ∪ XR) ∪ B.biUnion (fun b => classAt c X x b (C b)) := by
    intro y hy
    by_cases hyx : y = x
    · simp [hyx]
    by_cases hR : gap x y ∈ R
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      simp [hXR, hy, hyx, hR]
    · have hfree := hX x hx y hy (Ne.symm hyx)
      have hb : c (gap x y) ∈ B := by
        simp only [hB, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
        refine ⟨?_, hfree.1⟩
        intro hL
        exact hR (hRL _ (gap_pos (Ne.symm hyx)) (gap_lt x y) hL hfree.2)
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      exact ⟨_, hb, mem_classAt.mpr ⟨hy, hyx, rfl, fun h => hR (hCR _ h)⟩⟩
  have hclass : ∀ b ∈ B, (classAt c X x b (C b)).card ≤ F b := by
    intro b hb
    simp only [hB, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and] at hb
    exact hF b hb.2 hb.1 _ (class_free hc hX hx (hcov b hb.2 hb.1))
  calc X.card ≤ (({x} ∪ XR) ∪ B.biUnion (fun b => classAt c X x b (C b))).card :=
        Finset.card_le_card hsub
    _ ≤ ({x} ∪ XR).card + (B.biUnion (fun b => classAt c X x b (C b))).card :=
        Finset.card_union_le _ _
    _ ≤ (1 + XR.card) + ∑ b ∈ B, (classAt c X x b (C b)).card := by
        gcongr
        · exact (Finset.card_union_le _ _).trans (by simp)
        · exact Finset.card_biUnion_le
    _ ≤ (1 + XR.card) + ∑ b ∈ B, F b := by
        gcongr with b hb
        exact hclass b hb
    _ = 1 + (∑ b ∈ B, F b) + XR.card := by ring

/-- A packing of `R` by disjoint pairs, no pair inside `I ⊆ R`, saves one
element per pair. -/
theorem card_add_length_le {I R : Finset ℕ} (P : List (ℕ × ℕ)) (hIR : I ⊆ R)
    (hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R)
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (havoid : ∀ p ∈ P, ¬ (p.1 ∈ I ∧ p.2 ∈ I)) : I.card + P.length ≤ R.card := by
  classical
  induction P generalizing I R with
  | nil => simpa using Finset.card_le_card hIR
  | cons p P ih =>
    simp only [List.flatMap_cons, List.nodup_append, List.mem_cons, List.mem_flatMap] at hnd
    obtain ⟨hpn, hPn, hdisj⟩ := hnd
    have hp12 : p.1 ≠ p.2 := by
      intro e
      simp [e] at hpn
    have hpR := hPR p (List.mem_cons_self ..)
    set R' := (R.erase p.1).erase p.2
    set I' := (I.erase p.1).erase p.2
    have hfresh : ∀ q ∈ P, q.1 ≠ p.1 ∧ q.1 ≠ p.2 ∧ q.2 ≠ p.1 ∧ q.2 ≠ p.2 := by
      intro q hq
      have h1 := hdisj p.1 (by simp) q.1 ⟨q, hq, by simp⟩
      have h2 := hdisj p.2 (by simp) q.1 ⟨q, hq, by simp⟩
      have h3 := hdisj p.1 (by simp) q.2 ⟨q, hq, by simp⟩
      have h4 := hdisj p.2 (by simp) q.2 ⟨q, hq, by simp⟩
      exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩
    have hI'R' : I' ⊆ R' := by
      intro t ht
      simp only [I', R', Finset.mem_erase] at ht ⊢
      exact ⟨ht.1, ht.2.1, hIR ht.2.2⟩
    have hPR' : ∀ q ∈ P, q.1 ∈ R' ∧ q.2 ∈ R' := by
      intro q hq
      have hqR := hPR q (List.mem_cons_of_mem _ hq)
      have hf := hfresh q hq
      simp only [R', Finset.mem_erase]
      exact ⟨⟨hf.2.1, hf.1, hqR.1⟩, ⟨hf.2.2.2, hf.2.2.1, hqR.2⟩⟩
    have havoid' : ∀ q ∈ P, ¬ (q.1 ∈ I' ∧ q.2 ∈ I') := by
      intro q hq h
      apply havoid q (List.mem_cons_of_mem _ hq)
      simp only [I', Finset.mem_erase] at h
      exact ⟨h.1.2.2, h.2.2.2⟩
    have hIH := ih hI'R' hPR' hPn havoid'
    have hR' : R'.card + 2 = R.card := by
      have h1 : p.2 ∈ R.erase p.1 := Finset.mem_erase.mpr ⟨Ne.symm hp12, hpR.2⟩
      have e1 := Finset.card_erase_of_mem h1
      have e2 := Finset.card_erase_of_mem hpR.1
      have hpos : 0 < (R.erase p.1).card := Finset.card_pos.mpr ⟨_, h1⟩
      have hpos' : 0 < R.card := Finset.card_pos.mpr ⟨_, hpR.1⟩
      simp only [R']
      omega
    have hI' : I.card ≤ I'.card + 1 := by
      have hnot := havoid p (List.mem_cons_self ..)
      by_cases h1 : p.1 ∈ I
      · have h2 : p.2 ∉ I := fun h2 => hnot ⟨h1, h2⟩
        have e1 := Finset.card_erase_of_mem h1
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨_, h1⟩
        have : (I.erase p.1).erase p.2 = I.erase p.1 :=
          Finset.erase_eq_of_notMem (fun h => h2 (Finset.mem_of_mem_erase h))
        simp only [I', this]
        omega
      · have e0 : I.erase p.1 = I := Finset.erase_eq_of_notMem h1
        by_cases h2 : p.2 ∈ I
        · have e1 := Finset.card_erase_of_mem h2
          have hpos : 0 < I.card := Finset.card_pos.mpr ⟨_, h2⟩
          simp only [I', e0]
          omega
        · have e2 : I.erase p.2 = I := Finset.erase_eq_of_notMem h2
          simp only [I', e0, e2]
          omega
    simp only [List.length_cons]
    omega

/-- The differences from a pivot to the points at reserved differences. -/
theorem reserved_image {c : ℕ → Fin 6} {A : Finset (Fin 6)} {X : Finset (Fin 546)}
    {x : Fin 546} (hX : Free c A X) (_hx : x ∈ X) (R : Finset ℕ) (P : List (ℕ × ℕ))
    (hPf : ∀ p ∈ P, p.1 < p.2 ∧ (c (p.2 - p.1) ∈ A ∨ c (546 - (p.2 - p.1)) ∈ A)) :
    let I := (X.filter fun y => y ≠ x ∧ gap x y ∈ R).image (gap x)
    I.card = (X.filter fun y => y ≠ x ∧ gap x y ∈ R).card ∧ I ⊆ R ∧
      ∀ p ∈ P, ¬ (p.1 ∈ I ∧ p.2 ∈ I) := by
  intro I
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro y _ z _ e
    rw [← shift_gap x y, ← shift_gap x z]
    exact congrArg (shift x) e
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hy).2.2
  · intro p hp ⟨h1, h2⟩
    obtain ⟨y, hy, hy1⟩ := Finset.mem_image.mp h1
    obtain ⟨z, hz, hz2⟩ := Finset.mem_image.mp h2
    have hyX := (Finset.mem_filter.mp hy).1
    have hzX := (Finset.mem_filter.mp hz).1
    obtain ⟨hlt, hbad⟩ := hPf p hp
    have hlt' : gap x y < gap x z := by rw [hy1, hz2]; exact hlt
    have hyz : y ≠ z := by
      intro e
      subst e
      omega
    have hgap : gap y z = p.2 - p.1 := by rw [gap_eq_sub hlt', hy1, hz2]
    have hfree := hX y hyX z hzX hyz
    rw [hgap] at hfree
    rcases hbad with h | h
    · exact hfree.1 h
    · exact hfree.2 h

/-- The pivot rule. -/
theorem cap_pivot {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)}
    (R : Finset ℕ) (C : Fin 6 → Finset ℕ) (P : List (ℕ × ℕ)) (F : Fin 6 → ℕ)
    (hF : ∀ b, b ∉ A → b ≠ c 546 → Cap c (insert b A) (F b))
    (hRL : ∀ t, 0 < t → t < 546 → c t = c 546 → c (546 - t) ∉ A → t ∈ R)
    (hCR : ∀ b, C b ⊆ R)
    (hcov : ∀ b, b ∉ A → b ≠ c 546 → Cover c A b (C b))
    (hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R)
    (hPf : ∀ p ∈ P, p.1 < p.2 ∧ (c (p.2 - p.1) ∈ A ∨ c (546 - (p.2 - p.1)) ∈ A))
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup) {n : ℕ}
    (hn : 1 + (∑ b ∈ (Finset.univ \ A).erase (c 546), F b) + R.card ≤ n + P.length) :
    Cap c A n := by
  intro X hX
  rcases X.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have h1 := pivot_card hc hX hx R C F hF hRL hCR hcov
  obtain ⟨hI, hIR, havoid⟩ := reserved_image hX hx R P hPf
  have h2 := card_add_length_le P hIR hPR hnd havoid
  omega

/-- Invariance under single steps gives invariance under their sum. -/
theorem shift_sum_mem {X : Finset (Fin 546)} (gen : List ℕ)
    (hgen : ∀ t ∈ gen, ∀ y ∈ X, shift y t ∈ X) : ∀ y ∈ X, shift y gen.sum ∈ X := by
  induction gen with
  | nil =>
    intro y hy
    simpa [shift_zero] using hy
  | cons t gen ih =>
    intro y hy
    have h1 := hgen t (List.mem_cons_self ..) y hy
    have h2 := ih (fun s hs => hgen s (List.mem_cons_of_mem _ hs)) _ h1
    rwa [shift_shift] at h2

private theorem rep_lt {s k g m : ℕ} (hs : s < g) (hk : k < m) : s + k * g < m * g := by
  have h : (k + 1) * g ≤ m * g := Nat.mul_le_mul_right _ hk
  rw [Nat.add_mul, one_mul] at h
  omega

/-- A set invariant under the step `g`, a divisor of 546, has a multiple of
`546 / g` points. -/
theorem orbit_dvd {X : Finset (Fin 546)} {g : ℕ} (hg : 0 < g) (hgd : g ∣ 546)
    (hinv : ∀ y ∈ X, shift y g ∈ X) : 546 / g ∣ X.card := by
  classical
  obtain ⟨m, hm⟩ := hgd
  have hm' : 546 / g = m := by rw [hm, Nat.mul_div_cancel_left _ hg]
  have hmg : m * g = 546 := by rw [Nat.mul_comm]; exact hm.symm
  rw [hm']
  have hiter : ∀ k, ∀ y ∈ X, shift y (k * g) ∈ X := by
    intro k
    induction k with
    | zero =>
      intro y hy
      simpa [shift_zero] using hy
    | succ k ih =>
      intro y hy
      have h := hinv _ (ih y hy)
      rwa [shift_shift, show k * g + g = (k + 1) * g by ring] at h
  set S0 := X.filter fun y => y.val < g with hS0
  have himage : X = (S0 ×ˢ Finset.range m).image (fun p => shift p.1 (p.2 * g)) := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image]
      have hylt := y.isLt
      have hdm := Nat.mod_add_div y.val g
      have hsg : y.val % g < g := Nat.mod_lt _ hg
      have hk : y.val / g < m := by
        rw [Nat.div_lt_iff_lt_mul hg, hmg]
        exact hylt
      set s := y.val % g
      set k := y.val / g
      have hkg : g * k = k * g := Nat.mul_comm _ _
      have hmk : (m - k) * g = m * g - k * g := Nat.sub_mul _ _ _
      have hkm : k * g ≤ m * g := Nat.mul_le_mul_right _ hk.le
      let s0 : Fin 546 := ⟨s, by omega⟩
      have hs0 : s0 = shift y ((m - k) * g) := by
        apply Fin.ext
        simp only [shift, s0]
        rw [hmk]
        omega
      have hs0X : s0 ∈ X := by
        rw [hs0]
        exact hiter _ y hy
      refine ⟨(s0, k), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range, hS0, Finset.mem_filter]
        exact ⟨⟨hs0X, hsg⟩, hk⟩
      · apply Fin.ext
        simp only [shift, s0]
        omega
    · intro hy
      obtain ⟨⟨s, k⟩, hp, rfl⟩ := Finset.mem_image.mp hy
      simp only [Finset.mem_product, Finset.mem_range, hS0, Finset.mem_filter] at hp
      exact hiter k s hp.1.1
  have hinj : Set.InjOn (fun p : Fin 546 × ℕ => shift p.1 (p.2 * g))
      ↑(S0 ×ˢ Finset.range m) := by
    rintro ⟨s, k⟩ hp ⟨s', k'⟩ hp' e
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range, hS0,
      Finset.mem_filter] at hp hp'
    have hv := congrArg Fin.val e
    simp only [shift] at hv
    have hlt1 := rep_lt hp.1.2 hp.2
    have hlt2 := rep_lt hp'.1.2 hp'.2
    rw [hmg] at hlt1 hlt2
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hmod := congrArg (· % g) hv
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.1.2,
      Nat.mod_eq_of_lt hp'.1.2] at hmod
    have hss : s = s' := Fin.ext hmod
    subst hss
    have hkk : k * g = k' * g := by omega
    have : k = k' := Nat.eq_of_mul_eq_mul_right hg hkk
    rw [this]
  rw [himage, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
  exact Dvd.intro_left _ rfl

/-- The pivot rule with the equality saving: if the pivot bound `size` is
not a multiple of `546 / g`, where `g` is a sum of reserved differences
outside the packing, the bound drops by one. -/
theorem cap_pivot_div {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)}
    (R : Finset ℕ) (C : Fin 6 → Finset ℕ) (P : List (ℕ × ℕ)) (F : Fin 6 → ℕ)
    (hF : ∀ b, b ∉ A → b ≠ c 546 → Cap c (insert b A) (F b))
    (hRL : ∀ t, 0 < t → t < 546 → c t = c 546 → c (546 - t) ∉ A → t ∈ R)
    (hCR : ∀ b, C b ⊆ R)
    (hcov : ∀ b, b ∉ A → b ≠ c 546 → Cover c A b (C b))
    (hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R)
    (hPf : ∀ p ∈ P, p.1 < p.2 ∧ (c (p.2 - p.1) ∈ A ∨ c (546 - (p.2 - p.1)) ∈ A))
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (gen : List ℕ) (hgen : ∀ t ∈ gen, t ∈ R ∧ t ∉ P.flatMap fun p => [p.1, p.2])
    {g size : ℕ} (hg : 0 < g) (hgd : g ∣ 546) (hgs : gen.sum % 546 = g % 546)
    (hsize : 1 + (∑ b ∈ (Finset.univ \ A).erase (c 546), F b) + R.card = size + P.length)
    (hndvd : ¬ 546 / g ∣ size) : Cap c A (size - 1) := by
  classical
  intro X hX
  have hle := cap_pivot hc R C P F hF hRL hCR hcov hPR hPf hnd (n := size) hsize.le X hX
  by_contra hgt
  have heq : X.card = size := by omega
  have hstep : ∀ t ∈ gen, ∀ y ∈ X, shift y t ∈ X := by
    intro t ht y hy
    obtain ⟨htR, htP⟩ := hgen t ht
    have h1 := pivot_card hc hX hy R C F hF hRL hCR hcov
    obtain ⟨hI, hIR, havoid⟩ := reserved_image (x := y) hX hy R P hPf
    set I := (X.filter fun z => z ≠ y ∧ gap y z ∈ R).image (gap y)
    by_cases htI : t ∈ I
    · obtain ⟨z, hz, hzt⟩ := Finset.mem_image.mp htI
      rw [← hzt, shift_gap]
      exact (Finset.mem_filter.mp hz).1
    · have hIR' : I ⊆ R.erase t := fun s hs =>
        Finset.mem_erase.mpr ⟨fun e => htI (e ▸ hs), hIR hs⟩
      have hPR' : ∀ p ∈ P, p.1 ∈ R.erase t ∧ p.2 ∈ R.erase t := by
        intro p hp
        have hpR := hPR p hp
        have h1 : p.1 ≠ t := fun e => htP (List.mem_flatMap.mpr ⟨p, hp, by simp [e]⟩)
        have h2 : p.2 ≠ t := fun e => htP (List.mem_flatMap.mpr ⟨p, hp, by simp [e]⟩)
        exact ⟨Finset.mem_erase.mpr ⟨h1, hpR.1⟩, Finset.mem_erase.mpr ⟨h2, hpR.2⟩⟩
      have h2 := card_add_length_le P hIR' hPR' hnd havoid
      have h3 := Finset.card_erase_of_mem htR
      have hpos : 0 < R.card := Finset.card_pos.mpr ⟨t, htR⟩
      omega
  have hinv : ∀ y ∈ X, shift y g ∈ X := by
    intro y hy
    have h := shift_sum_mem gen hstep y hy
    rwa [← shift_mod, hgs, shift_mod] at h
  exact hndvd (heq ▸ orbit_dvd hg hgd hinv)

/-- The sites of one colour are bounded by its capacity and a cover of its
conflict pairs at the pivot 0. -/
theorem colour_sites_card {c : ℕ → Fin 6} (hc : Proper 546 c) {d : Fin 6}
    {Cd : Finset ℕ} {Fd : ℕ} (hF : Cap c {d} Fd) (hcov : Cover c ∅ d Cd) :
    ((Finset.range 546).filter fun t => 0 < t ∧ c t = d).card ≤ Fd + Cd.card := by
  classical
  have hX : Free c ∅ (Finset.univ : Finset (Fin 546)) := fun _ _ _ _ _ => by simp
  set K := classAt c Finset.univ 0 d Cd
  have hK : K.card ≤ Fd := by
    have := class_free hc hX (Finset.mem_univ 0) hcov
    rw [show (insert d ∅ : Finset (Fin 6)) = {d} by rfl] at this
    exact hF K this
  have hsub : ((Finset.range 546).filter fun t => 0 < t ∧ c t = d) ⊆ K.image Fin.val ∪ Cd := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    by_cases htC : t ∈ Cd
    · exact Finset.mem_union_right _ htC
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      refine ⟨⟨t, ht.1⟩, ?_, rfl⟩
      rw [mem_classAt, gap_zero]
      refine ⟨Finset.mem_univ _, ?_, ht.2.2, htC⟩
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
  calc _ ≤ (K.image Fin.val ∪ Cd).card := Finset.card_le_card hsub
    _ ≤ (K.image Fin.val).card + Cd.card := Finset.card_union_le _ _
    _ ≤ K.card + Cd.card := by gcongr; exact Finset.card_image_le
    _ ≤ Fd + Cd.card := by gcongr

/-- A set of sites in `[1, 545]` closed under `t ↦ 546 - t` has odd size
exactly when it contains 273. -/
theorem card_mod_two_of_symm (M : Finset ℕ) (hM : ∀ t ∈ M, 0 < t ∧ t < 546)
    (hsym : ∀ t ∈ M, 546 - t ∈ M) :
    M.card % 2 = if 273 ∈ M then 1 else 0 := by
  classical
  set lo := M.filter (· < 273)
  set hi := M.filter (273 < ·)
  set mid := M.filter (· = 273)
  have hsplit : M.card = lo.card + mid.card + hi.card := by
    have e1 : lo.card + (M.filter (fun t => ¬ t < 273)).card = M.card :=
      Finset.card_filter_add_card_filter_not (s := M) (fun t => t < 273)
    have e2 := Finset.card_filter_add_card_filter_not
      (s := M.filter (fun t => ¬ t < 273)) (fun t => t = 273)
    have h1 : (M.filter (fun t => ¬ t < 273)).filter (fun t => t = 273) = mid := by
      ext t
      simp only [mid, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h, _⟩, h'⟩
        exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨h, by omega⟩, h'⟩
    have h2 : (M.filter (fun t => ¬ t < 273)).filter (fun t => ¬ t = 273) = hi := by
      ext t
      simp only [hi, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h, h1⟩, h2⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, h'⟩
        exact ⟨⟨h, by omega⟩, by omega⟩
    rw [h1, h2] at e2
    omega
  have hhi : hi = lo.image (fun t => 546 - t) := by
    ext t
    simp only [hi, lo, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ht, hlt⟩
      have hb := hM t ht
      exact ⟨546 - t, ⟨hsym t ht, by omega⟩, by omega⟩
    · rintro ⟨s, ⟨hs, hlt⟩, rfl⟩
      exact ⟨hsym s hs, by omega⟩
  have hcard : hi.card = lo.card := by
    rw [hhi]
    apply Finset.card_image_of_injOn
    intro s hs s' hs' e
    have hb := hM s (Finset.mem_filter.mp hs).1
    have hb' := hM s' (Finset.mem_filter.mp hs').1
    simp only at e
    omega
  have hmid : mid.card = if 273 ∈ M then 1 else 0 := by
    split_ifs with h
    · have : mid = {273} := by
        ext t
        simp only [mid, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · exact fun h' => h'.2
        · rintro rfl
          exact ⟨h, rfl⟩
      rw [this, Finset.card_singleton]
    · have : mid = ∅ := by
        ext t
        simp only [mid, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        rintro ht rfl
        exact h ht
      rw [this, Finset.card_empty]
  rw [hsplit, hcard, hmid]
  split_ifs <;> omega

end ClassicalSchur.FreeSetCapacity
