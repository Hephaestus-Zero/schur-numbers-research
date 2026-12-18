/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ElevenExceptionalEdges
import ClassicalSchur.ExclusivePalette182

/-!
# Eleven sites in a translated intersection of majority classes

Apply the eleven-site count and pivot bound from the December 17, 2026
early-witness audit to the projection of a proper word. A noncentral
difference with a majority colour can use only one of the two remaining
colours. The antipodal step 91 always contributes to the exceptional count.
-/

namespace ClassicalSchur.Translated182

open Finset ElevenExceptionalEdges

variable {w : ℕ → Fin 6} {i j k l : Fin 6} {u v : Fin 182}
  {p : Fin 11 → Fin 182}

/-- Exceptional neighbours in the labelled set of eleven sites. -/
def exceptionalNeighbours (w : ℕ → Fin 6) (p : Fin 11 → Fin 182) (x : Fin 11) :
    Finset (Fin 11) :=
  (univ.erase x).filter fun y => p y - p x = 91 ∨ p y - p x ∉ good w

private def colourGraph (w : ℕ → Fin 6) (p : Fin 11 → Fin 182) (k : Fin 6) :
    Graph (Fin 11) where
  nbr x := (univ.erase x).filter fun y => p y - p x ≠ 91 ∧ p y - p x ∈ majority w k
  symm := by
    have flip {x y : Fin 11} (h : y ≠ x ∧ p y - p x ≠ 91 ∧ p y - p x ∈ majority w k) :
        x ≠ y ∧ p x - p y ≠ 91 ∧ p x - p y ∈ majority w k := by
      refine ⟨h.1.symm, fun he => h.2.1 ?_, ?_⟩
      · rw [← neg_sub (p x), he]
        decide
      · rw [← neg_sub (p y)]
        exact majority_neg h.2.2
    intro x y
    simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨flip, flip⟩
  loopless x := by simp

private theorem edge {x y : Fin 11} :
    y ∈ (colourGraph w p k).nbr x ↔
      y ≠ x ∧ p y - p x ≠ 91 ∧ p y - p x ∈ majority w k := by
  simp only [colourGraph, mem_filter, mem_erase, mem_univ, and_true]

private theorem colour_good (hw : MixedPairCore.Proper 546 w)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hinj : Function.Injective p)
    (hp : ∀ x, p x ∈ shift (majority w i) u ∩ shift (majority w j) v) :
    Good (colourGraph w p k) where
  cap x := by
    have sub : ((colourGraph w p k).nbr x).image p ⊆
        shift (majority w i) u ∩ shift (majority w j) v ∩ shift (majority w k) (p x) := by
      intro t ht
      obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
      exact mem_inter.mpr ⟨hp y, mem_shift.mpr (edge.mp hy).2.2⟩
    have bound := (card_le_card sub).trans
      ((majority_classes hw (five_test hw) hij hik hjk).triple u v (p x))
    rwa [card_image_of_injective _ hinj] at bound
  triangle := by
    intro x y hxy
    apply disjoint_left.mpr
    intro z hxz hyz
    apply majority_free hw k _ (edge.mp hxy).2.2 _ (edge.mp hyz).2.2
    rw [sub_add_sub_cancel]
    exact (edge.mp hxz).2.2

/-- Every positive lift of either sign of a difference within one translate
avoids that translate's colour. -/
private theorem avoid_shift (hw : MixedPairCore.Proper 546 w)
    {a b : Fin 182} (ha : a ∈ shift (majority w i) u) (hb : b ∈ shift (majority w i) u)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 546)
    (hs : residue d = b - a ∨ residue d = -(b - a)) : w d ≠ i := by
  rcases hs with h | h
  · exact two_good hw (mem_shift.mp ha) (mem_shift.mp hb) hd hd' (by rw [h]; abel)
  · exact two_good hw (mem_shift.mp hb) (mem_shift.mp ha) hd hd' (by rw [h]; abel)

/-- The nonspecial colours. Every majority colour lies in this set. -/
private def nonspecial (w : ℕ → Fin 6) : Finset (Fin 6) :=
  (univ.erase (w 182)).erase (w 364)

private theorem mem_nonspecial (hw : MixedPairCore.Proper 546 w)
    {a : Fin 182} (h : a ∈ majority w i) : i ∈ nonspecial w := by
  have h₁ : w 182 ≠ i := two_good hw h h (by decide) (by decide) (add_zero a)
  have h₂ : w 364 ≠ i := two_good hw h h (by decide) (by decide) (add_zero a)
  exact mem_erase.mpr ⟨h₂.symm, mem_erase.mpr ⟨h₁.symm, mem_univ _⟩⟩

private def remaining (w : ℕ → Fin 6) (i j : Fin 6) : Finset (Fin 6) :=
  ((nonspecial w).erase i).erase j

private theorem others (hw : MixedPairCore.Proper 546 w) (hij : i ≠ j)
    (hp : ∀ x, p x ∈ shift (majority w i) u ∩ shift (majority w j) v) :
    ∃ k l, k ≠ l ∧ remaining w i j = {k, l} := by
  obtain ⟨ha, hb⟩ := mem_inter.mp (hp 0)
  have hi := mem_nonspecial hw (mem_shift.mp ha)
  have hj := mem_nonspecial hw (mem_shift.mp hb)
  have hspec : w 182 ≠ w 364 :=
    fun he => hw 182 182 (by decide) (by decide) (by decide) ⟨rfl, he⟩
  apply card_eq_two.mp
  unfold remaining
  rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩), card_erase_of_mem hi]
  unfold nonspecial
  rw [card_erase_of_mem (by simp [hspec.symm]), card_erase_of_mem (mem_univ _)]
  simp

private theorem graph_rules (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364)
    (hij : i ≠ j) (hkl : k ≠ l) (he : remaining w i j = {k, l})
    (hinj : Function.Injective p)
    (hp : ∀ x, p x ∈ shift (majority w i) u ∩ shift (majority w j) v) :
    Rules (colourGraph w p k) (colourGraph w p l) := by
  have cap (c : Fin 6) (hc : c ∈ remaining w i j) : Good (colourGraph w p c) := by
    obtain ⟨hj, hc⟩ := mem_erase.mp hc
    exact colour_good hw hij (mem_erase.mp hc).1.symm hj.symm hinj hp
  refine ⟨cap k (by simp [he]), cap l (by simp [he]), ?_, ?_⟩
  · exact fun _ => disjoint_left.mpr fun _ hy hz =>
      disjoint_left.mp (majority_disjoint hkl) (edge.mp hy).2.2 (edge.mp hz).2.2
  intro x y z t hxy hxz hyt hzt
  by_contra hne
  apply not_two_colour_liftPalette hw hL (sub_ne_zero.mpr (hinj.ne (Ne.symm hne)))
  intro d hd hd' hs
  by_contra hn
  have ns : w d ∈ nonspecial w := by
    simpa [nonspecial, and_comm] using hn
  obtain ⟨hyi, hyj⟩ := mem_inter.mp (hp y)
  obtain ⟨hzi, hzj⟩ := mem_inter.mp (hp z)
  have rem : w d ∈ remaining w i j :=
    mem_erase.mpr ⟨avoid_shift hw hyj hzj hd hd' hs,
      mem_erase.mpr ⟨avoid_shift hw hyi hzi hd hd' hs, ns⟩⟩
  rw [he, mem_insert, mem_singleton] at rem
  rcases rem with hk | hl
  · exact avoid_shift hw (mem_shift.mpr (edge.mp hxy).2.2)
      (mem_shift.mpr (edge.mp hxz).2.2) hd hd' hs hk
  · have ty := (colourGraph w p l).symm.mp hyt
    have tz := (colourGraph w p l).symm.mp hzt
    exact avoid_shift hw (mem_shift.mpr (edge.mp ty).2.2)
      (mem_shift.mpr (edge.mp tz).2.2) hd hd' hs hl

private theorem difference_colour (hw : MixedPairCore.Proper 546 w)
    (he : remaining w i j = {k, l})
    (hp : ∀ x, p x ∈ shift (majority w i) u ∩ shift (majority w j) v)
    (x y : Fin 11) :
    p y - p x ∈ good w ↔ p y - p x ∈ majority w k ∨ p y - p x ∈ majority w l := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_good.mp h
    obtain ⟨d, hd⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_majority.mp hc))
    obtain ⟨hd0, _, hdr, hdc⟩ := mem_lifts.mp hd
    have hs : residue d.val = p y - p x ∨ residue d.val = -(p y - p x) := Or.inl hdr
    obtain ⟨hxi, hxj⟩ := mem_inter.mp (hp x)
    obtain ⟨hyi, hyj⟩ := mem_inter.mp (hp y)
    have rem : c ∈ remaining w i j := by
      have hi := avoid_shift hw hxi hyi hd0 (by omega) hs
      have hj := avoid_shift hw hxj hyj hd0 (by omega) hs
      rw [hdc] at hi hj
      exact mem_erase.mpr ⟨hj, mem_erase.mpr ⟨hi, mem_nonspecial hw hc⟩⟩
    rw [he, mem_insert, mem_singleton] at rem
    rcases rem with rfl | rfl
    · exact Or.inl hc
    · exact Or.inr hc
  · exact fun h => mem_good.mpr (h.elim (fun hk => ⟨k, hk⟩) (fun hl => ⟨l, hl⟩))

/-- The antipode always counts. Every other exceptional step has exactly
one of its two orientations among the noncentral deficient labels. -/
theorem mem_exceptionalNeighbours_of_injective (hi : Function.Injective p) (x y : Fin 11) :
    y ∈ exceptionalNeighbours w p x ↔
    p y - p x = 91 ∨ p y - p x ∈ deficientPairs (good w) ∨ p x - p y ∈ deficientPairs (good w) := by
  simp only [exceptionalNeighbours, mem_filter, mem_erase, mem_univ, and_true]
  have nz : p y - p x ≠ 0 ↔ y ≠ x := by rw [sub_ne_zero, hi.ne_iff]
  rw [← neg_sub (p y) (p x)]
  generalize he : p y - p x = r at *
  have opp : -r ∉ good w ↔ r ∉ good w := by
    constructor
    · exact fun h k => h (good_neg w _ k)
    · exact fun h k => h (by simpa using good_neg w _ k)
  simp only [deficientPairs, mem_filter, mem_univ, true_and, neg_neg, opp]
  rw [← nz]
  by_cases h : r = 0
  · simp [h]
  rw [Fin.val_neg, ite_eq_right h]
  have hr : 0 < r.val := Fin.pos_iff_ne_zero.mpr h
  have h91 : r = 91 ↔ r.val = 91 := Fin.ext_iff
  rw [h91]
  by_cases h' : r ∈ good w <;> simp [h, h']
  omega

/-- The label is noncentral and deficient, and both signs omit the two
specified colours on all of their positive lifts through 546. -/
def PairAvailable (w : ℕ → Fin 6) (i j : Fin 6) (r : Fin 182) : Prop :=
  r ∈ deficientPairs (good w) ∧ LiftPalette w r ({i, j}ᶜ)

/-- On a translated intersection the exceptional steps are precisely those
used by the available-label census, including the reserved antipode. -/
theorem mem_exceptionalNeighbours_of_intersection (hw : MixedPairCore.Proper 546 w)
    (hinj : Function.Injective p)
    (hp : ∀ x, p x ∈ shift (majority w i) u ∩ shift (majority w j) v) (x y : Fin 11) :
    y ∈ exceptionalNeighbours w p x ↔
    p y - p x = 91 ∨ PairAvailable w i j (p y - p x) ∨ PairAvailable w i j (p x - p y) := by
  have palette (a b : Fin 11) : LiftPalette w (p b - p a) ({i, j}ᶜ) := by
    obtain ⟨hai, haj⟩ := mem_inter.mp (hp a)
    obtain ⟨hbi, hbj⟩ := mem_inter.mp (hp b)
    intro d hd hd' hs
    have hi := avoid_shift hw hai hbi hd hd' hs
    have hj := avoid_shift hw haj hbj hd hd' hs
    simpa using And.intro hi hj
  rw [mem_exceptionalNeighbours_of_injective hinj]
  simp only [PairAvailable, palette, and_true]

/-- When the terminal colour occurs at 182 or 364, eleven distinct sites
in a translated pair intersection have at least 44 directed exceptional
pairs. At some site of exceptional degree `h`
there are at least `12 + (h - 4)²` non-returning exceptional two-step walks. -/
theorem eleven_projection (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364)
    (hij : i ≠ j) (hinj : Function.Injective p)
    (hp : ∀ x, p x ∈ shift (majority w i) u ∩ shift (majority w j) v) :
    (44 ≤ ∑ x, #(exceptionalNeighbours w p x)) ∧
    ∃ x, 12 + Nat.dist #(exceptionalNeighbours w p x) 4 ^ 2 ≤
      ∑ y ∈ exceptionalNeighbours w p x, (#(exceptionalNeighbours w p y) - 1) := by
  obtain ⟨k, l, hkl, he⟩ := others hw hij hp
  have rules := graph_rules hw hL hij hkl he hinj hp
  have eq : exceptionalNeighbours w p =
      (exceptional (colourGraph w p k) (colourGraph w p l)).nbr := by
    funext x
    ext y
    simp only [exceptionalNeighbours, exceptional, mem_filter, mem_sdiff, mem_union,
      mem_erase, mem_univ, and_true, edge, difference_colour hw he hp x y]
    by_cases hxy : y = x
    · simp [hxy]
    by_cases hstep : p y - p x = 91 <;> simp [hxy, hstep]
  rw [eq]
  exact ⟨exceptional_degree_sum rules (Fintype.card_fin 11),
    exceptional_pivot rules (Fintype.card_fin 11)⟩

end ClassicalSchur.Translated182
