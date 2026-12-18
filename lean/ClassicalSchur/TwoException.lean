/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.TwoExceptionPalette
import ClassicalSchur.TwoExceptionCosets
import ClassicalSchur.TwoExceptionDegree

/-!
# Two exceptional unsigned differences

The graph theorem of `research/five-split-strengthening/two.md`, with one
of the two exceptions already fixed by the triangle on 0, 182 and 364.
-/

namespace ClassicalSchur.TwoException

open Finset

variable {c : Vertex → Colour} {d : Vertex} {A : Colour}

private theorem weak_base (hsym : ∀ x, c (-x) = c x) (ht : Covered c (offsets d)) :
    Bound c (offsets d) 1 2 4 := by
  intro S V hS hV
  obtain ⟨i, rfl⟩ := card_eq_one.mp hS
  have h := (ht.matched hV).card_le (by
    intro u hu
    obtain ⟨he, hi⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨neg_mem_offsets he, by rwa [hsym]⟩)
  omega

/-- Any failure of the ordinary palette estimate forces the order-six
subgroup to have a single colour on its nonzero elements. -/
theorem forced_orbit (hd : 0 < d.val) (hd' : d.val < 273) (hne : d ≠ 182)
    (hsym : ∀ x, c (-x) = c x) (ht : Covered c (offsets d)) :
    d = 91 ∧ c 91 = c 182 ∧ c 273 = c 182 := by
  by_contra hbad
  have h4 := four_offsets hd hd' hne
  suffices hb : Bound c (offsets d) 1 2 2 from hb.impossible ht h4.le
  intro S V hS hV
  obtain ⟨i, rfl⟩ := card_eq_one.mp hS
  have h := ht.matched hV
  by_cases ha : c 182 = i <;> by_cases hb : c d = i
  · have hact : active c (offsets d) {i} = offsets d := by
      simp [active, offsets, filter_insert, filter_singleton, hsym, ha, hb]
    rw [hact] at h ⊢
    rw [h4]
    by_contra! h5
    obtain ⟨hd91, x, hx, y, hy, hxy, heq⟩ := h.five hd hd' hne (by omega)
    have hc := mem_singleton.mp (hV y hy x hx hxy)
    rw [heq] at hc
    exact hbad ⟨hd91, by rw [← hd91, hb, ha], hc.trans ha.symm⟩
  · have hact : active c (offsets d) {i} = {182, -182} := by
      simp [active, offsets, filter_insert, filter_singleton, hsym, ha, hb]
    rw [hact] at h ⊢
    have := h.card_le_three (by decide) (by decide)
    rw [card_pair (by decide)]
    omega
  · have hact : active c (offsets d) {i} = {d, -d} := by
      simp [active, offsets, filter_insert, filter_singleton, hsym, ha, hb]
    rw [hact] at h ⊢
    have := h.card_le_three hd hd'
    have hne' : d ≠ -d := by
      intro he
      have hv := val_neg_label hd
      rw [← he] at hv
      omega
    rw [card_pair hne']
    omega
  · have hact : active c (offsets d) {i} = ∅ := by
      simp [active, offsets, filter_insert, filter_singleton, hsym, ha, hb]
    have := weak_base hsym ht {i} V (card_singleton _) hV
    rw [hact, card_empty] at this ⊢
    omega

private theorem active_orbit (hsym : ∀ x, c (-x) = c x)
    (h91 : c 91 = A) (h182 : c 182 = A) (S : Finset Colour) :
    active c (offsets 91) S = if A ∈ S then offsets 91 else ∅ := by
  by_cases ha : A ∈ S <;> simp [active, offsets, filter_insert, filter_singleton, hsym, h91, h182, ha]

/-- A nonzero remainder modulo six rules out equality in the degree sum. -/
private theorem sharpen {n b k : ℕ} (h : Bound c (offsets 91) n b k)
    (ht : Covered c (offsets 91)) (hsym : ∀ x, c (-x) = c x)
    (h91 : c 91 = A) (h182 : c 182 = A)
    (hstep : (1 + (n+1) * b + (4+n*k)) • (91 : Vertex) ≠ 0) :
    Bound c (offsets 91) (n+1) (1 + (n+1)*b) (3+n*k) := by
  intro S V hS hV
  have hv := h.step ht S V hS hV
  have he := active_orbit hsym h91 h182 S
  split at he
  · have h4 : (active c (offsets 91) S).card = 4 := by rw [he]; decide
    rw [h4] at hv ⊢
    by_contra! hn
    have hcard : V.card = 1 + (n+1) * b + (4+n*k) := by omega
    have hclosed : ∀ x ∈ V, x + 91 ∈ V := by
      intro x hx
      apply (h.at_vertex ht hS hV hx).2
      · rw [h4]
        omega
      · rw [he]
        decide
    exact hstep (hcard ▸ card_step hclosed)
  · rw [he, card_empty, mul_zero] at hv ⊢
    exact hv

private theorem ordinary_neighbours (ht : Covered c (offsets 91)) (i : Colour) :
    Clique c (univ.erase i) (neighbours c i \ offsets 91) := by
  intro x hx y hy hyx
  obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy, hy'⟩ := mem_sdiff.mp hy
  obtain ⟨_, hx0, hxi⟩ := mem_filter.mp hx
  obtain ⟨_, hy0, hyi⟩ := mem_filter.mp hy
  refine mem_erase.mpr ⟨fun he => ?_, mem_univ _⟩
  exact (ht x y hx0 hy0 hyx.symm (hxi.trans hyi.symm) (he.trans hxi.symm)).elim hx' hy'

private theorem degree_bounds (ht : Covered c (offsets 91)) (hsym : ∀ x, c (-x) = c x)
    (h91 : c 91 = A) (h182 : c 182 = A) :
    (neighbours c A).card ≤ 69 ∧
    ∀ i, i ≠ A → (neighbours c i).card ≤ 120 ∧
      ((neighbours c i).card = 120 → ∀ x ∈ neighbours c i, x + 91 ∈ neighbours c i) := by
  have h2 : Bound c (offsets 91) 2 5 7 :=
    sharpen (weak_base hsym ht) ht hsym h91 h182 (by decide)
  have h3 : Bound c (offsets 91) 3 16 17 :=
    sharpen h2 ht hsym h91 h182 (by decide)
  have h4 : Bound c (offsets 91) 4 65 55 := h3.step ht
  have hsize (i : Colour) : (univ.erase i).card = 4 := by
    rw [card_erase_of_mem (mem_univ _)]
    simp [Colour]
  have hcard : (offsets 91).card = 4 := by decide
  constructor
  · have h := h4 _ _ (hsize A) (ordinary_neighbours ht A)
    rw [active_orbit hsym h91 h182, ite_eq_right (notMem_erase _ _), card_empty] at h
    have hle := le_card_sdiff (offsets 91) (neighbours c A)
    omega
  · intro i hi
    have ha : A ∈ univ.erase i := mem_erase.mpr ⟨hi.symm, mem_univ _⟩
    have he := active_orbit hsym h91 h182 (univ.erase i)
    rw [ite_eq_left ha] at he
    have hc : Clique c (univ.erase i) (neighbours c i) := by
      have hdis : Disjoint (neighbours c i) (offsets 91) := by
        apply disjoint_left.mpr
        intro x hx hx'
        have hxi := (mem_filter.mp hx).2.2
        have hxa : c x = A := by
          rcases offsets_mem.mp hx' with rfl | rfl | rfl | rfl <;> simp [hsym, h91, h182]
        exact hi (hxi.symm.trans hxa)
      simpa only [sdiff_eq_self_of_disjoint hdis] using ordinary_neighbours ht i
    have h := h4 _ _ (hsize i) hc
    rw [he, hcard] at h
    refine ⟨by omega, ?_⟩
    intro hsat x hx
    apply (h3.at_vertex ht (hsize i) hc hx).2
    · rw [hsat, he, hcard]
    · rw [he]
      decide

private theorem neighbours_disjoint {i j : Colour} (hne : i ≠ j) :
    Disjoint (neighbours c i) (neighbours c j) := by
  apply disjoint_left.mpr
  intro x hi hj
  exact hne ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)

/-- The cyclic graph cannot have every monochromatic triangle meeting
`{182,d}` in at least two edge occurrences. The hypothesis at the origin
applies to every vertex by translation. -/
theorem no_two {c : ZMod 546 → Fin 5} {d : Vertex}
    (hd : 0 < d.val) (hd' : d.val < 273) (hne : d ≠ 182)
    (hsym : ∀ x, c (-x) = c x)
    (htri : ∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → c x = c y → c (y-x) = c x →
      x ∈ offsets d ∨ y ∈ offsets d) : False := by
  obtain ⟨rfl, h91, h273⟩ := forced_orbit hd hd' hne hsym htri
  obtain ⟨hA, hothers⟩ := degree_bounds htri hsym h91 rfl
  obtain ⟨hlow, i, j, hi, hj, hij, hci, hcj⟩ :=
    two_large hsym h273 hA (fun i hi => (hothers i hi).1)
  have hdj : Disjoint (neighbours c (c 182)) (neighbours c i ∪ neighbours c j) :=
    disjoint_union_right.mpr ⟨neighbours_disjoint hi.symm, neighbours_disjoint hj.symm⟩
  have hclosed : ∀ x ∈ neighbours c i ∪ neighbours c j, x + 91 ∈ neighbours c i ∪ neighbours c j := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ ((hothers i hi).2 hci x hx)
    · exact mem_union_right _ ((hothers j hj).2 hcj x hx)
  have hcount := count_exterior hdj hclosed (by
    intro x hx y hy
    exact outside_separated h91 rfl h273 hsym htri (mem_filter.mp hx).2.2 (mem_filter.mp hy).2.2)
  rw [card_union_of_disjoint (neighbours_disjoint hij), hci, hcj] at hcount
  omega

end ClassicalSchur.TwoException
