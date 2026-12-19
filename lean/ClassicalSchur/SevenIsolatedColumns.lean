/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SixClosure
import ClassicalSchur.IsolatedTriples

/-!
# The two `sevenPair` supports without a Ramsey hypothesis

Colour each pair of sites of the 546-cycle by `cycleEdge`, the nonterminal
colour of the folded difference. This uses five colours. On the 336 sites of
the 48-mark pattern, the only monochromatic triangles are the full columns of
step 182, which are disjoint. The isolated-triple bound for five colours
allows at most 331 sites. Periodicity makes the size a multiple of 21,
so 315 is an upper bound on every translate. Both supports require 336
sites. The only bound hypothesis is `NoFive`.
-/

namespace ClassicalSchur.SevenIsolatedColumns

open MixedPairCore SevenColumnMarks SevenMarkedSelected SevenMarkRamsey
open SevenDesignatedCap SevenColumnGeometry

/-- The three sites of a column of step 182. -/
def columnSet (j : Fin 182) : Finset (Fin 546) :=
  Finset.univ.filter fun x => column x = j

/-- The full columns contained in a set of sites. -/
def columnsIn (V : Finset (Fin 546)) : Finset (Finset (Fin 546)) :=
  (Finset.univ.filter fun j => columnSet j ⊆ V).image columnSet

theorem mem_columnSet {j : Fin 182} {x : Fin 546} : x ∈ columnSet j ↔ column x = j := by
  simp [columnSet]

theorem columnSet_card (j : Fin 182) : (columnSet j).card = 3 := by
  have hj := j.isLt
  refine Finset.card_eq_three.mpr ⟨⟨j.val, by omega⟩, ⟨j.val + 182, by omega⟩,
    ⟨j.val + 364, by omega⟩, ?_, ?_, ?_, ?_⟩
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · simp [Fin.ext_iff]
  · ext x
    have hx := x.isLt
    simp only [mem_columnSet, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, column]
    omega

/-- Three distinct sites of one column form that column. -/
theorem triple_eq_columnSet {x y z : Fin 546} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcy : column x = column y) (hcz : column x = column z) :
    ({x, y, z} : Finset (Fin 546)) = columnSet (column x) := by
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hyz' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have hxz' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hx := column_members x (column x) rfl
  have hy := column_members y (column x) hcy.symm
  have hz := column_members z (column x) hcz.symm
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton, mem_columnSet]
  constructor
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact hcy.symm
    · exact hcz.symm
  · intro hw
    have hw' := column_members w (column x) hw
    simp only [Fin.ext_iff]
    omega

/-- Two sites in one column are joined by the selected edge colour at 26. -/
theorem column_edge_designated {c : Nat → Fin 6} {j : Fin 182}
    {x y : Fin 546} (hx : x ∈ columnSet j) (hy : y ∈ columnSet j) (hxy : x ≠ y) :
    cycleEdge c x y = edge c 26 := by
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx' := column_members x j (mem_columnSet.mp hx)
  have hy' := column_members y j (mem_columnSet.mp hy)
  have hres : x.val % 7 = y.val % 7 := by omega
  rw [SevenActualCaps.cycle_metric (c := c) hxy hres]
  have hd : SevenMarkedSelected.dist (x.val / 7) (y.val / 7) = 26 := by
    unfold SevenMarkedSelected.dist folded
    split <;> omega
  rw [hd]

/-- Compatibility wrapper retaining the former central-colour statement. -/
theorem column_edge {c : Nat → Fin 6} (h182 : c 182 ≠ c 546) {j : Fin 182}
    {x y : Fin 546} (hx : x ∈ columnSet j) (hy : y ∈ columnSet j) (hxy : x ≠ y) :
    cycleEdge c x y = c 182 := by
  calc
    cycleEdge c x y = edge c 26 := column_edge_designated hx hy hxy
    _ = c 182 := SevenMarksAnyOrientation.central_selected_low h182

set_option maxRecDepth 32768 in
/-- The sites of the 48-mark pattern. -/
theorem translatedMarks0_card : (translatedMarks period0 0).card = 336 := by
  decide

set_option maxRecDepth 32768 in
theorem translatedMarks1_card : (translatedMarks period1 0).card = 336 := by
  decide

/-- The columns inside any site set satisfy the structural conditions of an
isolated-triple graph. -/
theorem columnsIn_disjoint (V : Finset (Fin 546)) :
    ((columnsIn V : Finset (Finset (Fin 546))) : Set (Finset (Fin 546))).PairwiseDisjoint id := by
  intro s hs t ht hst
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
  have hjk : j ≠ k := fun h => hst (by rw [h])
  refine Finset.disjoint_left.mpr ?_
  intro x hxj hxk
  exact hjk ((mem_columnSet.mp hxj).symm.trans (mem_columnSet.mp hxk))

/-- The isolated-triple graph uses the selected colour at difference 26.
The only mark exclusion needed here is for translation zero. -/
theorem graph_of_classification_designated {c : Nat → Fin 6} {C : Fin 6} {period : List Nat}
    (hc : Proper 546 c)
    (hclass : ∀ {x y z : Fin 546}, x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
        (column x = column y ∧ column x = column z))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period →
      ¬ translatedMono c C 0 i j k) :
    IsolatedTriples.Graph (translatedMarks period 0) (Finset.univ.erase (c 546))
      (cycleEdge c) (edge c 26) (columnsIn (translatedMarks period 0)) := by
  have hsel := MixedPairCore.selected_available hc (by decide : 0 < 182)
    (by decide : 182 < 546)
  have hedge : edge c 26 = c (MixedPairCore.selected (n := 546) c 182) := by
    simp [edge, folded]
  have hmem : edge c 26 ∈ Finset.univ.erase (c 546) :=
    Finset.mem_erase.mpr ⟨by rw [hedge]; exact hsel.1, Finset.mem_univ _⟩
  refine {
    mem := hmem
    symm := fun x _ y _ => SevenActualCaps.cycle_edge_symm c x y
    palette := fun x _ y _ hxy =>
      Finset.mem_erase.mpr ⟨cycleEdge_ne_terminal hc hxy, Finset.mem_univ _⟩
    sub := ?_
    size := ?_
    disj := columnsIn_disjoint _
    uniform := ?_
    mono := ?_
  }
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hj).2
  · intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact columnSet_card j
  · intro t ht x hx y hy hxy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact column_edge_designated hx hy hxy
  · intro x hx y hy z hz hxy hyz hxz h1 h2
    rcases hclass hxy hyz hxz h1 h2 with ⟨heC, hres1, hres2⟩ | ⟨hcy, hcz⟩
    · exfalso
      have hxmark : original x 0 ∈ marks period := (Finset.mem_filter.mp hx).2
      have hymark : original y 0 ∈ marks period := (Finset.mem_filter.mp hy).2
      have hzmark : original z 0 ∈ marks period := (Finset.mem_filter.mp hz).2
      have distinct (a b : Fin 546) (hab : a ≠ b) (hr : a.val % 7 = b.val % 7) :
          original a 0 ≠ original b 0 := by
        intro h
        have hq : a.val / 7 = b.val / 7 := by
          rw [← translated_original a 0, ← translated_original b 0, h]
        apply hab
        apply Fin.ext
        omega
      apply hmarks (distinct x y hxy hres1) (distinct y z hyz hres2)
        (distinct x z hxz (hres1.trans hres2)) hxmark hymark hzmark
      unfold translatedMono
      have hxtr : (original x 0 + 0) % 78 = x.val / 7 := by
        simpa using translated_original x (0 : Fin 78)
      have hytr : (original y 0 + 0) % 78 = y.val / 7 := by
        simpa using translated_original y (0 : Fin 78)
      have hztr : (original z 0 + 0) % 78 = z.val / 7 := by
        simpa using translated_original z (0 : Fin 78)
      rw [hxtr, hytr, hztr]
      have em1 := SevenActualCaps.cycle_metric (c := c) hxy hres1
      have em2 := SevenActualCaps.cycle_metric (c := c) hyz hres2
      have em3 := SevenActualCaps.cycle_metric (c := c) hxz (hres1.trans hres2)
      exact ⟨em1.symm.trans heC, em2.symm.trans (h1.symm.trans heC),
        em3.symm.trans (h2.symm.trans heC)⟩
    · have he := triple_eq_columnSet hxy hyz hxz hcy hcz
      refine ⟨column_edge_designated (mem_columnSet.mpr rfl)
        (mem_columnSet.mpr hcy.symm) hxy, ?_⟩
      rw [he]
      refine Finset.mem_image.mpr ⟨column x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← he]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz

/-- Compatibility wrapper retaining the former `c 182` graph statement. -/
theorem graph_of_classification {c : Nat → Fin 6} {C : Fin 6} {period : List Nat}
    (hc : Proper 546 c) (h182 : c 182 ≠ c 546)
    (hclass : ∀ {x y z : Fin 546}, x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
        (column x = column y ∧ column x = column z))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period → ∀ t,
      ¬ translatedMono c C t i j k) :
    IsolatedTriples.Graph (translatedMarks period 0) (Finset.univ.erase (c 546))
      (cycleEdge c) (c 182) (columnsIn (translatedMarks period 0)) := by
  simpa only [SevenMarksAnyOrientation.central_selected_low h182] using
    graph_of_classification_designated hc hclass (fun hij hjk hik hi hj hk =>
      hmarks hij hjk hik hi hj hk 0)

/-- A marked site set with an isolated-triple graph has at most 331 sites. -/
theorem marks_card_le_designated {c : Nat → Fin 6} {C : Fin 6} {period : List Nat}
    (hc : Proper 546 c)
    (hclass : ∀ {x y z : Fin 546}, x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
        (column x = column y ∧ column x = column z))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period →
      ¬ translatedMono c C 0 i j k) :
    (translatedMarks period 0).card ≤ 331 := by
  apply (graph_of_classification_designated hc hclass hmarks).five_331
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- Compatibility wrapper retaining the former all-translations premise. -/
theorem marks_card_le {c : Nat → Fin 6} {C : Fin 6} {period : List Nat}
    (hc : Proper 546 c) (h182 : c 182 ≠ c 546)
    (hclass : ∀ {x y z : Fin 546}, x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
        (column x = column y ∧ column x = column z))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period → ∀ t,
      ¬ translatedMono c C t i j k) :
    (translatedMarks period 0).card ≤ 331 := by
  apply (graph_of_classification hc h182 hclass hmarks).five_331
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-- The number of sites in any translate is determined by the distinct
period residues in the range 0 through 25. -/
def validResidues (period : List Nat) : Finset Nat :=
  (Finset.range 26).filter fun i => i ∈ period

theorem translatedMarks_card (period : List Nat) (t : Fin 78) :
    (translatedMarks period t).card = 21 * (validResidues period).card := by
  let f (x : Fin 546) := (original x t % 26, original x t / 26 * 7 + x.val % 7)
  have mem (x : Fin 546) : x ∈ translatedMarks period t ↔ (f x).1 ∈ period := by
    simp [translatedMarks, marks, f, original_lt]
  suffices h : (translatedMarks period t).card =
      (validResidues period ×ˢ Finset.range 21).card by
    rw [h, Finset.card_product, Finset.card_range, Nat.mul_comm]
  refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
  · intro x hx
    have := original_lt x t
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨?_, (mem x).mp hx⟩, ?_⟩
    all_goals simp only [Finset.mem_range, f]; omega
  · intro x _ y _ he
    simp only [f, Prod.mk.injEq] at he
    have ho : original x t = original y t := by omega
    have hq : x.val / 7 = y.val / 7 := by
      rw [← translated_original x t, ← translated_original y t, ho]
    apply Fin.ext
    omega
  · rintro ⟨r, k⟩ h
    simp only [Finset.mem_product, validResidues, Finset.mem_filter, Finset.mem_range] at h
    obtain ⟨⟨hr, hp⟩, hk⟩ := h
    let q := r + 26 * (k / 7)
    let x : Fin 546 := ⟨7 * ((q + t.val) % 78) + k % 7, by omega⟩
    have ho : original x t = q := by
      have hq : q < 78 := by unfold q; omega
      have ht := t.isLt
      unfold original
      simp only [x]
      omega
    have he : f x = (r, k) := by
      simp only [f, ho, Prod.mk.injEq]
      simp only [x, q]
      omega
    exact ⟨x, (mem x).mpr (by rw [he]; exact hp), he⟩

/-- A 331-site bound leaves at most 15 period residues and hence at most
315 sites in every translate. -/
theorem periodic_bound {period : List Nat} {s : Fin 78}
    (h : (translatedMarks period s).card ≤ 331) :
    (validResidues period).card ≤ 15 ∧ ∀ t, (translatedMarks period t).card ≤ 315 := by
  rw [translatedMarks_card] at h
  refine ⟨by omega, fun t => ?_⟩
  rw [translatedMarks_card]
  omega

/-- The classification bounds every translate using only mark exclusion at
zero translation and no hypothesis on `c 182`. -/
theorem marks_card_le_315_designated {c : Nat → Fin 6} {C : Fin 6} {period : List Nat}
    (hc : Proper 546 c)
    (hclass : ∀ {x y z : Fin 546}, x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
        (column x = column y ∧ column x = column z))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period →
      ¬ translatedMono c C 0 i j k) :
    (validResidues period).card ≤ 15 ∧ ∀ t, (translatedMarks period t).card ≤ 315 :=
  periodic_bound (s := 0) (marks_card_le_designated hc hclass hmarks)

/-- The 315-site bound with the original all-translations hypotheses. -/
theorem marks_card_le_315 {c : Nat → Fin 6} {C : Fin 6} {period : List Nat}
    (hc : Proper 546 c) (h182 : c 182 ≠ c 546)
    (hclass : ∀ {x y z : Fin 546}, x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      (cycleEdge c x y = C ∧ x.val % 7 = y.val % 7 ∧ y.val % 7 = z.val % 7) ∨
        (column x = column y ∧ column x = column z))
    (hmarks : ∀ {i j k : Nat}, i ≠ j → j ≠ k → i ≠ k →
      i ∈ marks period → j ∈ marks period → k ∈ marks period → ∀ t,
      ¬ translatedMono c C t i j k) :
    (validResidues period).card ≤ 15 ∧ ∀ t, (translatedMarks period t).card ≤ 315 :=
  periodic_bound (s := 0) (marks_card_le hc h182 hclass hmarks)

set_option maxRecDepth 32768 in
theorem translatedMarks0_card_all (t : Fin 78) :
    (translatedMarks period0 t).card = 336 := by
  rw [translatedMarks_card]
  decide

set_option maxRecDepth 32768 in
theorem translatedMarks1_card_all (t : Fin 78) :
    (translatedMarks period1 t).card = 336 := by
  rw [translatedMarks_card]
  decide

private theorem support_of_listed {c : Nat → Fin 6} {a b d : Nat}
    (hform : MixedPair546.mixedLabels c ⊆ [182,a,b,d]) :
    ∀ x ∈ Reflection546.labels, Mixed 546 c x → x ∈ [182,a,b,d] := by
  intro x hx hm
  have hx' := Reflection546.mem_labels.mp hx
  have hn : x ≠ 273 := by
    intro he
    apply hm
    rw [he]
  have hlist : x ∈ MixedPair546.mixedLabels c := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'.mpr ⟨x-1,by omega,by omega⟩,decide_eq_true hm⟩
  exact hform hlist

/-- The support (14,182,196,231) does not occur, using only `NoFive`. -/
theorem support0_excluded {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hform : MixedPair546.mixedLabels c ⊆ [182,14,196,231]) : False := by
  have hD : ∀ x ∈ Reflection546.labels, Mixed 546 c x → x ∈ Reflection546.sevenSupport0 := by
    simpa [Reflection546.sevenSupport0] using support_of_listed hform
  obtain ⟨h14, h196, h231⟩ := Reflection546.listed_low_endpoints18 hc hfive (a := 14)
    (b := 196) (d := 231) (by decide) hform
  obtain ⟨hCe, _, heL, _, _⟩ :=
    Reflection546.seven_support0_colour_constraints hc hfive hD h14 h196 h231
  have hcentral : edge c 26 ≠ c 315 := by
    rw [SevenMarksAnyOrientation.central_selected_low heL]
    exact hCe.symm
  have hle := marks_card_le_315_designated (C := c 315) (period := period0) hc
    (fun hxy hyz hxz h1 h2 =>
      SevenTriangleVertices.support0_vertices hc hfive hD h14 h196 h231 hxy hyz hxz h1 h2)
    (fun hij hjk hik hi hj hk =>
      SevenMarksAnyOrientation.support0_marks hc hfive hD h14 h196 h231 hcentral
        hij hjk hik hi hj hk 0)
  have h336 := translatedMarks0_card_all (0 : Fin 78)
  have h315 := hle.2 (0 : Fin 78)
  rw [h336] at h315
  omega

/-- The support (56,105,182,238) does not occur, using only `NoFive`. -/
theorem support1_excluded {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hform : MixedPair546.mixedLabels c ⊆ [182,56,105,238]) : False := by
  have hD : ∀ x ∈ Reflection546.labels, Mixed 546 c x → x ∈ Reflection546.sevenSupport1 := by
    simpa [Reflection546.sevenSupport1] using support_of_listed hform
  obtain ⟨h56, h105, h238⟩ := Reflection546.listed_low_endpoints18 hc hfive (a := 56)
    (b := 105) (d := 238) (by decide) hform
  obtain ⟨hCe, _, heL, _, _⟩ :=
    Reflection546.seven_support1_colour_constraints hc hfive hD h56 h105 h238
  have hcentral : edge c 26 ≠ c 441 := by
    rw [SevenMarksAnyOrientation.central_selected_low heL]
    exact hCe.symm
  have hle := marks_card_le_315_designated (C := c 441) (period := period1) hc
    (fun hxy hyz hxz h1 h2 =>
      SevenTriangleVertices.support1_vertices hc hfive hD h56 h105 h238 hxy hyz hxz h1 h2)
    (fun hij hjk hik hi hj hk =>
      SevenMarksAnyOrientation.support1_marks hc hfive hD h56 h105 h238 hcentral
        hij hjk hik hi hj hk 0)
  have h336 := translatedMarks1_card_all (0 : Fin 78)
  have h315 := hle.2 (0 : Fin 78)
  rw [h336] at h315
  omega

end ClassicalSchur.SevenIsolatedColumns

namespace ClassicalSchur

namespace BlueprintS6

open ObstructionClosure546

/-- The `sevenPair` group needs only the five-colour bound. -/
theorem no_sevenPair_of_noFive (hfive : MixedPairCore.NoFive) :
    ∀ {c : ℕ → Fin 6}, Proper c → ¬ InRow c (.listed .sevenPair) := by
  intro c hc hrow
  simp [InRow, Matches, supports, extras, support] at hrow
  rcases hrow.2 with hform | hform
  · apply SevenIsolatedColumns.support0_excluded hc hfive
    intro x hx
    change x ∈ mixedLabels c at hx
    rw [hform] at hx
    simp only [List.mem_cons] at hx ⊢
    tauto
  · apply SevenIsolatedColumns.support1_excluded hc hfive
    intro x hx
    change x ∈ mixedLabels c at hx
    rw [hform] at hx
    simp only [List.mem_cons] at hx ⊢
    tauto

/-- Once the six remaining rows are excluded, the five-colour bound alone
reduces every proper colouring of 546 to a contradiction. -/
theorem no_proper546_of_rows_noFive (hfive : MixedPairCore.NoFive)
    (hrows : RemainingRows) : ∀ c : ℕ → Fin 6, ¬ Proper c :=
  no_proper546_of_seven_rows hfive (fun hc _ => no_sevenPair_of_noFive hfive hc) hrows

end BlueprintS6

/-- The equality once the six rows are excluded, with no Ramsey hypothesis. -/
theorem schurNumber_six_of_rows_noFive (hfive : schurNumber 5 ≤ 160)
    (hrows : BlueprintS6.RemainingRows) : schurNumber 6 = 545 :=
  schurNumber_six_of_seven_rows hfive
    (fun hc _ => BlueprintS6.no_sevenPair_of_noFive (noFive_iff_schurNumber_le.mpr hfive) hc)
    hrows

end ClassicalSchur
