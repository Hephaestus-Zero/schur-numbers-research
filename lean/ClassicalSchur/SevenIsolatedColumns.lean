/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SixClosure
import ClassicalSchur.IsolatedTriples

/-!
# The two `sevenPair` supports without a Ramsey bound

Colour each pair of sites of the 546-cycle by `cycleEdge`, the nonterminal
colour of the folded difference. This uses five colours. On the 336 sites of
the 48-mark pattern, the only monochromatic triangles are the full columns of
step 182, which are disjoint. The isolated-triple bound for five colours,
`IsolatedTriples.Graph.five_331`, allows at most 331 sites. Hence neither
support occurs. The only bound hypothesis is `NoFive`.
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

/-- Two sites in one column are joined by the colour of 182 when 182 is
not terminal. -/
theorem column_edge {c : Nat → Fin 6} (h182 : c 182 ≠ c 546) {j : Fin 182}
    {x y : Fin 546} (hx : x ∈ columnSet j) (hy : y ∈ columnSet j) (hxy : x ≠ y) :
    cycleEdge c x y = c 182 := by
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx' := column_members x j (mem_columnSet.mp hx)
  have hy' := column_members y j (mem_columnSet.mp hy)
  have hj := j.isLt
  have hres : x.val % 7 = y.val % 7 := by omega
  rw [SevenActualCaps.cycle_metric (c := c) hxy hres]
  have hd : SevenMarkedSelected.dist (x.val / 7) (y.val / 7) = 26 := by
    unfold SevenMarkedSelected.dist folded
    split <;> omega
  rw [hd]
  exact SevenMarksAnyOrientation.central_selected_low h182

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

/-- An isolated-triple graph on a marked site set, given the classification
of monochromatic triangles and the mark exclusion. -/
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
      (cycleEdge c) (c 182) (columnsIn (translatedMarks period 0)) where
  mem := Finset.mem_erase.mpr ⟨h182, Finset.mem_univ _⟩
  symm := fun x _ y _ => SevenActualCaps.cycle_edge_symm c x y
  palette := fun x _ y _ hxy =>
    Finset.mem_erase.mpr ⟨cycleEdge_ne_terminal hc hxy, Finset.mem_univ _⟩
  sub := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hj).2
  size := by
    intro t ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact columnSet_card j
  disj := columnsIn_disjoint _
  uniform := by
    intro t ht x hx y hy hxy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    exact column_edge h182 hx hy hxy
  mono := by
    intro x hx y hy z hz hxy hyz hxz h1 h2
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
        (distinct x z hxz (hres1.trans hres2)) hxmark hymark hzmark (0 : Fin 78).val
      unfold translatedMono
      rw [translated_original x 0, translated_original y 0, translated_original z 0]
      have em1 := SevenActualCaps.cycle_metric (c := c) hxy hres1
      have em2 := SevenActualCaps.cycle_metric (c := c) hyz hres2
      have em3 := SevenActualCaps.cycle_metric (c := c) hxz (hres1.trans hres2)
      exact ⟨em1.symm.trans heC, em2.symm.trans (h1.symm.trans heC),
        em3.symm.trans (h2.symm.trans heC)⟩
    · have he := triple_eq_columnSet hxy hyz hxz hcy hcz
      refine ⟨column_edge h182 (mem_columnSet.mpr rfl) (mem_columnSet.mpr hcy.symm) hxy, ?_⟩
      rw [he]
      refine Finset.mem_image.mpr ⟨column x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← he]
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz

/-- A marked site set with an isolated-triple graph has at most 331 sites. -/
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
  have hle := marks_card_le (C := c 315) (period := period0) hc heL
    (fun hxy hyz hxz h1 h2 =>
      SevenTriangleVertices.support0_vertices hc hfive hD h14 h196 h231 hxy hyz hxz h1 h2)
    (fun hij hjk hik hi hj hk t =>
      SevenMarksAnyOrientation.support0_marks hc hfive hD h14 h196 h231 hcentral
        hij hjk hik hi hj hk t)
  rw [translatedMarks0_card] at hle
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
  have hle := marks_card_le (C := c 441) (period := period1) hc heL
    (fun hxy hyz hxz h1 h2 =>
      SevenTriangleVertices.support1_vertices hc hfive hD h56 h105 h238 hxy hyz hxz h1 h2)
    (fun hij hjk hik hi hj hk t =>
      SevenMarksAnyOrientation.support1_marks hc hfive hD h56 h105 h238 hcentral
        hij hjk hik hi hj hk t)
  rw [translatedMarks1_card] at hle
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
