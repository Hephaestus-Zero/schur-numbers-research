import ClassicalSchur.SevenColumnBridge
import ClassicalSchur.FiniteTriangleRamsey

/-! The designated-colour Ramsey cap, with edge properties explicit. -/
namespace ClassicalSchur.SevenDesignatedCap
open SevenColumnGeometry SevenColumnBridge

noncomputable def family (c : Nat → Fin 6) (C : Fin 6) : Finset (Fin 546) :=
  (actualMatched c).filter fun x => c x.val = C

noncomputable def deleted (c : Nat → Fin 6) (C : Fin 6) : Finset (Fin 546) :=
  (fullColumns (actualMatched c) (fun x => c x.val) C).image representative

noncomputable def reduced (c : Nat → Fin 6) (C : Fin 6) : Finset (Fin 546) :=
  family c C \ deleted c C

theorem deleted_subset (c : Nat → Fin 6) (C : Fin 6) : deleted c C ⊆ family c C := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have h := (Finset.mem_filter.mp hj).2 (representative j) (column_representative j)
  exact Finset.mem_filter.mpr ⟨h.1, h.2⟩

theorem representative_injective : Function.Injective representative := by
  intro a b h
  have h' := congrArg column h
  simpa only [column_representative] using h'

theorem reduced_card (c : Nat → Fin 6) (C : Fin 6) :
    (reduced c C).card = colourCount c C - fullCount c C := by
  classical
  rw [reduced, Finset.card_sdiff_of_subset (deleted_subset c C)]
  rw [deleted, Finset.card_image_of_injective _ representative_injective]
  rfl

/-- A selected nonterminal colour on the cyclic difference. -/
def cycleEdge (c : Nat → Fin 6) (x y : Fin 546) : Fin 6 :=
  let r := (y.val + 546 - x.val) % 546
  c (MixedPairCore.selected (n := 546) c (MixedPairCore.rep 546 r))

theorem cycleEdge_available {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    {x y : Fin 546} (hxy : x ≠ y) :
    let r := (y.val + 546 - x.val) % 546
    MixedPairCore.Available 546 c r (cycleEdge c x y) := by
  have hx := x.isLt
  have hy := y.isLt
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hr : 0 < (y.val + 546 - x.val) % 546 := by omega
  have hrn : (y.val + 546 - x.val) % 546 < 546 := Nat.mod_lt _ (by decide)
  exact MixedPairCore.available_unfold hrn
    (MixedPairCore.selected_available hc (MixedPairCore.rep_bounds hr hrn).1
      (MixedPairCore.rep_bounds hr hrn).2)

theorem cycleEdge_ne_terminal {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    {x y : Fin 546} (hxy : x ≠ y) : cycleEdge c x y ≠ c 546 :=
  (cycleEdge_available hc hxy).1

/-- A selected difference cannot have the common colour of two matched
vertices. This includes wraparound and the midpoint. -/
theorem cycleEdge_ne_matched_colour {c : Nat → Fin 6} (hc : MixedPairCore.Proper 546 c)
    {x y : Fin 546} {C : Fin 6} (hx : x ∈ family c C) (hy : y ∈ family c C)
    (hxy : x ≠ y) : cycleEdge c x y ≠ C := by
  have hxm := (Finset.mem_filter.mp hx).1
  have hym := (Finset.mem_filter.mp hy).1
  have hxc := (Finset.mem_filter.mp hx).2
  have hyc := (Finset.mem_filter.mp hy).2
  have hxprop := (Finset.mem_filter.mp hxm).2
  have hyprop := (Finset.mem_filter.mp hym).2
  have hxlt := x.isLt
  have hylt := y.isLt
  have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  let r := (y.val + 546 - x.val) % 546
  have hr : 0 < r ∧ r < 546 := by dsimp [r]; omega
  have hsum : (x.val + r) % 546 = y.val := by dsimp [r]; omega
  have hsum' : (y.val + (546-r)) % 546 = x.val := by omega
  have hav := cycleEdge_available hc hxy
  intro he
  have hv : c r = C ∨ c (546-r) = C := by simpa [he] using hav.2
  rcases hv with hv | hv
  · exact MixedPairCore.no_oriented hc ⟨hxprop.1, hxlt⟩ hr ⟨hyprop.1, hylt⟩
      hsum (hxc.trans hv.symm) (hv.trans hyc.symm) (Or.inl hxprop.2)
  · exact MixedPairCore.no_oriented hc ⟨hyprop.1, hylt⟩ (by omega) ⟨hxprop.1, hxlt⟩
      hsum' (hyc.trans hv.symm) (hv.trans hxc.symm) (Or.inl hyprop.2)

/-- Deleting one representative from each full column leaves no three
distinct reduced sites in one column. -/
theorem no_three_in_column (c : Nat → Fin 6) (C : Fin 6)
    {x y z : Fin 546} (hx : x ∈ reduced c C) (hy : y ∈ reduced c C)
    (hz : z ∈ reduced c C) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcoly : column x = column y) (hcolz : column x = column z) : False := by
  have hxf := (Finset.mem_sdiff.mp hx).1
  have hyf := (Finset.mem_sdiff.mp hy).1
  have hzf := (Finset.mem_sdiff.mp hz).1
  have hxcases := column_members x (column x) rfl
  have hycases := column_members y (column x) hcoly.symm
  have hzcases := column_members z (column x) hcolz.symm
  have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hyzv : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have hxzv : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hfull : column x ∈ fullColumns (actualMatched c) (fun x => c x.val) C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro w hw
    have hwcases := column_members w (column x) hw
    have hwxyz : w = x ∨ w = y ∨ w = z := by
      have : w.val = x.val ∨ w.val = y.val ∨ w.val = z.val := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hwxyz with rfl | rfl | rfl
    · exact Finset.mem_filter.mp hxf
    · exact Finset.mem_filter.mp hyf
    · exact Finset.mem_filter.mp hzf
  have hrep : representative (column x) ∈ deleted c C :=
    Finset.mem_image.mpr ⟨column x, hfull, rfl⟩
  have hrep_xyz : representative (column x) = x ∨ representative (column x) = y ∨
      representative (column x) = z := by
    have hrepv : (representative (column x)).val = (column x).val := rfl
    have : (representative (column x)).val = x.val ∨
        (representative (column x)).val = y.val ∨
        (representative (column x)).val = z.val := by omega
    rcases this with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  rcases hrep_xyz with h | h | h
  · exact (Finset.mem_sdiff.mp hx).2 (h ▸ hrep)
  · exact (Finset.mem_sdiff.mp hy).2 (h ▸ hrep)
  · exact (Finset.mem_sdiff.mp hz).2 (h ▸ hrep)

/-- A four-colour triangle-free edge colouring of the reduced C-family
gives the cap. The two excluded edge colours and triangle-freeness are
supplied explicitly. -/
theorem designated_cap (c : Nat → Fin 6) (C L : Fin 6)
    (hR : TriangleRamsey 4 62) (hCL : C ≠ L)
    (edge : Fin 546 → Fin 546 → Fin 6)
    (hC : ∀ x ∈ reduced c C, ∀ y ∈ reduced c C, x ≠ y → edge x y ≠ C)
    (hL : ∀ x ∈ reduced c C, ∀ y ∈ reduced c C, x ≠ y → edge x y ≠ L)
    (hfree : ∀ x ∈ reduced c C, ∀ y ∈ reduced c C, ∀ z ∈ reduced c C,
      x ≠ y → y ≠ z → x ≠ z →
      ¬ (edge x y = edge y z ∧ edge x y = edge x z)) :
    colourCount c C - fullCount c C ≤ 61 := by
  have h := finite_card_le_61_of_two_avoided hR
    ⟨Fin.val, Fin.val_injective⟩ (reduced c C) edge C L hCL hC hL hfree
  simpa only [reduced_card] using h

/-- The designated class has at most 61 reduced sites once every
monochromatic triangle is either C-coloured or lies in one column. -/
theorem designated_cap_of_classification {c : Nat → Fin 6} {C : Fin 6}
    (hc : MixedPairCore.Proper 546 c) (hR : TriangleRamsey 4 62)
    (hCL : C ≠ c 546)
    (hclass : ∀ x ∈ reduced c C, ∀ y ∈ reduced c C, ∀ z ∈ reduced c C,
      x ≠ y → y ≠ z → x ≠ z →
      cycleEdge c x y = cycleEdge c y z → cycleEdge c x y = cycleEdge c x z →
      cycleEdge c x y = C ∨ (column x = column y ∧ column x = column z)) :
    colourCount c C - fullCount c C ≤ 61 := by
  apply designated_cap c C (c 546) hR hCL (cycleEdge c)
  · intro x hx y hy hxy
    exact cycleEdge_ne_matched_colour hc (Finset.mem_sdiff.mp hx).1
      (Finset.mem_sdiff.mp hy).1 hxy
  · intro x hx y hy hxy
    exact cycleEdge_ne_terminal hc hxy
  · intro x hx y hy z hz hxy hyz hxz ⟨h1,h2⟩
    rcases hclass x hx y hy z hz hxy hyz hxz h1 h2 with h | ⟨hyc,hzc⟩
    · exact cycleEdge_ne_matched_colour hc (Finset.mem_sdiff.mp hx).1
        (Finset.mem_sdiff.mp hy).1 hxy h
    · exact no_three_in_column c C hx hy hz hxy hyz hxz hyc hzc

end ClassicalSchur.SevenDesignatedCap
