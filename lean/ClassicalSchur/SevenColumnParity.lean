import ClassicalSchur.SevenColumnCounting
import ClassicalSchur.SevenColumnGeometry

/-! Reflection parity for finite families, independent of the geometric
facts needed to instantiate it for the order-three columns. -/
namespace ClassicalSchur.SevenColumnParity

open Function

/-- An involution on a finite type has the same parity as its fixed points. -/
theorem card_mod_two_fixed {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) :
    Fintype.card α % 2 = Fintype.card f.fixedPoints % 2 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpow : f^[2 ^ 1] = id := by
    funext x
    simpa [Function.iterate_succ_apply] using hinv x
  exact Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hpow

/-- A finite fixed-point-free involution has even cardinality. -/
theorem card_mod_two_zero {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → α) (hinv : ∀ x, f (f x) = x) (hfree : ∀ x, f x ≠ x) :
    Fintype.card α % 2 = 0 := by
  have h : IsEmpty f.fixedPoints := ⟨fun x => hfree x.val x.property⟩
  let := h
  simpa using card_mod_two_fixed f hinv

/-- If all but one colour have even site and column counts, at most one
of their four reduced counts can be odd. Natural subtraction is allowed. -/
theorem four_reduced_parity (m f : Fin 4 → ℕ) (d : Fin 4)
    (h : ∀ i, i ≠ d → m i % 2 = 0 ∧ f i % 2 = 0) :
    (m 0 - f 0) % 2 + (m 1 - f 1) % 2 +
      (m 2 - f 2) % 2 + (m 3 - f 3) % 2 ≤ 1 := by
  fin_cases d
  · have h1 := h 1 (by decide); have h2 := h 2 (by decide)
    have h3 := h 3 (by decide); omega
  · have h0 := h 0 (by decide); have h2 := h 2 (by decide)
    have h3 := h 3 (by decide); omega
  · have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    have h3 := h 3 (by decide); omega
  · have h0 := h 0 (by decide); have h1 := h 1 (by decide)
    have h2 := h 2 (by decide); omega

/-- Reflection on each of four site and column sets supplies the parity
condition used by the 536 bound, provided that outside one colour neither
reflection has a fixed point. The geometric construction of the finite
types and their reflections is a separate hypothesis. -/
theorem reflected_families_parity
    (A B : Fin 4 → Type*) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    (ra : ∀ i, A i → A i) (rb : ∀ i, B i → B i) (d : Fin 4)
    (hia : ∀ i x, ra i (ra i x) = x) (hib : ∀ i x, rb i (rb i x) = x)
    (hfa : ∀ i, i ≠ d → ∀ x, ra i x ≠ x)
    (hfb : ∀ i, i ≠ d → ∀ x, rb i x ≠ x) :
    (Fintype.card (A 0) - Fintype.card (B 0)) % 2 +
    (Fintype.card (A 1) - Fintype.card (B 1)) % 2 +
    (Fintype.card (A 2) - Fintype.card (B 2)) % 2 +
    (Fintype.card (A 3) - Fintype.card (B 3)) % 2 ≤ 1 := by
  apply four_reduced_parity (fun i => Fintype.card (A i))
    (fun i => Fintype.card (B i)) d
  intro i hi
  exact ⟨card_mod_two_zero (ra i) (hia i) (hfa i hi),
    card_mod_two_zero (rb i) (hib i) (hfb i hi)⟩

/-- Reflection in the 546-cycle and the 182 column classes. -/
def siteReflection (i : Fin 546) : Fin 546 := ⟨(546 - i.val) % 546, Nat.mod_lt _ (by decide)⟩
def columnReflection (i : Fin 182) : Fin 182 := ⟨(182 - i.val) % 182, Nat.mod_lt _ (by decide)⟩

theorem site_reflection_involutive (i : Fin 546) : siteReflection (siteReflection i) = i := by
  apply Fin.ext
  simp only [siteReflection]
  have hi := i.isLt
  omega

theorem column_reflection_involutive (i : Fin 182) : columnReflection (columnReflection i) = i := by
  apply Fin.ext
  simp only [columnReflection]
  have hi := i.isLt
  omega

theorem reflection_preserves_column (x : Fin 546) :
    SevenColumnGeometry.column (siteReflection x) =
      columnReflection (SevenColumnGeometry.column x) := by
  apply Fin.ext
  simp only [SevenColumnGeometry.column, siteReflection, columnReflection]
  have hx := x.isLt
  omega

theorem site_fixed_points (i : Fin 546) :
    siteReflection i = i → i.val = 0 ∨ i.val = 273 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [siteReflection] at hv
  have hi := i.isLt
  omega

theorem column_fixed_points (i : Fin 182) :
    columnReflection i = i → i.val = 0 ∨ i.val = 91 := by
  intro h
  have hv := congrArg Fin.val h
  simp only [columnReflection] at hv
  have hi := i.isLt
  omega

/-- Cardinality of a stable finite set is even when the involution has no
fixed point in that set. -/
theorem stable_finset_even {α : Type*} [DecidableEq α] (s : Finset α)
    (r : α → α) (hinv : ∀ x, r (r x) = x)
    (hstable : ∀ x ∈ s, r x ∈ s) (hfree : ∀ x ∈ s, r x ≠ x) :
    s.card % 2 = 0 := by
  let f : s → s := fun x => ⟨r x, hstable x x.property⟩
  have hi : ∀ x, f (f x) = x := by
    intro x
    apply Subtype.ext
    exact hinv x
  have hf : ∀ x, f x ≠ x := by
    intro x h
    exact hfree x x.property (congrArg Subtype.val h)
  simpa using card_mod_two_zero f hi hf

/-- Concrete reflection supplies the parity hypothesis for four site and
column families, under explicit stability and membership hypotheses. -/
theorem concrete_reflection_parity
    (A : Fin 4 → Finset (Fin 546)) (B : Fin 4 → Finset (Fin 182)) (d : Fin 4)
    (ha : ∀ i x, x ∈ A i → siteReflection x ∈ A i)
    (hb : ∀ i x, x ∈ B i → columnReflection x ∈ B i)
    (ha0 : ∀ i, (0 : Fin 546) ∉ A i) (hb0 : ∀ i, (0 : Fin 182) ∉ B i)
    (hac : ∀ i, i ≠ d → (273 : Fin 546) ∉ A i)
    (hbc : ∀ i, i ≠ d → (91 : Fin 182) ∉ B i) :
    ((A 0).card - (B 0).card) % 2 + ((A 1).card - (B 1).card) % 2 +
    ((A 2).card - (B 2).card) % 2 + ((A 3).card - (B 3).card) % 2 ≤ 1 := by
  apply four_reduced_parity (fun i => (A i).card) (fun i => (B i).card) d
  intro i hi
  constructor
  · apply stable_finset_even (A i) siteReflection site_reflection_involutive (ha i)
    intro x hx h
    rcases site_fixed_points x h with h0 | hc
    · apply ha0 i
      convert hx using 1; apply Fin.ext; simpa using h0.symm
    · apply hac i hi
      convert hx using 1; apply Fin.ext; simpa using hc.symm
  · apply stable_finset_even (B i) columnReflection column_reflection_involutive (hb i)
    intro x hx h
    rcases column_fixed_points x h with h0 | hc
    · apply hb0 i
      convert hx using 1; apply Fin.ext; simpa using h0.symm
    · apply hbc i hi
      convert hx using 1; apply Fin.ext; simpa using hc.symm

/-- The site-colour and full-column families from the column geometry satisfy
the four-colour parity condition when matched sites and their colours are
reflection invariant and the origin column contains no matched sites. -/
theorem matched_colour_parity
    (matched : Finset (Fin 546)) (colour : Fin 546 → Fin 6)
    (palette : Fin 4 → Fin 6) (d : Fin 4)
    (hm : ∀ x, x ∈ matched → siteReflection x ∈ matched)
    (hc : ∀ x, x ∈ matched → colour (siteReflection x) = colour x)
    (hzero : ∀ x, SevenColumnGeometry.column x = 0 → x ∉ matched)
    (hexception : ∀ i, i ≠ d → palette i ≠ colour ⟨273, by decide⟩) :
    (((matched.filter fun x => colour x = palette 0).card -
      (SevenColumnGeometry.fullColumns matched colour (palette 0)).card) % 2) +
    (((matched.filter fun x => colour x = palette 1).card -
      (SevenColumnGeometry.fullColumns matched colour (palette 1)).card) % 2) +
    (((matched.filter fun x => colour x = palette 2).card -
      (SevenColumnGeometry.fullColumns matched colour (palette 2)).card) % 2) +
    (((matched.filter fun x => colour x = palette 3).card -
      (SevenColumnGeometry.fullColumns matched colour (palette 3)).card) % 2) ≤ 1 := by
  apply concrete_reflection_parity
    (fun i => matched.filter fun x => colour x = palette i)
    (fun i => SevenColumnGeometry.fullColumns matched colour (palette i)) d
  · intro i x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hm x hx.1, (hc x hx.1).trans hx.2⟩
  · intro i j hj
    simp only [SevenColumnGeometry.fullColumns, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj ⊢
    intro x hx
    have hx' : SevenColumnGeometry.column (siteReflection x) = j := by
      rw [reflection_preserves_column, hx, column_reflection_involutive]
    have hy := hj (siteReflection x) hx'
    constructor
    · simpa only [site_reflection_involutive] using hm _ hy.1
    · have hh := hc _ hy.1
      rw [site_reflection_involutive] at hh
      exact hh.trans hy.2
  · intro i h
    have hmatch := (Finset.mem_filter.mp h).1
    exact hzero 0 (by decide) hmatch
  · intro i h
    simp only [SevenColumnGeometry.fullColumns, Finset.mem_filter, Finset.mem_univ,
      true_and] at h
    have hmatch := (h 0 (by decide)).1
    exact hzero 0 (by decide) hmatch
  · intro i hi h
    exact hexception i hi ((Finset.mem_filter.mp h).2).symm
  · intro i hi h
    simp only [SevenColumnGeometry.fullColumns, Finset.mem_filter, Finset.mem_univ,
      true_and] at h
    exact hexception i hi ((h ⟨273, by decide⟩ (by decide)).2).symm

/-- The actual matched set is stable under reflection, and the matched
colour is unchanged at reflected sites. -/
theorem actual_matched_reflect {c : Nat → Fin 6} {x : Fin 546}
    (hx : x ∈ SevenColumnGeometry.actualMatched c) :
    siteReflection x ∈ SevenColumnGeometry.actualMatched c ∧
      c (siteReflection x).val = c x.val := by
  have hm := (Finset.mem_filter.mp hx).2
  have hlt := x.isLt
  have hr : (siteReflection x).val = 546 - x.val := by
    simp only [siteReflection]
    omega
  constructor
  · simp only [SevenColumnGeometry.actualMatched, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hr]
    constructor
    · omega
    · have he : 546 - (546 - x.val) = x.val := by omega
      rw [he]
      exact hm.2.symm
  · rw [hr]
    exact hm.2.symm

/-- The parity condition for actual matched colour classes and full columns,
conditional only on properness and the palette's exceptional-colour choice. -/
theorem actual_matched_colour_parity {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (palette : Fin 4 → Fin 6) (d : Fin 4)
    (hexception : ∀ i, i ≠ d → palette i ≠ c 273) :
    (((SevenColumnGeometry.actualMatched c).filter fun x => c x.val = palette 0).card -
      (SevenColumnGeometry.fullColumns (SevenColumnGeometry.actualMatched c) (fun x => c x.val)
        (palette 0)).card) % 2 +
    (((SevenColumnGeometry.actualMatched c).filter fun x => c x.val = palette 1).card -
      (SevenColumnGeometry.fullColumns (SevenColumnGeometry.actualMatched c) (fun x => c x.val)
        (palette 1)).card) % 2 +
    (((SevenColumnGeometry.actualMatched c).filter fun x => c x.val = palette 2).card -
      (SevenColumnGeometry.fullColumns (SevenColumnGeometry.actualMatched c) (fun x => c x.val)
        (palette 2)).card) % 2 +
    (((SevenColumnGeometry.actualMatched c).filter fun x => c x.val = palette 3).card -
      (SevenColumnGeometry.fullColumns (SevenColumnGeometry.actualMatched c) (fun x => c x.val)
        (palette 3)).card) % 2 ≤ 1 := by
  apply matched_colour_parity (SevenColumnGeometry.actualMatched c) (fun x => c x.val) palette d
  · intro x hx; exact (actual_matched_reflect hx).1
  · intro x hx; exact (actual_matched_reflect hx).2
  · exact SevenColumnGeometry.origin_column_unmatched hc
  · exact hexception

/-- In an injective palette at most one position has a specified colour. -/
theorem palette_exception (palette : Fin 4 → Fin 6) (hp : Function.Injective palette)
    (c : Fin 6) : ∃ d, ∀ i, i ≠ d → palette i ≠ c := by
  classical
  by_cases h : ∃ i, palette i = c
  · obtain ⟨d, hd⟩ := h
    refine ⟨d, ?_⟩
    intro i hi he
    exact hi (hp (he.trans hd.symm))
  · refine ⟨0, ?_⟩
    intro i _ he
    exact h ⟨i, he⟩

/-- Properness and an injective four-colour palette suffice for the
parity condition used in the 536 matched-site bound. -/
theorem actual_matched_palette_parity {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (palette : Fin 4 → Fin 6)
    (hp : Function.Injective palette) :
    ∑ i, (((SevenColumnGeometry.actualMatched c).filter fun x => c x.val = palette i).card -
      (SevenColumnGeometry.fullColumns (SevenColumnGeometry.actualMatched c)
        (fun x => c x.val) (palette i)).card) % 2 ≤ 1 := by
  obtain ⟨d, hd⟩ := palette_exception palette hp (c 273)
  have h := actual_matched_colour_parity hc palette d hd
  simpa [Fin.sum_univ_four] using h

end ClassicalSchur.SevenColumnParity
