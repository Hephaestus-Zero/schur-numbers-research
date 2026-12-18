import ClassicalSchur.HalfSumset
import ClassicalSchur.Midpoint
import ClassicalSchur.ObstructionClosure546

/-!
# Exterior rows modulo 13 in the 546-cycle

Task 10 and the signed large-row count of task 18 in the main repository's
`docs/classical-schur-s6/universal-obstruction.md`. The second coordinate
of a site is its residue modulo 42. Row zero is empty by definition, so a
sum landing there imposes no restriction on the colours of multiples of 13.
-/

namespace ClassicalSchur.ExteriorRows42

open SignedResidue13
open scoped Fin.CommRing

variable {k : ℕ} {w : ℕ → Fin k} {c : Fin k} {r s : Fin 13}

/-- Only the smaller endpoint of each split needs to be checked. -/
def SplitsOn13 (w : ℕ → Fin k) : Prop :=
  ∀ x, 1 ≤ x → x ≤ 272 → w x ≠ w (546 - x) → 13 ∣ x

theorem splitsOn13_of_mixedLabels {w : ℕ → Fin 6}
    (h : ∀ x ∈ ObstructionClosure546.mixedLabels w, 13 ∣ x) : SplitsOn13 w :=
  fun x hx hx' hn => h x (ObstructionClosure546.mem_mixedLabels.mpr ⟨hx, hx', hn⟩)

/-- Sites of colour `c` in an exterior row, before projection. -/
def sites (w : ℕ → Fin k) (c : Fin k) (r : Fin 13) : Finset ℕ :=
  (Finset.Icc 1 545).filter fun x => r ≠ 0 ∧ (x : Fin 13) = r ∧ w x = c

def row (w : ℕ → Fin k) (c : Fin k) (r : Fin 13) : Finset (Fin 42) :=
  (sites w c r).image fun x : ℕ => (x : Fin 42)

theorem mem_sites {x : ℕ} :
    x ∈ sites w c r ↔ (1 ≤ x ∧ x ≤ 545) ∧ r ≠ 0 ∧ (x : Fin 13) = r ∧ w x = c := by
  simp only [sites, Finset.mem_filter, Finset.mem_Icc]

theorem mem_row {a : Fin 42} :
    a ∈ row w c r ↔ ∃ x ∈ sites w c r, (x : Fin 42) = a :=
  by simp only [row, Finset.mem_image]

private theorem crt {x y : ℕ} (h13 : (x : Fin 13) = (y : Fin 13))
    (h42 : (x : Fin 42) = (y : Fin 42)) : x ≡ y [MOD 546] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 13 42)).mp
  constructor
  · simpa only [Fin.val_natCast, Nat.ModEq] using congrArg Fin.val h13
  · simpa only [Fin.val_natCast, Nat.ModEq] using congrArg Fin.val h42

/-- No two sites of a fixed row are identified by projection. -/
theorem card_row (w : ℕ → Fin k) (c : Fin k) (r : Fin 13) :
    (row w c r).card = (sites w c r).card := by
  unfold row
  apply Finset.card_image_iff.mpr
  intro x hx y hy hxy
  obtain ⟨⟨_, hx⟩, _, hr, _⟩ := mem_sites.mp hx
  obtain ⟨⟨_, hy⟩, _, hs, _⟩ := mem_sites.mp hy
  exact (crt (hr.trans hs.symm) hxy).eq_of_lt_of_lt (by omega) (by omega)

theorem reflected_colour (hs : SplitsOn13 w) {x : ℕ} (h : x ∈ sites w c r) :
    w (546 - x) = c := by
  obtain ⟨⟨hx, hx'⟩, hr, he, hc⟩ := mem_sites.mp h
  have hn : ¬ 13 ∣ x := by
    intro hd
    apply hr
    rw [← he]
    exact Fin.ext (by rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_zero_of_dvd hd])
  by_contra hne
  apply hn
  by_cases hlo : x ≤ 272
  · exact hs x hx hlo (fun h => hne (h.symm.trans hc))
  · have hdiv := hs (546 - x) (by omega) (by omega) (by
      rw [show 546 - (546 - x) = x by omega, hc]
      exact hne)
    omega

private theorem reflected_cast {n x : ℕ} [NeZero n] (hn : (546 : Fin n) = 0)
    (hx : x ≤ 545) : ((546 - x : ℕ) : Fin n) = -(x : Fin n) := by
  rw [← add_eq_zero_iff_eq_neg, ← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  exact_mod_cast hn

theorem neg_mem_row (hs : SplitsOn13 w) {a : Fin 42} (ha : a ∈ row w c r) :
    -a ∈ row w c (-r) := by
  obtain ⟨x, hx, rfl⟩ := mem_row.mp ha
  obtain ⟨⟨hl, hu⟩, hr, he, _⟩ := mem_sites.mp hx
  refine mem_row.mpr ⟨546 - x, mem_sites.mpr ⟨⟨by omega, by omega⟩, neg_ne_zero.mpr hr,
    ?_, reflected_colour hs hx⟩, reflected_cast (n := 42) (by decide) hu⟩
  rw [reflected_cast (n := 13) (by decide) hu, he]

theorem row_neg (hs : SplitsOn13 w) (c : Fin k) (r : Fin 13) :
    row w c (-r) = (row w c r).image Neg.neg := by
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨-a, by simpa using neg_mem_row hs ha, neg_neg a⟩
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact neg_mem_row hs hb

theorem card_row_neg (hs : SplitsOn13 w) (c : Fin k) (r : Fin 13) :
    (row w c (-r)).card = (row w c r).card := by
  rw [row_neg hs, Finset.card_image_of_injective _ neg_injective]

/-- For a wrapped sum, reflect all three sites to obtain an ordinary
Schur triple. Both branches permit equal summands. -/
theorem add_notMem_row (hw : SchurColoring 545 w) (hs : SplitsOn13 w) (c : Fin k)
    (r s : Fin 13) (a : Fin 42) (ha : a ∈ row w c r)
    (b : Fin 42) (hb : b ∈ row w c s) : a + b ∉ row w c (r + s) := by
  intro hab
  obtain ⟨x, hx, rfl⟩ := mem_row.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_row.mp hb
  obtain ⟨z, hz, he⟩ := mem_row.mp hab
  obtain ⟨⟨xl, xu⟩, _, xr, xc⟩ := mem_sites.mp hx
  obtain ⟨⟨yl, yu⟩, _, yr, yc⟩ := mem_sites.mp hy
  obtain ⟨⟨zl, zu⟩, _, zr, zc⟩ := mem_sites.mp hz
  have hmod : (x + y) % 546 = z % 546 := crt
    (by rw [Nat.cast_add, xr, yr, zr]) (by rw [Nat.cast_add, he])
  rcases (show x + y = z ∨ (546 - x) + (546 - y) = 546 - z by omega) with h | h
  · apply hw x y xl yl (by omega) (xc.trans yc.symm)
    rw [h, zc, xc]
  · have hxc := reflected_colour hs hx
    have hyc := reflected_colour hs hy
    have hzc := reflected_colour hs hz
    apply hw (546 - x) (546 - y) (by omega) (by omega) (by omega) (hxc.trans hyc.symm)
    rw [h, hzc, hxc]

open scoped Pointwise in
theorem disjoint_row_sum (hw : SchurColoring 545 w) (hs : SplitsOn13 w)
    (c : Fin k) (r s : Fin 13) :
    Disjoint (row w c r + row w c s) (row w c (r + s)) := by
  apply Finset.disjoint_left.mpr
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  exact add_notMem_row hw hs c r s a ha b hb

theorem sum_row_empty (hw : SchurColoring 545 w) (hs : SplitsOn13 w)
    (hr : 21 < (row w c r).card) (ht : 21 < (row w c s).card) :
    row w c (r + s) = ∅ := by
  apply HalfSumset.target_row_empty_of_large (row w c) (add_notMem_row hw hs c)
  · rw [Fintype.card_fin]
    omega
  · rw [Fintype.card_fin]
    omega

theorem double_row_empty (hw : SchurColoring 545 w) (hs : SplitsOn13 w)
    (hr : 21 < (row w c r).card) : row w c (r + r) = ∅ :=
  sum_row_empty hw hs hr hr

/-- The indices represent the six pairs ±1 through ±6 in order. -/
def large (w : ℕ → Fin k) (c : Fin k) : Finset (Fin 6) :=
  Finset.univ.filter fun i => 21 < (row w c (positive i)).card

def emptyRows (w : ℕ → Fin k) (c : Fin k) : Finset (Fin 6) :=
  Finset.univ.filter fun i => row w c (positive i) = ∅

/-- Doubling on the six sign pairs, indexed from zero. -/
def doubleIndex : Fin 6 → Fin 6 := ![1, 3, 5, 4, 2, 0]

theorem doubleIndex_spec (i : Fin 6) :
    positive (doubleIndex i) = positive i + positive i ∨
    positive (doubleIndex i) = -(positive i + positive i) := by
  revert i
  decide

theorem doubleIndex_bijective : Function.Bijective doubleIndex := by
  have hi : Function.Injective doubleIndex :=
    fun i j => (by decide : ∀ a b, doubleIndex a = doubleIndex b → a = b) i j
  exact ⟨hi, Finite.surjective_of_injective hi⟩

/-- Doubling gives an injection from the large pairs to the empty pairs,
including the case where there are no large pairs. -/
theorem large_card_le_empty (hw : SchurColoring 545 w) (hs : SplitsOn13 w) (c : Fin k) :
    (large w c).card ≤ (emptyRows w c).card := by
  refine Finset.card_le_card_of_injOn doubleIndex ?_ doubleIndex_bijective.1.injOn
  intro i hi
  have he := double_row_empty hw hs (c := c) (r := positive i) (Finset.mem_filter.mp hi).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases doubleIndex_spec i with h | h
  · rw [h, he]
  · rw [h, row_neg hs, he, Finset.image_empty]

theorem signed_large (hs : SplitsOn13 w) (c : Fin k) :
    ∀ r ∈ signed (large w c), Fintype.card (Fin 42) < 2 * (row w c r).card := by
  intro r hr
  obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
  have h := (Finset.mem_filter.mp hi).2
  rw [Fintype.card_fin]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · omega
  · rw [card_row_neg hs]
    omega

/-- The finite signed-sumset check in `SignedResidue13` strengthens the
doubling count when at least one representative is large. -/
theorem signed_large_bound (hw : SchurColoring 545 w) (hs : SplitsOn13 w)
    (c : Fin k) (hn : (large w c).Nonempty) :
    (large w c).card ≤ 2 ∧ 2 * (large w c).card - 1 ≤ (emptyRows w c).card :=
  HalfSumset.signed_large_empty_rows (row w c) (large w c) (emptyRows w c) hn
    (add_notMem_row hw hs c) (signed_large hs c)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

end ClassicalSchur.ExteriorRows42
