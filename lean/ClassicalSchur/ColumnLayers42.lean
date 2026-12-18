import ClassicalSchur.ExteriorRows42
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-!
# Occupied columns in exterior rows

Task 11 of the main repository's `docs/classical-schur-s6/universal-obstruction.md`,
from “Counting occupied columns” in
`docs/audits/s6-early-witness-2026-12-17/balance42.md`.
The first application of Cauchy–Davenport is inside a column modulo 3.
The second counts columns modulo 7. Neither requires a Ramsey bound.
-/

namespace ClassicalSchur.ColumnLayers42

open ExteriorRows42
open scoped Fin.CommRing Pointwise

/-- CRT on the actual residues of sites in an exterior row. -/
def coords : Fin 42 ≃+* ZMod 2 × ZMod 7 × ZMod 3 :=
  (ZMod.chineseRemainder (m := 2) (n := 21) (by decide)).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.chineseRemainder (m := 7) (n := 3) (by decide)))

/-- The third coordinates occupied at parity `s` and column `x`. -/
def column (A : Finset (Fin 42)) (s : ZMod 2) (x : ZMod 7) : Finset (ZMod 3) :=
  Finset.univ.filter fun a => coords.symm (s, x, a) ∈ A

/-- Columns at parity `s` with at least `i` occupied positions. -/
def layer (A : Finset (Fin 42)) (s : ZMod 2) (i : ℕ) : Finset (ZMod 7) :=
  Finset.univ.filter fun x => i ≤ (column A s x).card

variable {A B C : Finset (Fin 42)} {s t : ZMod 2} {x y : ZMod 7} {a : ZMod 3}
  {i j k : ℕ}

theorem mem_column : a ∈ column A s x ↔ coords.symm (s, x, a) ∈ A := by
  simp only [column, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_layer : x ∈ layer A s i ↔ i ≤ (column A s x).card := by
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A disjoint third set of positive size rules out saturation in Cauchy–Davenport. -/
theorem three_sets_bound {p : ℕ} (hp : p.Prime) {X Y Z : Finset (ZMod p)}
    (h : Disjoint (X + Y) Z) (hX : X.Nonempty) (hY : Y.Nonempty) (hZ : Z.Nonempty) :
    X.card + Y.card + Z.card ≤ p + 1 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hu := Finset.card_le_univ ((X + Y) ∪ Z)
  rw [Finset.card_union_of_disjoint h, ZMod.card] at hu
  have hl := ZMod.cauchy_davenport hp hX hY
  have hz := Finset.card_pos.mpr hZ
  omega

theorem disjoint_columns (h : Disjoint (A + B) C) (s t : ZMod 2) (x y : ZMod 7) :
    Disjoint (column A s x + column B t y) (column C (s + t) (x + y)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hc
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  apply Finset.disjoint_left.mp h _ (mem_column.mp hc)
  exact Finset.mem_add.mpr ⟨_, mem_column.mp ha, _, mem_column.mp hb,
    (map_add coords.symm (s, x, a) (t, y, b)).symm⟩

theorem disjoint_layers (h : Disjoint (A + B) C) (s t : ZMod 2)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hsum : 5 ≤ i + j + k) :
    Disjoint (layer A s i + layer B t j) (layer C (s + t) k) := by
  apply Finset.disjoint_left.mpr
  intro z hz hc
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
  have hA := mem_layer.mp hx
  have hB := mem_layer.mp hy
  have hC := mem_layer.mp hc
  have h3 := three_sets_bound (by decide : Nat.Prime 3) (disjoint_columns h s t x y)
    (Finset.card_pos.mp (hi.trans hA)) (Finset.card_pos.mp (hj.trans hB))
    (Finset.card_pos.mp (hk.trans hC))
  omega

theorem three_layers_bound (h : Disjoint (A + B) C)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hsum : 5 ≤ i + j + k)
    (hA : (layer A s i).Nonempty) (hB : (layer B t j).Nonempty)
    (hC : (layer C (s + t) k).Nonempty) :
    (layer A s i).card + (layer B t j).card + (layer C (s + t) k).card ≤ 8 :=
  three_sets_bound (by decide : Nat.Prime 7) (disjoint_layers h s t hi hj hk hsum) hA hB hC

variable {n : ℕ} {w : ℕ → Fin n} {c : Fin n} {r u : Fin 13}

/-- The column coordinates use the absolute residues of the site itself. -/
theorem mem_row_column :
    a ∈ column (row w c r) s x ↔
      ∃ m ∈ sites w c r, (m : ZMod 2) = s ∧ (m : ZMod 7) = x ∧ (m : ZMod 3) = a := by
  rw [mem_column, mem_row]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [coords.eq_symm_apply, map_natCast]
  change ((m : ZMod 2), (m : ZMod 7), (m : ZMod 3)) = (s, x, a) ↔ _
  simp only [Prod.mk.injEq]

/-- Task 11. Repeated rows and columns are allowed. Row zero is empty by
definition, so nonemptiness at positive thresholds already excludes it. -/
theorem row_three_layers_bound (hw : SchurColoring 545 w) (hs : SplitsOn13 w)
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k) (hsum : 5 ≤ i + j + k)
    (hA : (layer (row w c r) s i).Nonempty) (hB : (layer (row w c u) t j).Nonempty)
    (hC : (layer (row w c (r + u)) (s + t) k).Nonempty) :
    (layer (row w c r) s i).card + (layer (row w c u) t j).card +
      (layer (row w c (r + u)) (s + t) k).card ≤ 8 :=
  three_layers_bound (disjoint_row_sum hw hs c r u) hi hj hk hsum hA hB hC

theorem neg_mem_column (hs : SplitsOn13 w) (ha : a ∈ column (row w c r) s x) :
    -a ∈ column (row w c (-r)) (-s) (-x) := by
  apply mem_column.mpr
  change coords.symm (-(s, x, a)) ∈ _
  rw [map_neg]
  exact neg_mem_row hs (mem_column.mp ha)

theorem column_neg (hs : SplitsOn13 w) (c : Fin n) (r : Fin 13) (s : ZMod 2) (x : ZMod 7) :
    column (row w c (-r)) (-s) (-x) = (column (row w c r) s x).image Neg.neg := by
  ext a
  constructor
  · intro ha
    exact Finset.mem_image.mpr ⟨-a, by simpa using neg_mem_column hs ha, neg_neg a⟩
  · intro ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact neg_mem_column hs hb

theorem layer_neg (hs : SplitsOn13 w) (c : Fin n) (r : Fin 13) (s : ZMod 2) (i : ℕ) :
    layer (row w c (-r)) (-s) i = (layer (row w c r) s i).image Neg.neg := by
  ext x
  obtain ⟨y, rfl⟩ := neg_surjective x
  rw [mem_layer, column_neg hs, Finset.card_image_of_injective _ neg_injective, ← mem_layer]
  constructor
  · exact Finset.mem_image_of_mem _
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    exact neg_injective he ▸ hz

theorem card_layer_neg (hs : SplitsOn13 w) (c : Fin n) (r : Fin 13) (s : ZMod 2) (i : ℕ) :
    (layer (row w c (-r)) (-s) i).card = (layer (row w c r) s i).card := by
  rw [layer_neg hs, Finset.card_image_of_injective _ neg_injective]

end ClassicalSchur.ColumnLayers42
