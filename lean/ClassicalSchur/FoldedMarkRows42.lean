import ClassicalSchur.LargeRowMarks42
import ClassicalSchur.RowPlacement42
import ClassicalSchur.Swap42Certificate

/-! Connect the retained folded-label certificates to the clean-set bound
and the 18-mark rotation argument in the 42-cycle. -/

namespace ClassicalSchur.FoldedMarkRows42

open ClassicalSchur.CleanRowBounds ClassicalSchur.TranslationCharge42
open ClassicalSchur.LargeRowMarks42 ClassicalSchur.RowPlacement42
open Finset

private def edge (m : ℕ) (x y : ZMod 42) : Prop :=
  Nat.testBit m (fold (y - x)) = true

private theorem edge_comm (m : ℕ) (x y : ZMod 42) : edge m x y ↔ edge m y x := by
  unfold edge
  rw [← neg_sub y x, fold_neg]

private theorem edge_add (m : ℕ) (x y t : ZMod 42) :
    edge m (x + t) (y + t) ↔ edge m x y := by
  simp [edge]

/-- The monochromatic triangles of the given folded-distance masks. -/
noncomputable def forbidden (colours : List ℕ) : Finset (Finset (ZMod 42)) := by
  classical
  exact (univ.powersetCard 3).filter fun T =>
    ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ m ∈ colours, edge m x y ∧ edge m y z ∧ edge m x z

private theorem mem_forbidden {colours : List ℕ} {T : Finset (ZMod 42)} :
    T ∈ forbidden colours ↔ T.card = 3 ∧
      ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        ∃ m ∈ colours, edge m x y ∧ edge m y z ∧ edge m x z := by
  classical
  simp [forbidden]

private theorem forbidden_translate_forward {colours : List ℕ} {T : Finset (ZMod 42)}
    (t : ZMod 42) (hT : T ∈ forbidden colours) : translate T t ∈ forbidden colours := by
  obtain ⟨hcard, x, hx, y, hy, z, hz, hxy, hxz, hyz, m, hm, h⟩ := mem_forbidden.mp hT
  refine mem_forbidden.mpr ⟨by simpa [TranslationCharge42.translate] using hcard,
    x + t, by simpa [mem_translate], y + t, by simpa [mem_translate],
    z + t, by simpa [mem_translate], by simpa, by simpa, by simpa, m, hm, ?_⟩
  simpa only [edge_add] using h

theorem forbidden_translate (colours : List ℕ) (t : ZMod 42) (T : Finset (ZMod 42)) :
    T ∈ forbidden colours ↔ translate T t ∈ forbidden colours := by
  refine ⟨forbidden_translate_forward t, fun h => ?_⟩
  simpa [translate_translate] using forbidden_translate_forward (-t) h

private theorem edge_of_ascending {m : ℕ} {x y : ZMod 42} (h : x.val < y.val) :
    edge m x y ↔ Nat.testBit m (Swap42Certificate.distance x.val y.val) = true := by
  simp [edge, RowPlacement42.fold, Swap42Certificate.distance, ZMod.val_sub h.le]

private def pointsSet (points : List ℕ) : Finset (ZMod 42) :=
  univ.filter fun x => x.val ∈ points

/-- A checked list of marked points is clean for the actual folded triangles. -/
private theorem clean_of_swap_certificate {points colours : List ℕ}
    (h : Swap42Certificate.clean points colours) : Clean (forbidden colours) (pointsSet points) := by
  intro T hT hsub
  obtain ⟨_, x, hx, y, hy, z, hz, hxy, hxz, hyz, m, hm, e₁, e₂, e₃⟩ := mem_forbidden.mp hT
  have hxP : x.val ∈ points := (mem_filter.mp (hsub hx)).2
  have hyP : y.val ∈ points := (mem_filter.mp (hsub hy)).2
  have hzP : z.val ∈ points := (mem_filter.mp (hsub hz)).2
  have hne₁ : x.val ≠ y.val := fun he => hxy (ZMod.val_injective 42 he)
  have hne₂ : x.val ≠ z.val := fun he => hxz (ZMod.val_injective 42 he)
  have hne₃ : y.val ≠ z.val := fun he => hyz (ZMod.val_injective 42 he)
  have exclude (a b c : ZMod 42) (ha : a.val ∈ points) (hb : b.val ∈ points)
      (hc : c.val ∈ points) (hab : a.val < b.val) (hbc : b.val < c.val)
      (eab : edge m a b) (ebc : edge m b c) (eac : edge m a c) : False :=
    h a.val ha b.val hb c.val hc hab hbc m hm
      ⟨(edge_of_ascending hab).mp eab, (edge_of_ascending hbc).mp ebc,
        (edge_of_ascending (hab.trans hbc)).mp eac⟩
  have e₄ := (edge_comm m x y).mp e₁
  have e₅ := (edge_comm m y z).mp e₂
  have e₆ := (edge_comm m x z).mp e₃
  have order : (x.val < y.val ∧ y.val < z.val) ∨ (x.val < z.val ∧ z.val < y.val) ∨
      (y.val < x.val ∧ x.val < z.val) ∨ (y.val < z.val ∧ z.val < x.val) ∨
      (z.val < x.val ∧ x.val < y.val) ∨ (z.val < y.val ∧ y.val < x.val) := by omega
  rcases order with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact exclude x y z hxP hyP hzP h₁ h₂ e₁ e₂ e₃
  · exact exclude x z y hxP hzP hyP h₁ h₂ e₃ e₅ e₁
  · exact exclude y x z hyP hxP hzP h₁ h₂ e₄ e₃ e₂
  · exact exclude y z x hyP hzP hxP h₁ h₂ e₂ e₆ e₄
  · exact exclude z x y hzP hxP hyP h₁ h₂ e₆ e₁ e₅
  · exact exclude z y x hzP hyP hxP h₁ h₂ e₅ e₄ e₆

private theorem mark0_eq : pointsSet Swap42Certificate.mark0 = mark18 .sig905 := by
  decide +kernel

private theorem mark4_eq : pointsSet Swap42Certificate.mark4 = mark18 .sig3237 := by
  decide +kernel

/-- An explicit 18-mark set is clean for each folded labeling in the retained
85-row certificate. The 3109 entries can use the same mask as the 3237 entries. -/
theorem retained_clean18 (r : ℕ × List ℕ) (hr : r ∈ Swap42Certificate.assignments) :
    Clean (forbidden r.2) (mark18 (if r.1 = 905 then .sig905 else .sig3237)) := by
  have h := Swap42Certificate.retained_clean r hr
  split_ifs at h ⊢ with hs
  · rw [← mark0_eq]
    exact clean_of_swap_certificate h.1
  · rw [← mark4_eq]
    exact clean_of_swap_certificate h.1

/-- The retained certificate supplies the mark hypothesis for the large-row
overlap bound for each of its folded labelings. -/
theorem retained_maximum_overlap {r : ℕ × List ℕ} (hr : r ∈ Swap42Certificate.assignments)
    {A : Finset (ZMod 42)} {j : ℕ} (hA : CleanBound (forbidden r.2) A j)
    (hlarge : 2 * j < A.card) :
    let P := mark18 (if r.1 = 905 then .sig905 else .sig3237)
    ∃ t : ZMod 42, (∀ u, (A ∩ translate P u).card ≤ (A ∩ translate P t).card) ∧
      3 * (2 * j + 1) ≤ 7 * (A ∩ translate P t).card ∧ (A ∩ translate P t).card ≤ j :=
  maximum_overlap (mark18_card _) (forbidden_translate r.2) (retained_clean18 r hr) hA hlarge

end ClassicalSchur.FoldedMarkRows42
