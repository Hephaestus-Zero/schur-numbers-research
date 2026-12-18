import ClassicalSchur.ProjectedWindow49Colouring
import ClassicalSchur.SevenTriangleVertices

/-!
The projected triangle argument from `charge78.md`, section “A further two units
when the e budget is 27”. Only the support and the three low terminal labels are
needed for the geometry. The clean-subset budgets remain separate inputs.
-/

namespace ClassicalSchur.ProjectedWindow49Geometry

open MixedPairCore SevenTriangleClassification SevenTriangleVertices SevenDesignatedCap
open ProjectedWindow49 ProjectedWindow49Colouring

/-- The folded mixed support and the orientation of its noncentral members. -/
structure Support (c : ℕ → Fin 6) : Prop where
  cover : ∀ q, 0 < q → q ≤ 273 → Mixed 546 c q →
    q = 56 ∨ q = 182 ∨ q = 231 ∨ q = 238
  low56 : c 56 = c 546
  low231 : c 231 = c 546
  low238 : c 238 = c 546

variable {c : ℕ → Fin 6}

private def Step (a : ℕ) : Prop := a = 56 ∨ a = 231 ∨ a = 238

private theorem mixed_step (hD : Support c) (he : c 182 ≠ c 546)
    {a : ℕ} (ha : 0 < a ∧ a < 546) (hm : Mixed 546 c a)
    (hne : colour c a ≠ c 182) :
    Step (rep 546 a) ∧ colour c a = c (546 - rep 546 a) := by
  have hs := hD.cover (rep 546 a) (rep_bounds ha.1 ha.2).1 (by unfold rep; omega)
    ((mixed_rep ha.2).2 hm)
  rcases hs with h | h | h | h <;>
    simp [Step, colour, selected, h, he, hD.low56, hD.low231, hD.low238] at hne ⊢

/-- A positive difference of distinct steps is 7, 175 or 182. At each
such distance the selected label is the low endpoint. -/
private theorem low_diff (hc : Proper 546 c) (hD : Support c) (he : c 182 ≠ c 546)
    {a b : ℕ} (ha : Step a) (hb : Step b) (hlt : a < b) :
    selected (n := 546) c (b - a) = b - a := by
  unfold Step at ha hb
  have h : c (b-a) ≠ c 546 := by
    intro ht
    have hm : Mixed 546 c (b-a) := by
      intro heq
      exact hc (b-a) (546-(b-a)) (by omega) (by omega) (by omega)
        ⟨heq, by rw [← heq, ht, show b-a + (546-(b-a)) = 546 by omega]⟩
    have hd := hD.cover (b-a) (by omega) (by omega) hm
    have heq : b-a = 182 := by omega
    exact he (heq ▸ ht)
  simp [selected, h]

/-- The two high endpoints of the same colour forbid their positive
difference from carrying that colour. -/
private theorem forbid_diff (hc : Proper 546 c) (hD : Support c) (he : c 182 ≠ c 546)
    {a b z : ℕ} (ha : Step a) (hb : Step b) (hlt : a < b)
    (hz : rep 546 z = b-a) (h1 : c (546-a) = c (546-b))
    (h2 : c (546-a) = colour c z) : False := by
  rw [colour, hz, low_diff hc hD he ha hb hlt] at h2
  unfold Step at ha hb
  exact hc (546-b) (b-a) (by omega) (by omega) (by omega)
    ⟨h1.symm.trans h2, by rw [show 546-b + (b-a) = 546-a by omega, ← h2]⟩

private theorem same_sign (hc : Proper 546 c) (hD : Support c) (he : c 182 ≠ c 546)
    {a b z : ℕ} (ha : 0 < a ∧ a < 546) (hb : 0 < b ∧ b < 546)
    (hz : 0 < z ∧ z < 546) (hs : (a+b)%546 = z)
    (ma : Mixed 546 c a) (mb : Mixed 546 c b) (hne : colour c a ≠ c 182)
    (h1 : colour c a = colour c b) (h2 : colour c a = colour c z) :
    (Step a ∧ Step b) ∨ (Step (546-b) ∧ Step (546-a)) := by
  obtain ⟨sa, ea⟩ := mixed_step hD he ha ma hne
  obtain ⟨sb, eb⟩ := mixed_step hD he hb mb (h1 ▸ hne)
  have hab := ea.symm.trans (h1.trans eb)
  have haz := ea.symm.trans h2
  have hdiff : rep 546 z ≠ rep 546 b - rep 546 a := by
    intro eq
    exact forbid_diff hc hD he sa sb (by unfold rep at *; omega) eq hab haz
  have hdiff' : rep 546 z ≠ rep 546 a - rep 546 b := by
    intro eq
    exact forbid_diff hc hD he sb sa (by unfold rep at *; omega) eq hab.symm
      (hab.symm.trans haz)
  unfold rep at sa sb hdiff hdiff'
  by_cases h : a ≤ 546-a
  · have h' : b ≤ 546-b := by omega
    exact Or.inl ⟨by rwa [min_eq_left h] at sa, by rwa [min_eq_left h'] at sb⟩
  · have h' : 546-b ≤ b := by omega
    exact Or.inr ⟨by rwa [min_eq_right h'] at sb, by rwa [min_eq_right (by omega)] at sa⟩

private def arc (x y : Fin 546) := (y.val + 546 - x.val) % 546

private theorem arc_bounds {x y : Fin 546} (h : x ≠ y) : 0 < arc x y ∧ arc x y < 546 := by
  have hne : x.val ≠ y.val := fun he ↦ h (Fin.ext he)
  unfold arc
  omega

private theorem arc_rev {x y : Fin 546} (h : x ≠ y) : arc y x = 546 - arc x y := by
  have hp := arc_bounds h
  unfold arc at *
  omega

private theorem arc_sum (x y z : Fin 546) : (arc x y + arc y z)%546 = arc x z := by
  unfold arc
  omega

private theorem project_step {x y : Fin 546} (h : Step (arc x y)) :
    ∃ a ∈ ({7, 8} : Finset (Fin 26)), project x + a = project y := by
  unfold Step arc at h
  rcases h with h | h | h
  · refine ⟨8, by decide, Fin.ext ?_⟩
    change ((x.val / 7) % 26 + 8) % 26 = (y.val / 7) % 26
    omega
  · refine ⟨7, by decide, Fin.ext ?_⟩
    change ((x.val / 7) % 26 + 7) % 26 = (y.val / 7) % 26
    omega
  · refine ⟨8, by decide, Fin.ext ?_⟩
    change ((x.val / 7) % 26 + 8) % 26 = (y.val / 7) % 26
    omega

private theorem no_path {t : Finset (Fin 546)} (hclean : Clean (t.image project))
    {x y z : Fin 546} (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t)
    (sa : Step (arc x y)) (sb : Step (arc y z)) : False := by
  obtain ⟨a, ha, ea⟩ := project_step sa
  obtain ⟨b, hb, eb⟩ := project_step sb
  apply hclean (project x) (Finset.mem_image_of_mem _ hx) a ha b hb
  · rw [ea]
    exact Finset.mem_image_of_mem _ hy
  · rw [ea, eb]
    exact Finset.mem_image_of_mem _ hz

private theorem no_mixed_path (hc : Proper 546 c) (hD : Support c)
    (he : c 182 ≠ c 546) {t : Finset (Fin 546)} (hclean : Clean (t.image project))
    {x y z : Fin 546} (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (ma : Mixed 546 c (arc x y)) (mb : Mixed 546 c (arc y z))
    (hne : cycleEdge c x y ≠ c 182)
    (h1 : cycleEdge c x y = cycleEdge c y z) (h2 : cycleEdge c x y = cycleEdge c x z) :
    False := by
  rcases same_sign hc hD he (arc_bounds hxy) (arc_bounds hyz) (arc_bounds hxz)
      (arc_sum x y z) ma mb hne h1 h2 with ⟨sa, sb⟩ | ⟨sa, sb⟩
  · exact no_path hclean hx hy hz sa sb
  · rw [← arc_rev hyz] at sa
    rw [← arc_rev hxy] at sb
    exact no_path hclean hz hy hx sa sb

/-- Every monochromatic triangle in a matched central-colour row would
project to a forbidden path of two consecutive steps in {7,8}. -/
theorem triangleFree_of_clean (hc : Proper 546 c) (hD : Support c)
    (r : ℕ) (t : Finset (Fin 546)) (ht : t ⊆ row c r) (hclean : Clean (t.image project)) :
    TriangleFree c t := by
  rintro x hx y hy z hz hxy hyz hxz ⟨h1, h2⟩
  have fx : x ∈ family c (c 182) := (Finset.mem_filter.mp (ht hx)).1
  have fy : y ∈ family c (c 182) := (Finset.mem_filter.mp (ht hy)).1
  have hne := cycleEdge_ne_matched_colour hc fx fy hxy
  have he : c 182 ≠ c 546 := by
    rw [← (Finset.mem_filter.mp fx).2]
    exact SevenColumnBridge.matched_ne_terminal hc (Finset.mem_filter.mp fx).1
  have hm := two_mixed hc (arc_bounds hxy) (arc_bounds hyz) (arc_bounds hxz)
    (arc_sum x y z) h1 (h1.symm.trans h2)
  have rev : Mixed 546 c (arc x z) → Mixed 546 c (arc z x) := by
    intro hm
    rw [arc_rev hxz]
    unfold Mixed
    rw [show 546 - (546 - arc x z) = arc x z by have := arc_bounds hxz; omega]
    exact Ne.symm hm
  have h3 := h2.trans (edge_symm c x z)
  rcases hm with ⟨ma, mb⟩ | ⟨ma, mz⟩ | ⟨mb, mz⟩
  · exact no_mixed_path hc hD he hclean hx hy hz hxy hyz hxz ma mb hne h1 h2
  · exact no_mixed_path hc hD he hclean hz hx hy hxz.symm hxy hyz.symm (rev mz) ma
      (h3 ▸ hne) h3.symm (h3.symm.trans (h1.trans (edge_symm c y z)))
  · exact no_mixed_path hc hD he hclean hy hz hx hyz hxz.symm hxy.symm mb (rev mz)
      (h1 ▸ hne) (h1.symm.trans h3) (h1.symm.trans (edge_symm c x y))

/-- Under the four-distance support and low terminal labels, the three row
budgets alone suffice for the projected 49-site estimate. -/
theorem site_rows_le_49 (hc : Proper 546 c) (hD : Support c)
    (j k l : ℕ) (hj : j + k + l ≤ 27)
    (hbudget1 : ∀ t ⊆ row c 1, TriangleFree c t → t.card ≤ j)
    (hbudget2 : ∀ t ⊆ row c 2, TriangleFree c t → t.card ≤ k)
    (hbudget3 : ∀ t ⊆ row c 3, TriangleFree c t → t.card ≤ l) :
    (siteRow c 1).card + (siteRow c 2).card + (siteRow c 3).card ≤ 49 := by
  apply site_rows_le_49_of_folded_support hc _ j k l hj
    (fun r _ ↦ triangleFree_of_clean hc hD r) hbudget1 hbudget2 hbudget3
  intro q hq hle hm
  have hs := hD.cover q hq hle hm
  omega

end ClassicalSchur.ProjectedWindow49Geometry
