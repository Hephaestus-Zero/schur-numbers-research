/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-!
# Two exceptional differences on the 546-cycle

The monochromatic clique step of `research/five-split-strengthening/two.md`.
For an ordinary edge of a monochromatic clique, every other vertex is a
common exceptional neighbour. With five vertices this gives a pair of
opposite offsets at one endpoint, whose translates at the other endpoint
force the second label and the ordinary edge.
-/

namespace ClassicalSchur.TwoException

open Finset

abbrev Vertex := ZMod 546

/-- The four directed offsets allowed by the two exceptional labels. -/
def offsets (d : Vertex) : Finset Vertex := {182, -182, d, -d}

theorem offsets_mem {d x : Vertex} :
    x ∈ offsets d ↔ x = 182 ∨ x = -182 ∨ x = d ∨ x = -d := by
  simp [offsets]

theorem neg_mem_offsets {d x : Vertex} (h : x ∈ offsets d) : -x ∈ offsets d := by
  rcases offsets_mem.mp h with rfl | rfl | rfl | rfl <;> simp [offsets_mem]

theorem val_neg_label {d : Vertex} (hd : 0 < d.val) : (-d).val = 546 - d.val := by
  have : NeZero d := ⟨by intro h; simp [h] at hd⟩
  exact ZMod.val_neg_of_ne_zero d

private theorem offsets_val {d x : Vertex} (hd : 0 < d.val) (h : x ∈ offsets d) :
    x.val = 182 ∨ x.val = 364 ∨ x.val = d.val ∨ x.val = 546-d.val := by
  rcases offsets_mem.mp h with rfl | rfl | rfl | rfl
  · exact .inl (by decide)
  · exact .inr (.inl (by decide))
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (val_neg_label hd)))

/-- Opposite offsets that translate back into the four offsets force the
order-six subgroup. -/
theorem opposite_offsets {d t r : Vertex} (hd : 0 < d.val) (hd' : d.val < 273)
    (ht : t ≠ 0) (hr : r = 182 ∨ r = d)
    (hp : t + r ∈ offsets d) (hm : t + -r ∈ offsets d) :
    d = 91 ∧ t = 273 := by
  have hv := t.val_lt
  have ht' : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht (ZMod.val_injective 546 h))
  have hp' := offsets_val hd hp
  have hm' := offsets_val hd hm
  rw [ZMod.val_add] at hp' hm'
  suffices h : d.val = 91 ∧ t.val = 273 from
    ⟨ZMod.val_injective 546 h.1, ZMod.val_injective 546 h.2⟩
  rcases hr with rfl | rfl
  · rw [show (182 : Vertex).val = 182 by decide] at hp'
    rw [show (-182 : Vertex).val = 364 by decide] at hm'
    omega
  · rw [val_neg_label hd] at hm'
    omega

theorem pair_no_translate {r t : Vertex} (hr : 0 < r.val) (hr' : r.val < 273)
    (ht : t ≠ 0) (hp : t + r ∈ ({r, -r} : Finset Vertex))
    (hm : t + -r ∈ ({r, -r} : Finset Vertex)) : False := by
  have hv := t.val_lt
  have ht' : 0 < t.val := Nat.pos_of_ne_zero (fun h => ht (ZMod.val_injective 546 h))
  have hval : ∀ u ∈ ({r, -r} : Finset Vertex), u.val = r.val ∨ u.val = 546-r.val := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact .inl rfl
    · exact .inr (val_neg_label hr)
  have hp' := hval _ hp
  have hm' := hval _ hm
  rw [ZMod.val_add] at hp' hm'
  rw [val_neg_label hr] at hm'
  omega

/-- A finite set closed under translation by a step has cardinality
annihilating that step. -/
theorem card_step {V : Finset Vertex} {r : Vertex} (h : ∀ x ∈ V, x + r ∈ V) :
    V.card • r = 0 := by
  have hsub : V.image (· + r) ⊆ V := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact h x hx
  have heq := eq_of_subset_of_card_le hsub
    (le_of_eq (card_image_of_injective V (add_left_injective r)).symm)
  have hs : (∑ x ∈ V, (x + r)) = ∑ x ∈ V, x := by
    conv => rhs; rw [← heq]
    exact (sum_image (f := fun x : Vertex => x)
      (Function.Injective.injOn (add_left_injective r))).symm
  rw [sum_add_distrib, sum_const] at hs
  exact add_left_cancel (hs.trans (add_zero _).symm)

/-- Every vertex in `V` meets at most one edge outside `F`. -/
def Matched (F V : Finset Vertex) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → x ≠ z → y ≠ z → y - x ∈ F ∨ z - x ∈ F

/-- Either all vertices see only exceptional edges, or deleting an ordinary
edge gives a set of exceptional offsets whose translate is also exceptional. -/
theorem matched_cases {F V : Finset Vertex} (hF : ∀ u ∈ F, -u ∈ F)
    (h : Matched F V) :
    (V.card ≤ F.card + 1 ∧ (V.card = F.card + 1 → ∀ x ∈ V, ∀ r ∈ F, x + r ∈ V)) ∨
    ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ ∃ T ⊆ F, T.card + 2 = V.card ∧
      ∀ u ∈ T, (x - y) + u ∈ F := by
  by_cases he : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → y - x ∈ F
  · left
    have hi (x : Vertex) (hx : x ∈ V) :
        (V.erase x).image (· - x) ⊆ F ∧ ((V.erase x).image (· - x)).card + 1 = V.card := by
      constructor
      · intro u hu
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hu
        exact he x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
      · rw [card_image_of_injective _ sub_left_injective, card_erase_add_one hx]
    constructor
    · rcases V.eq_empty_or_nonempty with hV | ⟨x, hx⟩
      · simp [hV]
      · exact (hi x hx).2.symm.le.trans (Nat.add_le_add_right (card_le_card (hi x hx).1) 1)
    · intro hc x hx r hr
      obtain ⟨hs, hc'⟩ := hi x hx
      rw [← eq_of_subset_of_card_le hs (by omega)] at hr
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
      simpa only [add_sub_cancel] using (mem_erase.mp hy).2
  · right
    push Not at he
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := he
    have hne' : x - y ∉ F := fun h' => hne (by simpa using hF _ h')
    let R := (V.erase x).erase y
    have hR (z : Vertex) (hz : z ∈ R) : z - x ∈ F ∧ z - y ∈ F := by
      obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
      obtain ⟨hzx, hzV⟩ := mem_erase.mp hz'
      exact ⟨(h x hx y hy z hzV hxy hzx.symm hzy.symm).resolve_left hne,
        (h y hy x hx z hzV hxy.symm hzy.symm hzx.symm).resolve_left hne'⟩
    refine ⟨x, hx, y, hy, hxy, R.image (· - x), ?_, ?_, ?_⟩
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      exact (hR z hz).1
    · have hy' : y ∈ V.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
      rw [card_image_of_injective _ sub_left_injective]
      unfold R
      have := card_erase_add_one hx
      have := card_erase_add_one hy'
      omega
    · intro u hu
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
      rw [show x - y + (z - x) = z - y by abel]
      exact (hR z hz).2

theorem Matched.card_le {F V : Finset Vertex} (h : Matched F V)
    (hF : ∀ u ∈ F, -u ∈ F) : V.card ≤ F.card + 2 := by
  rcases matched_cases hF h with ⟨hle, _⟩ | ⟨_, _, _, _, _, _, hsub, hc, _⟩
  · omega
  · have := card_le_card hsub
    omega

theorem Matched.card_le_three {r : Vertex} {V : Finset Vertex} (hr : 0 < r.val)
    (hr' : r.val < 273) (h : Matched {r, -r} V) : V.card ≤ 3 := by
  have hF : ∀ u ∈ ({r, -r} : Finset Vertex), -u ∈ ({r, -r} : Finset Vertex) := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> simp
  have h2 : ({r, -r} : Finset Vertex).card ≤ 2 := card_le_two
  rcases matched_cases hF h with ⟨hle, _⟩ | ⟨x, _, y, _, hxy, T, hsub, hc, ht⟩
  · omega
  · by_contra! hn
    have he := eq_of_subset_of_card_le hsub (by omega)
    subst T
    exact pair_no_translate hr hr' (sub_ne_zero.mpr hxy) (ht _ (by simp)) (ht _ (by simp))

theorem four_offsets {d : Vertex} (hd : 0 < d.val) (hd' : d.val < 273)
    (hne : d ≠ 182) : (offsets d).card = 4 := by
  have hv := val_neg_label hd
  have hdv : d.val ≠ 182 := fun h => hne (ZMod.val_injective 546 h)
  have h1 : (182 : Vertex) ≠ -d := by
    intro h
    rw [← h, show (182 : Vertex).val = 182 by decide] at hv
    omega
  have h2 : (-182 : Vertex) ≠ d := by
    intro h
    rw [← h, show (-182 : Vertex).val = 364 by decide] at hd'
    omega
  have h3 : d ≠ -d := by
    intro h
    rw [← h] at hv
    omega
  simp [offsets, show (182 : Vertex) ≠ -182 by decide, hne.symm, h1, h2, h3]

/-- A monochromatic five-clique forces both an exceptional label 91 and
an ordinary edge of length 273. -/
theorem Matched.five {V : Finset Vertex} {d : Vertex} (hd : 0 < d.val)
    (hd' : d.val < 273) (hne : d ≠ 182)
    (h : Matched (offsets d) V) (hc : 5 ≤ V.card) :
    d = 91 ∧ ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ x - y = 273 := by
  have h4 := four_offsets hd hd' hne
  rcases matched_cases (fun _ _h => neg_mem_offsets _h) h with
    ⟨hle, hcl⟩ | ⟨x, hx, y, hy, hxy, T, hsub, hcard, ht⟩
  · have hstep := card_step (r := 182) (fun x hx => hcl (by omega) x hx _ (by simp [offsets]))
    rw [show V.card = 5 by omega] at hstep
    exact absurd hstep (by decide)
  · suffices hp : ∃ r : Vertex, (r = 182 ∨ r = d) ∧ r ∈ T ∧ -r ∈ T by
      obtain ⟨r, hr, hp, hm⟩ := hp
      obtain ⟨h91, h273⟩ := opposite_offsets hd hd' (sub_ne_zero.mpr hxy) hr
        (ht r hp) (ht (-r) hm)
      exact ⟨h91, x, hx, y, hy, hxy, h273⟩
    by_contra! hbad
    let pick (r : Vertex) := if r ∈ T then r else -r
    have hpair : T ⊆ {pick 182, pick d} := by
      intro z hz
      rcases offsets_mem.mp (hsub hz) with h | h | h | h
      · subst z; simp [pick, hz]
      · subst z
        have hmiss : (182 : Vertex) ∉ T := fun ha => hbad _ (.inl rfl) ha hz
        simp [pick, hmiss]
      · subst z; simp [pick, hz]
      · subst z
        have hmiss : d ∉ T := fun ha => hbad _ (.inr rfl) ha hz
        simp [pick, hmiss]
    have hle := (card_le_card hpair).trans card_le_two
    omega

end ClassicalSchur.TwoException
