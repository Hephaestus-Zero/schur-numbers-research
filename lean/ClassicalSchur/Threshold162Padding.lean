/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Threshold162Exact
import ClassicalSchur.MixedPair546

/-! Padding the mixed support preserves every eligible cyclic projection. -/

namespace ClassicalSchur.Threshold162

open MixedPairCore
open Reflection546 (labels mem_labels)

theorem padded_support {c : Nat → Fin 6} (hc : Proper 546 c)
    (hsmall : (MixedPair546.mixedLabels c).length ≤ 5) :
    ∃ D : Support, ValidSupport D ∧ CoversMixed c D ∧ D 0 = 182 ∧
      StrictMono (fun i : Fin 4 => D i.succ) := by
  let M := (MixedPair546.mixedLabels c).toFinset
  have memM {a : Nat} : a ∈ M ↔ 1 ≤ a ∧ a ≤ 272 ∧ Mixed 546 c a := by
    simp only [M, List.mem_toFinset, MixedPair546.mixedLabels, List.mem_filter,
      List.mem_range', decide_eq_true_eq, Mixed]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hm⟩
      exact ⟨by omega,by omega,hm⟩
    · intro ⟨ha,ha',hm⟩
      exact ⟨⟨a-1,by omega,by omega⟩,hm⟩
  let I := Finset.Icc 1 272
  have hMI : M ⊆ I := by
    intro a ha
    have ⟨h₁,h₂,_⟩ := memM.mp ha
    exact Finset.mem_Icc.mpr ⟨h₁,h₂⟩
  have hM : M.card ≤ 5 := (MixedPair546.mixedLabels c).toFinset_card_le.trans hsmall
  have hI : 5 ≤ I.card := by simp [I]
  obtain ⟨S,hMS,hSI,hS⟩ := Finset.exists_subsuperset_card_eq hMI hM hI
  have h182 : 182 ∈ S := hMS (memM.mpr ⟨by decide,by decide,MixedPair546.mixed182 hc⟩)
  let R := S.erase 182
  have hR : R.card = 4 := by simp [R,Finset.card_erase_of_mem h182,hS]
  let q : Fin 4 ↪o Nat := R.orderEmbOfFin hR
  let D : Support := Fin.cases 182 q
  have qmem (i : Fin 4) : q i ∈ R := R.orderEmbOfFin_mem hR i
  have qne (i : Fin 4) : q i ≠ 182 := (Finset.mem_erase.mp (qmem i)).1
  have hDj (j : Fin 5) : D j ∈ S :=
    Fin.cases h182 (fun i => Finset.mem_of_mem_erase (qmem i)) j
  refine ⟨D, ⟨?_,?_⟩, ?_, rfl, q.strictMono⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · rfl
    · exact (qne _ hij.symm).elim
    · exact (qne _ hij).elim
    · exact congrArg Fin.succ (q.injective hij)
  · intro j
    have ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (hSI (hDj j))
    exact ⟨by omega,by omega⟩
  · intro a ha hma
    have ⟨h₁,h₂⟩ := mem_labels.mp ha
    have hcent : a ≠ 273 := by
      intro he
      subst a
      exact hma rfl
    have haS := hMS (memM.mpr ⟨h₁,by omega,hma⟩)
    apply List.mem_ofFn.mpr
    by_cases ha182 : a = 182
    · exact ⟨0,ha182.symm⟩
    · have hq : a ∈ Set.range q := by
        rw [show Set.range q = ↑R from R.range_orderEmbOfFin hR]
        exact Finset.mem_erase.mpr ⟨ha182,haS⟩
      obtain ⟨i,hi⟩ := hq
      exact ⟨i.succ,hi⟩

theorem choice_preserving_projection {c : Nat → Fin 6} {D : Support}
    (hD : ValidSupport D) (hcover : CoversMixed c D) {f : Nat → Nat}
    (hf : ∀ a ∈ labels, (f a = a ∨ f a = 546-a) ∧ c (f a) ≠ c 546) :
    ∃ e : Choice, Admissible c D e ∧
      ∀ a ∈ labels, c (selectedLabel D e a) = c (f a) := by
  let e : Choice := fun j => decide (f (D j) = 546-D j)
  have hlabel (j : Fin 5) : D j ∈ labels := by
    have := hD.2 j
    exact mem_labels.mpr ⟨by omega,by omega⟩
  have hendpoint (j : Fin 5) : endpoint D e j = f (D j) := by
    by_cases hj : f (D j) = 546-D j
    · simp [endpoint,e,hj]
    · have h := (hf _ (hlabel j)).1.resolve_right hj
      have hej : e j = false := decide_eq_false hj
      simp [endpoint,hej,h]
  refine ⟨e, fun j => hendpoint j ▸ (hf _ (hlabel j)).2, ?_⟩
  intro a ha
  by_cases hmem : a ∈ List.ofFn D
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hmem
    rw [selectedLabel_on hD, hendpoint]
  · rw [selectedLabel_off e hmem]
    rcases (hf a ha).1 with he | he
    · rw [he]
    · rw [he]
      by_contra h
      exact hmem (hcover a ha h)

theorem monoTypes_congr_labels {d d' : Nat → Fin 6}
    (h : ∀ a ∈ labels, d a = d' a) :
    Multiplier162.monoTypes d = Multiplier162.monoTypes d' := by
  have edge_mem {x y : ZMod 546} (hxy : x ≠ y) : Multiplier162.edgeLabel x y ∈ labels := by
    have hp := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr hxy.symm))
    have hk := ZMod.val_lt (y-x)
    unfold Multiplier162.edgeLabel rep
    exact mem_labels.mpr ⟨by omega,by omega⟩
  ext t
  change (∃ x y z : ZMod 546, Multiplier162.MonoTriangle (fun x y =>
    d (Multiplier162.edgeLabel x y)) x y z ∧ _) ↔
    (∃ x y z : ZMod 546, Multiplier162.MonoTriangle (fun x y =>
    d' (Multiplier162.edgeLabel x y)) x y z ∧ _)
  constructor <;> rintro ⟨x,y,z,ht,rfl⟩ <;>
    refine ⟨x,y,z,⟨ht.xy_ne,ht.yz_ne,ht.xz_ne,?_,?_⟩,rfl⟩
  · simpa only [h _ (edge_mem ht.xy_ne),h _ (edge_mem ht.yz_ne)] using ht.xy_eq_yz
  · simpa only [h _ (edge_mem ht.yz_ne),h _ (edge_mem ht.xz_ne)] using ht.yz_eq_xz
  · simpa only [h _ (edge_mem ht.xy_ne),h _ (edge_mem ht.yz_ne)] using ht.xy_eq_yz
  · simpa only [h _ (edge_mem ht.yz_ne),h _ (edge_mem ht.xz_ne)] using ht.yz_eq_xz

/-- A projection that fails a 161-site test produces a padded support,
an admissible selection surviving both terminal tests, and an additional
162-site hit in its exact projected type set. -/
theorem added_case_of_five_splits {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive162) (hsmall : (MixedPair546.mixedLabels c).length ≤ 5)
    {f : Nat → Nat}
    (hf : ∀ a ∈ labels, (f a = a ∨ f a = 546-a) ∧ c (f a) ≠ c 546)
    (hshort : ¬ CoversSlopes 161 (Multiplier162.monoTypes (c ∘ f))) :
    ∃ D : Support, ∃ e : Choice,
      ValidSupport D ∧ CoversMixed c D ∧ D 0 = 182 ∧
      StrictMono (fun i : Fin 4 => D i.succ) ∧ Admissible c D e ∧
      Multiplier162.monoTypes (c ∘ selectedLabel D e) = Multiplier162.monoTypes (c ∘ f) ∧
      selectionPasses 162 D e = true ∧
      (∃ box ∈ terminalBoxes, boxPasses D (selectionPasses 162 D) box = true ∧ BoxAllows box e) ∧
      Reflection546.containsSum (forcedSites D (selectionPasses 162 D) e) = false ∧
      ∃ u ∈ slopes, (∀ t ∈ Multiplier162.monoTypes (c ∘ f), ¬ Hits 161 u t) ∧
        ∃ a, 1 ≤ a ∧ a ≤ 81 ∧ triangleType u a (162-a) ∈ Multiplier162.monoTypes (c ∘ f) := by
  obtain ⟨D,hD,hcover,hfirst,hsorted⟩ := padded_support hc hsmall
  obtain ⟨e,he,heq⟩ := choice_preserving_projection hD hcover hf
  have heqTypes : Multiplier162.monoTypes (c ∘ selectedLabel D e) =
      Multiplier162.monoTypes (c ∘ f) := monoTypes_congr_labels heq
  have hlong := monoTypes_cover162 hc hfive hD hcover he
  rw [heqTypes] at hlong
  obtain ⟨hbox,hforced⟩ := terminal_checks_of_admissible hc hfive hD hcover he
  exact ⟨D,e,hD,hcover,hfirst,hsorted,he,heqTypes,selectionPasses_of_admissible hc hfive hD hcover he,
    hbox,hforced,added_type_of_missing_short hlong hshort⟩

end ClassicalSchur.Threshold162
