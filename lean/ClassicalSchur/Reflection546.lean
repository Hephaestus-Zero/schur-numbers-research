/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Arithmetic
import ClassicalSchur.Reflection546OrientData
import ClassicalSchur.MixedPair546
import Init.Data.List.Sort.Lemmas

/-!
# Concentration of four mixed pairs at sum 546

The compulsory label is 182. If there are exactly four mixed pairs, all
four labels are divisible by 7 or all are divisible by 13.
-/
namespace ClassicalSchur.Reflection546
open MixedPairCore

private theorem certify {a b c mask : Nat} (ha : 1 ≤ a) (ha' : a ≤ 272)
    (hm : (b,mask) ∈ (groups[a]?.getD [])) (hc : 1 ≤ c ∧ c ≤ 272)
    (hbit : mask.testBit c = true) : certified a b c = true := by
  let k := (a-1)/8
  have hk : k < 34 := by dsimp [k]; omega
  have ha'' : a ∈ List.range' (1+8*k) 8 :=
    List.mem_range'.mpr ⟨a-(1+8*k),by dsimp [k]; omega,by dsimp [k]; omega⟩
  have hc' : c ∈ List.range' 1 272 :=
    List.mem_range'.mpr ⟨c-1,by omega,by omega⟩
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (all_cert_blocks k hk) a ha'') (b,mask) hm) c hc'
  simpa only [hbit, ↓reduceIte] using h

private theorem checked_orientations {S : List Nat} {os : List (List Nat)}
    {ws : List (Nat × Nat)} (hS : S ∈ os) (h : checkChoices os ws = true) :
    ∃ u v, v*u%546 = 1 ∧ orientOK S v u = true := by
  induction os generalizing ws with
  | nil => simp at hS
  | cons a rest ih =>
    cases ws with
    | nil => simp [checkChoices] at h
    | cons uv us =>
      rcases uv with ⟨u,v⟩
      simp only [checkChoices,Bool.and_eq_true,beq_iff_eq] at h
      rcases List.mem_cons.mp hS with rfl | e
      · exact ⟨u,v,h.1.1,h.1.2⟩
      · exact ih e h.2

private theorem length_three_form {L : List Nat} (hl : L.length=3) :
    ∃ a b c, L=[a,b,c] := by
  cases L with
  | nil => simp at hl
  | cons a L =>
    cases L with
    | nil => simp at hl
    | cons b L =>
      cases L with
      | nil => simp at hl
      | cons c L =>
        have h : L.length=0 := by simp only [List.length_cons] at hl; omega
        rw [List.length_eq_zero_iff] at h
        subst L
        exact ⟨a,b,c,rfl⟩

private theorem sorted_support {c : Nat → Fin 6}
    (hc : MixedPairCore.Proper 546 c) (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∃ a b d, 1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧ a≠182 ∧ b≠182 ∧ d≠182 ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  let L := MixedPair546.mixedLabels c
  change L.length=4 at hsize
  have hnodup : L.Nodup := List.Pairwise.sublist List.filter_sublist (List.nodup_range' 1)
  have h182 : 182 ∈ L := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range'.mpr ⟨181,by decide,by decide⟩,
      decide_eq_true (MixedPair546.mixed182 hc)⟩
  let D := L.erase 182
  have hl : D.length=3 := by simp [D,List.length_erase_of_mem h182,hsize]
  have hnot : 182 ∉ D := hnodup.not_mem_erase
  have hnodupD : D.Nodup := hnodup.sublist List.erase_sublist
  let V := D.mergeSort (fun i j => decide (i≤j))
  have hmem (x : Nat) : x ∈ V ↔ x ∈ D := List.mem_mergeSort
  have hlen : V.length=3 := by simp [V,hl]
  have hnd : V.Nodup := hnodupD.perm (List.mergeSort_perm _ _).symm
  have hsort : V.Pairwise (fun i j => decide (i≤j)=true) :=
    List.pairwise_mergeSort (le := fun i j : Nat => decide (i≤j))
      (fun _ _ _ h h' => decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
      (fun i j => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact Nat.le_total i j) D
  obtain ⟨a,b,d,hv⟩ := length_three_form hlen
  rw [hv] at hsort hnd hmem
  have hab : a ≤ b := of_decide_eq_true ((List.pairwise_cons.mp hsort).1 _ (by simp))
  have hbd : b ≤ d := of_decide_eq_true ((List.pairwise_cons.mp (List.pairwise_cons.mp hsort).2).1 _ (by simp))
  have hab' : a ≠ b := (List.nodup_cons.mp hnd).1 ∘ (fun h => h ▸ List.mem_cons_self)
  have hbd' : b ≠ d := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 ∘
    (fun h => h ▸ List.mem_cons_self)
  have hdmem (x : Nat) (hx : x ∈ [a,b,d]) : x ∈ L := List.erase_subset ((hmem x).mp hx)
  have habounds : 1 ≤ a ∧ a ≤ 272 := by
    have hx := (List.mem_filter.mp (hdmem a (by simp))).1
    obtain ⟨y,hy,rfl⟩ := List.mem_range'.mp hx
    omega
  have hdbounds : 1 ≤ d ∧ d ≤ 272 := by
    have hx := (List.mem_filter.mp (hdmem d (by simp))).1
    obtain ⟨y,hy,rfl⟩ := List.mem_range'.mp hx
    omega
  have ha182 : a ≠ 182 := (hnodup.mem_erase_iff.mp ((hmem a).mp (by simp))).1
  have hb182 : b ≠ 182 := (hnodup.mem_erase_iff.mp ((hmem b).mp (by simp))).1
  have hd182 : d ≠ 182 := (hnodup.mem_erase_iff.mp ((hmem d).mp (by simp))).1
  refine ⟨a,b,d,habounds.1,by omega,by omega,hdbounds.2,ha182,hb182,hd182,?_⟩
  intro x
  constructor
  · intro hx
    by_cases hx' : x=182
    · simp [hx']
    · have hd' : x ∈ D := (List.mem_erase_of_ne hx').mpr hx
      have hv' := (hmem x).mpr hd'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv' ⊢
      exact Or.inr hv'
  · intro hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | h | h | h
    · exact h182
    · exact hdmem x (by simp [h])
    · exact hdmem x (by simp [h])
    · exact hdmem x (by simp [h])

theorem four_pair_support {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    ∃ a b d, 1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧ d≠182 ∧
      (a,b,d) ∈ possible ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,ha',hb',hd',hform⟩ := sorted_support hc hsize
  have support (x : Nat) (hx : x ∈ labels) (hm : Mixed 546 c x) :
      x ∈ [182,a,b,d] := by
    have hx' := mem_labels.mp hx
    have hcenter : x ≠ 273 := by
      intro he
      apply hm
      rw [he]
    have hmem : x ∈ MixedPair546.mixedLabels c := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_range'.mpr ⟨x-1,by omega,by omega⟩,decide_eq_true hm⟩
    exact (hform x).mp hmem
  have hnot (r : MaskRow) (hr : r ∈ rows) : ¬ Clean ([182,a,b,d].map (p r.multiplier)) := by
    intro h
    have hr' := row_bits hr ⟨by omega,hd⟩
    exact forbid_clean hc hfive support hr'.1.1 h
  obtain ⟨mask,hm,hbit⟩ := checked_survivor ha hab hbd hd ha' hb' hnot
  have hcert := certify ha (by omega) hm ⟨by omega,hd⟩ hbit
  simp only [certified,Bool.or_eq_true] at hcert
  have hpossible : (a,b,d) ∈ possible := by
    rcases hcert with hpossible | hcert
    · exact List.contains_iff_mem.mp hpossible
    · exfalso
      have hD : [182,a,b,d] ⊆ labels := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        apply mem_labels.mpr
        rcases hx with rfl | rfl | rfl | rfl <;> omega
      obtain ⟨S,hS,hE,hcover⟩ := nonendpoint_selection hc _ hD
      obtain ⟨u,v,hu,hgood⟩ := checked_orientations hS hcert
      exact forbid_orientation hc hfive support hE hcover hu hgood
  exact ⟨a,b,d,ha,hab,hbd,hd,hd',hpossible,hform⟩

/-- The arithmetic cover contains 163 candidates with four distinct labels. -/
theorem possible_distinct_count :
    (possible.filter fun (_,_,d) => decide (d ≠ 182)).length = 163 := by decide +kernel

/-- The retained candidates are pairwise distinct and have four distinct labels. -/
theorem possible_distinct_nodup :
    (possible.filter fun (_,_,d) => decide (d ≠ 182)).Nodup := by decide +kernel

theorem possible_distinct_wellFormed :
    (possible.filter fun (_,_,d) => decide (d ≠ 182)).all
      (fun (a,b,d) => decide (1 ≤ a ∧ a<b ∧ b<d ∧ d≤272 ∧
        a≠182 ∧ b≠182 ∧ d≠182)) = true := by decide +kernel

/-- Any four mixed-pair labels are all divisible by 7 or all divisible by 13. -/
theorem four_pair_concentration {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length=4) :
    (∀ x ∈ MixedPair546.mixedLabels c, x%7=0) ∨
    (∀ x ∈ MixedPair546.mixedLabels c, x%13=0) := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,hd',hpossible,hform⟩ := four_pair_support hc hfive hsize
  have hgrid := List.all_eq_true.mp possible_onGrid (a,b,d) hpossible
  simp only [onGrid,decide_eq_true_eq] at hgrid
  rcases hgrid with h | h
  · left
    intro x hx
    have hm := (hform x).mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp_all
  · right
    intro x hx
    have hm := (hform x).mp hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp_all

end ClassicalSchur.Reflection546
