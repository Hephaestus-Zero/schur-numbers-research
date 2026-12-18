/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Threshold162
import Init.Data.List.FinRange
import Init.Data.List.OfFn

/-! A necessary selection test that scans the progression pairs directly. -/

namespace ClassicalSchur.Threshold162

open MixedPairCore Reflection546

abbrev Support := Fin 5 → Nat
abbrev Choice := Fin 5 → Bool

def ValidSupport (D : Support) : Prop :=
  (∀ i j, D i = D j → i = j) ∧ ∀ i, 0 < D i ∧ D i < 273

def CoversMixed (c : Nat → Fin 6) (D : Support) : Prop :=
  ∀ a ∈ labels, Mixed 546 c a → a ∈ List.ofFn D

def endpoint (D : Support) (e : Choice) (j : Fin 5) : Nat :=
  if e j then 546-D j else D j

def Admissible (c : Nat → Fin 6) (D : Support) (e : Choice) : Prop :=
  ∀ j, c (endpoint D e j) ≠ c 546

/-- An unlisted label is read at its lower endpoint. -/
def selectedLabel (D : Support) (e : Choice) (a : Nat) : Nat :=
  if (List.finRange 5).any (fun j => (D j == a) && e j) then 546-a else a

theorem selectedLabel_on {D : Support} (hD : ValidSupport D) (e : Choice) (j : Fin 5) :
    selectedLabel D e (D j) = endpoint D e j := by
  have h : (List.finRange 5).any (fun i => (D i == D j) && e i) = e j := by
    cases hej : e j
    · apply Bool.eq_false_iff.mpr
      intro hm
      obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hm
      obtain ⟨hij,hei⟩ := Bool.and_eq_true_iff.mp hi
      rw [hD.1 i j (beq_iff_eq.mp hij), hej] at hei
      contradiction
    · apply List.any_eq_true.mpr
      exact ⟨j, List.mem_finRange j, by simp [hej]⟩
  simp [selectedLabel, endpoint, h]

theorem selectedLabel_off {D : Support} (e : Choice) {a : Nat} (ha : a ∉ List.ofFn D) :
    selectedLabel D e a = a := by
  have h : (List.finRange 5).any (fun j => (D j == a) && e j) = false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hm
    exact ha (List.mem_ofFn.mpr ⟨i,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hi).1⟩)
  simp [selectedLabel, h]

def requiredSites (D : Support) (e : Choice) (a : Nat) : List Nat :=
  if a ∈ List.ofFn D then [selectedLabel D e a] else [a,546-a]

theorem read_requiredSites {c : Nat → Fin 6} (hcover : CoversMixed c D)
    (e : Choice) {a : Nat} (ha : a ∈ labels) {s : Nat} (hs : s ∈ requiredSites D e a) :
    0 < s ∧ s < 546 ∧ c s = c (selectedLabel D e a) := by
  have hab := mem_labels.mp ha
  by_cases hmem : a ∈ List.ofFn D
  · have he : s = selectedLabel D e a := by
      simpa only [requiredSites,ite_eq_left hmem,List.mem_singleton] using hs
    rw [he]
    unfold selectedLabel
    split <;> omega
  · have hs' : s = a ∨ s = 546-a := by
      simpa only [requiredSites,ite_eq_right hmem,List.mem_cons,List.not_mem_nil,or_false] using hs
    have he : c a = c (546-a) := by
      apply Classical.byContradiction
      intro h
      exact hmem (hcover a ha h)
    rw [selectedLabel_off e hmem]
    rcases hs' with rfl | rfl
    · exact ⟨by omega,by omega,rfl⟩
    · exact ⟨by omega,by omega,he.symm⟩

theorem selectedLabel_available {c : Nat → Fin 6} (hc : Proper 546 c)
    {D : Support} (hD : ValidSupport D) (hcover : CoversMixed c D)
    {e : Choice} (he : Admissible c D e) {a : Nat} (ha : a ∈ labels) :
    Available 546 c a (c (selectedLabel D e a)) := by
  refine ⟨?_,?_⟩
  · by_cases hmem : a ∈ List.ofFn D
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hmem
      rw [selectedLabel_on hD]
      exact he j
    · rw [selectedLabel_off e hmem]
      intro h
      have hab := mem_labels.mp ha
      have hmatch : c a = c (546-a) := by
        apply Classical.byContradiction
        intro h'
        exact hmem (hcover a ha h')
      exact hc a (546-a) (by omega) (by omega) (by omega)
        ⟨hmatch, by rw [show a+(546-a)=546 by omega, ← hmatch, h]⟩
  · unfold selectedLabel
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem containsSum_eq_false_of_mono {c : Nat → Fin 6} (hc : Proper 546 c)
    {S : List Nat} {C : Fin 6}
    (h : ∀ x ∈ S, 0 < x ∧ x ≤ 546 ∧ c x = C) :
    containsSum S = false := by
  apply Bool.eq_false_iff.mpr
  intro hsum
  simp only [containsSum, List.any_eq_true, List.contains_iff_mem] at hsum
  obtain ⟨a,ha,b,hb,hab⟩ := hsum
  obtain ⟨hap,_,hac⟩ := h a ha
  obtain ⟨hbp,_,hbc⟩ := h b hb
  obtain ⟨_,habn,habc⟩ := h (a+b) hab
  exact hc a b hap hbp habn ⟨hac.trans hbc.symm,hbc.trans habc.symm⟩

/-- A repeated label can account for two distinct edge occurrences. -/
def twoOnSupport (D : Support) (a b z : Nat) : Bool :=
  let L := List.ofFn D
  (L.contains a && L.contains b) ||
    ((L.contains a && L.contains z) || (L.contains b && L.contains z))

def sitesOfProgression (D : Support) (e : Choice) (u a b : Nat) : List Nat :=
  requiredSites D e (p u a) ++ requiredSites D e (p u b) ++ requiredSites D e (p u (a+b))

def selectionPasses (k : Nat) (D : Support) (e : Choice) : Bool :=
  slopes.all fun u => (progressionPairs k).any fun (a,b) =>
    twoOnSupport D (p u a) (p u b) (p u (a+b)) &&
      !containsSum (sitesOfProgression D e u a b)

theorem monochromatic_progression_candidate {c : Nat → Fin 6} (hc : Proper 546 c)
    {D : Support} (hD : ValidSupport D) (hcover : CoversMixed c D)
    {e : Choice} (he : Admissible c D e)
    {u a b : Nat} (hu : u ∈ slopes) (hab : (a,b) ∈ progressionPairs 162)
    (h₁ : c (selectedLabel D e (p u a)) = c (selectedLabel D e (p u b)))
    (h₂ : c (selectedLabel D e (p u b)) = c (selectedLabel D e (p u (a+b)))) :
    twoOnSupport D (p u a) (p u b) (p u (a+b)) = true ∧
      containsSum (sitesOfProgression D e u a b) = false := by
  obtain ⟨ha,hle,hk⟩ := mem_progressionPairs.mp hab
  have hb : 0 < b := Nat.lt_of_lt_of_le ha hle
  have ha' := slope_label hu ha (by omega)
  have hb' := slope_label hu hb (by omega)
  have hz' := slope_label hu (by omega) hk
  have pos (i : Nat) (hi : 0 < i) (hi' : i ≤ 162) :
      0 < u*i%546 ∧ u*i%546 < 546 :=
    ⟨slope_residue_pos hu hi hi', Nat.mod_lt _ (by decide)⟩
  have intact (i : Nat) (hi : 0 < i) (hi' : i ≤ 162) (hmiss : p u i ∉ List.ofFn D) :
      c (u*i%546) = c (546-u*i%546) := by
    apply Classical.byContradiction
    intro h
    exact hmiss (hcover _ (slope_label hu hi hi') ((mixed_rep (pos i hi hi').2).mpr h))
  have cleanPair (h :
      (p u a ∉ List.ofFn D ∧ p u b ∉ List.ofFn D) ∨
      (p u a ∉ List.ofFn D ∧ p u (a+b) ∉ List.ofFn D) ∨
      (p u b ∉ List.ofFn D ∧ p u (a+b) ∉ List.ofFn D)) : False := by
    have xa := pos a ha (by omega)
    have xb := pos b hb (by omega)
    have xz := pos (a+b) (by omega) hk
    have va := selectedLabel_available hc hD hcover he ha'
    have vb := selectedLabel_available hc hD hcover he hb'
    have vz := selectedLabel_available hc hD hcover he hz'
    rw [← h₁] at vb
    rw [← h₂, ← h₁] at vz
    apply no_lifted hc xa xb xz pull_triple_residue
      (available_unfold xa.2 va) (available_unfold xb.2 vb) (available_unfold xz.2 vz)
    rcases h with h | h | h
    · exact Or.inl ⟨intact a ha (by omega) h.1, intact b hb (by omega) h.2⟩
    · exact Or.inr (Or.inl ⟨intact a ha (by omega) h.1, intact _ (by omega) hk h.2⟩)
    · exact Or.inr (Or.inr ⟨intact b hb (by omega) h.1, intact _ (by omega) hk h.2⟩)
  constructor
  · simp only [twoOnSupport, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    by_cases haD : p u a ∈ List.ofFn D <;> by_cases hbD : p u b ∈ List.ofFn D <;>
      by_cases hzD : p u (a+b) ∈ List.ofFn D <;> simp_all
  · apply containsSum_eq_false_of_mono hc (C := c (selectedLabel D e (p u a)))
    intro s hs
    simp only [sitesOfProgression, List.mem_append] at hs
    obtain (hs | hs) | hs := hs
    · obtain ⟨hp,hn,hc⟩ := read_requiredSites hcover e ha' hs
      exact ⟨hp,by omega,hc⟩
    · obtain ⟨hp,hn,hc⟩ := read_requiredSites hcover e hb' hs
      exact ⟨hp,by omega,hc.trans h₁.symm⟩
    · obtain ⟨hp,hn,hc⟩ := read_requiredSites hcover e hz' hs
      exact ⟨hp,by omega,hc.trans (h₁.trans h₂).symm⟩

/-- The 162-site test preserves every admissible selection on a support
containing all mixed labels. -/
theorem selectionPasses_of_admissible {c : Nat → Fin 6} (hc : Proper 546 c)
    (hfive : NoFive162) {D : Support} (hD : ValidSupport D) (hcover : CoversMixed c D)
    {e : Choice} (he : Admissible c D e) : selectionPasses 162 D e = true := by
  apply List.all_eq_true.mpr
  intro u hu
  apply List.any_eq_true.mpr
  obtain ⟨a,b,hab,h₁,h₂⟩ := progression_mono (L := c 546)
      (d := fun i => c (selectedLabel D e (p u i))) hfive fun i hi hi' =>
        (selectedLabel_available hc hD hcover he (slope_label hu hi hi')).1
  obtain ⟨hpair,hsum⟩ := monochromatic_progression_candidate hc hD hcover he hu hab h₁ h₂
  exact ⟨(a,b),hab,by simp [hpair,hsum]⟩

end ClassicalSchur.Threshold162
