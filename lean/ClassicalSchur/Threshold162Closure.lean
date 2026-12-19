/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Threshold162Padding
import ClassicalSchur.ObstructionClosure546

/-!
The six-split conclusion conditional on finite graph certificates. The
certificate inputs are cyclic difference colourings and endpoint configurations.
-/

namespace ClassicalSchur.Threshold162

open MixedPairCore
open Reflection546 (containsSum labels mem_labels)
open Multiplier162 (MonoTriangle edgeLabel monoTypes)

def OrderedSupport (D : Support) : Prop :=
  ValidSupport D ∧ D 0 = 182 ∧ StrictMono (fun i : Fin 4 => D i.succ)

/-- A site prescribed by a label participating in a monochromatic triangle
of colour C. Sites from every triangle of that colour are used together. -/
def CoreSite (D : Support) (e : Choice) (d : Nat → Fin 6) (C : Fin 6) (s : Nat) : Prop :=
  ∃ a ∈ labels, s ∈ requiredSites D e a ∧ d a = C ∧
    ∃ x y z : ZMod 546, MonoTriangle (fun x y => d (edgeLabel x y)) x y z ∧
      (a = edgeLabel x y ∨ a = edgeLabel y z ∨ a = edgeLabel x z)

/-- Local conditions under which a difference colouring enters the graph
search. The unused colour gives it a palette of at most five colours. -/
structure FitsGraph (D : Support) (e : Choice) (L : Fin 6) (d : Nat → Fin 6) : Prop where
  avoids : ∀ a ∈ labels, d a ≠ L
  twoOccurrences : ∀ x y z : ZMod 546, MonoTriangle (fun x y => d (edgeLabel x y)) x y z →
    twoOnSupport D (edgeLabel x y) (edgeLabel y z) (edgeLabel x z) = true
  sumFreeCore : ∀ C a b, CoreSite D e d C a → CoreSite D e d C b → ¬ CoreSite D e d C (a+b)

/-- In every sum-free terminal configuration, the old calculation excludes
one allowed selection with all its possible exact 161-site cyclic graphs. -/
def Old161GraphCertificate : Prop :=
  ∀ D : Support, OrderedSupport D → ∀ box ∈ terminalBoxes,
    containsSum (terminalSites D box) = false →
    ∃ e : Choice, BoxAllows box e ∧
      ∀ (L : Fin 6) (d : Nat → Fin 6), FitsGraph D e L d → ¬ CoversSlopes 161 (monoTypes d)

/-- The additional calculation excludes exact type sets that come from the
surviving selections, meet every 162-site list, and miss a 161-site list. -/
def New162GraphCertificate : Prop :=
  ∀ (D : Support) (e : Choice), OrderedSupport D →
    selectionPasses 162 D e = true →
    containsSum (forcedSites D (selectionPasses 162 D) e) = false →
    ∀ (L : Fin 6) (d : Nat → Fin 6), FitsGraph D e L d →
      CoversSlopes 162 (monoTypes d) → ¬ CoversSlopes 161 (monoTypes d) → False

private theorem residue_bounds {x y : ZMod 546} (h : x ≠ y) :
    0 < (y-x).val ∧ (y-x).val < 546 :=
  ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (sub_ne_zero.mpr h.symm)), ZMod.val_lt _⟩

private theorem edge_mem {x y : ZMod 546} (h : x ≠ y) : edgeLabel x y ∈ labels := by
  have := residue_bounds h
  unfold edgeLabel rep
  exact mem_labels.mpr ⟨by omega,by omega⟩

private theorem selectedLabel_choice (D : Support) (e : Choice) (a : Nat) :
    selectedLabel D e a = a ∨ selectedLabel D e a = 546-a := by
  unfold selectedLabel
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem fitsGraph_of_admissible {c : Nat → Fin 6} (hc : Proper 546 c)
    {D : Support} (hD : ValidSupport D) (hcover : CoversMixed c D)
    {e : Choice} (he : Admissible c D e) :
    FitsGraph D e (c 546) (c ∘ selectedLabel D e) := by
  let d := c ∘ selectedLabel D e
  have hv (a : Nat) (ha : a ∈ labels) : Available 546 c a (d a) :=
    selectedLabel_available hc hD hcover he ha
  refine ⟨fun a ha => (hv a ha).1, ?_, ?_⟩
  · intro x y z ht
    have ha := residue_bounds ht.xy_ne
    have hb := residue_bounds ht.yz_ne
    have hz := residue_bounds ht.xz_ne
    have hsum : ((y-x).val+(z-y).val) % 546 = (z-x).val := by
      rw [← ZMod.val_add, show y-x+(z-y) = z-x by abel]
    have availableEdge {v w : ZMod 546} (hvw : v ≠ w) :
        Available 546 c (w-v).val (d (edgeLabel v w)) :=
      available_unfold (residue_bounds hvw).2 (hv _ (edge_mem hvw))
    have va := availableEdge ht.xy_ne
    have vb := availableEdge ht.yz_ne
    have vz := availableEdge ht.xz_ne
    have eq₁ := ht.xy_eq_yz
    have eq₂ := ht.yz_eq_xz
    change d (edgeLabel x y) = d (edgeLabel y z) at eq₁
    change d (edgeLabel y z) = d (edgeLabel x z) at eq₂
    rw [← eq₁] at vb
    rw [← eq₂,← eq₁] at vz
    have intact {v w : ZMod 546} (hvw : v ≠ w) (h : edgeLabel v w ∉ List.ofFn D) :
        c (w-v).val = c (546-(w-v).val) := by
      by_contra hmix
      exact h (hcover _ (edge_mem hvw) ((mixed_rep (residue_bounds hvw).2).mpr hmix))
    have cleanPair (h :
        (edgeLabel x y ∉ List.ofFn D ∧ edgeLabel y z ∉ List.ofFn D) ∨
        (edgeLabel x y ∉ List.ofFn D ∧ edgeLabel x z ∉ List.ofFn D) ∨
        (edgeLabel y z ∉ List.ofFn D ∧ edgeLabel x z ∉ List.ofFn D)) : False := by
      apply no_lifted hc ha hb hz hsum va vb vz
      rcases h with h | h | h
      · exact Or.inl ⟨intact ht.xy_ne h.1,intact ht.yz_ne h.2⟩
      · exact Or.inr (Or.inl ⟨intact ht.xy_ne h.1,intact ht.xz_ne h.2⟩)
      · exact Or.inr (Or.inr ⟨intact ht.yz_ne h.1,intact ht.xz_ne h.2⟩)
    simp only [twoOnSupport, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    by_cases haD : edgeLabel x y ∈ List.ofFn D <;> by_cases hbD : edgeLabel y z ∈ List.ofFn D <;>
      by_cases hzD : edgeLabel x z ∈ List.ofFn D <;> simp_all
  · intro C a b ha hb hab
    have site {s : Nat} (h : CoreSite D e d C s) : 0 < s ∧ s < 546 ∧ c s = C := by
      obtain ⟨v,hv',hs,hC,_⟩ := h
      obtain ⟨hpos,hbound,hcol⟩ := read_requiredSites hcover e hv' hs
      exact ⟨hpos,hbound,hcol.trans hC⟩
    obtain ⟨ha',_,hca⟩ := site ha
    obtain ⟨hb',_,hcb⟩ := site hb
    obtain ⟨_,hab',hcab⟩ := site hab
    exact hc a b ha' hb' (by omega) ⟨hca.trans hcb.symm,hcb.trans hcab.symm⟩

/-- The two graph certificates, together with S(5) ≤ 161, force at least
six mixed complementary pairs in every proper six-colouring through 546. -/
theorem six_le_mixedLabels_of_graph_certificates
    (hfive : NoFive162) (hold : Old161GraphCertificate) (hnew : New162GraphCertificate)
    {c : Nat → Fin 6} (hc : Proper 546 c) : 6 ≤ (MixedPair546.mixedLabels c).length := by
  by_contra hn
  have hsmall : (MixedPair546.mixedLabels c).length ≤ 5 := by omega
  obtain ⟨D,hD,hcover,hfirst,hsorted⟩ := padded_support hc hsmall
  obtain ⟨e,he,hshort⟩ := hold D ⟨hD,hfirst,hsorted⟩ _ (terminalBox_mem _)
    (terminalSites_valid hc hD)
  have he' := (boxAllows_terminalBox hc hD).mp he
  have hbad := hshort _ _ (fitsGraph_of_admissible hc hD hcover he')
  have hchoice (a : Nat) (ha : a ∈ labels) :
      (selectedLabel D e a = a ∨ selectedLabel D e a = 546-a) ∧
        c (selectedLabel D e a) ≠ c 546 :=
    ⟨selectedLabel_choice D e a,(selectedLabel_available hc hD hcover he' ha).1⟩
  obtain ⟨D',e',hD',hcover',hfirst',hsorted',he',htypes,hpass,_,hforced,_⟩ :=
    added_case_of_five_splits hc hfive hsmall hchoice hbad
  apply hnew D' e' ⟨hD',hfirst',hsorted'⟩ hpass hforced (c 546) (c ∘ selectedLabel D' e')
    (fitsGraph_of_admissible hc hD' hcover' he') (monoTypes_cover162 hc hfive hD' hcover' he')
  rwa [htypes]

theorem six_le_obstruction_mixedLabels
    (hfive : NoFive162) (hold : Old161GraphCertificate) (hnew : New162GraphCertificate)
    {c : Nat → Fin 6} (hc : ObstructionClosure546.Proper c) :
    6 ≤ (ObstructionClosure546.mixedLabels c).length :=
  six_le_mixedLabels_of_graph_certificates hfive hold hnew hc

theorem six_le_mixedLabels_of_properWord
    (hfive : NoFive162) (hold : Old161GraphCertificate) (hnew : New162GraphCertificate)
    {w : Fin 546 → Fin 6} (hw : ObstructionClosure546.ProperWord w) :
    6 ≤ (ObstructionClosure546.mixedLabels (ObstructionClosure546.extendWord w)).length :=
  six_le_obstruction_mixedLabels hfive hold hnew ((ObstructionClosure546.proper_extendWord w).mpr hw)

/-- `S(5) ≤ 161` gives this module's `NoFive162`, which has the same body as
`Multiplier162.NoFive162`. -/
theorem noFive162_of_schurNumber_le (h : schurNumber 5 ≤ 161) : NoFive162 :=
  Multiplier162.noFive162_of_schurNumber_le h

theorem schurNumber_le_of_noFive162 (h : NoFive162) : schurNumber 5 ≤ 161 :=
  Multiplier162.schurNumber_le_of_noFive162 h

/-- The two graph certificates, together with `schurNumber 5 ≤ 161`, force
at least six mixed complementary pairs in every proper six-colouring
through 546. -/
theorem six_le_mixedLabels_of_schurNumber
    (hfive : schurNumber 5 ≤ 161) (hold : Old161GraphCertificate)
    (hnew : New162GraphCertificate)
    {c : Nat → Fin 6} (hc : Proper 546 c) : 6 ≤ (MixedPair546.mixedLabels c).length :=
  six_le_mixedLabels_of_graph_certificates (noFive162_of_schurNumber_le hfive) hold hnew hc

end ClassicalSchur.Threshold162
