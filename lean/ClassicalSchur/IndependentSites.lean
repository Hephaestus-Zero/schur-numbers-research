/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# Independent choices of Schur colours

A list at each site specifies a family of colourings. The triple test
characterizes when every member is proper. Singleton lists can certify
removals and can anchor colours, in which case the number of induced
partitions is the product of the list sizes. For a fixed colour, the least
number of reflection blockers is the number forced by singleton lists
at both endpoints.

Source: independent-site research construction.
-/

namespace ClassicalSchur.IndependentSites

open Finset
open scoped BigOperators

variable {k N M : ℕ} {L : ℕ → Finset (Fin k)}

/-- A selection uses an allowed colour at every site of the interval. -/
def Respects (N : ℕ) (L : ℕ → Finset (Fin k)) (f : ℕ → Fin k) : Prop :=
  ∀ i ∈ Icc 1 N, f i ∈ L i

/-- The lists of an in-range Schur triple have empty intersection. -/
def TripleTest (N : ℕ) (L : ℕ → Finset (Fin k)) : Prop :=
  ∀ a b, 0 < a → 0 < b → a + b ≤ N →
    ∀ c ∈ L a, c ∈ L b → c ∉ L (a + b)

/-- The triple test makes every selection proper. -/
theorem TripleTest.proper (h : TripleTest N L) {f : ℕ → Fin k}
    (hf : Respects N L f) : SchurColoring N f := by
  intro a b ha hb hab hsame hout
  have hmem (i : ℕ) (hi : 0 < i) (hin : i ≤ N) : f i ∈ L i :=
    hf i (mem_Icc.mpr ⟨hi, hin⟩)
  apply h a b ha hb hab (f a) (hmem a ha (by omega))
  · rw [hsame]
    exact hmem b hb (by omega)
  · rw [← hout]
    exact hmem (a + b) (by omega) hab

/-- With nonempty lists, a failed triple test supplies a monochromatic
selection. Prescribing one common colour also handles a repeated summand. -/
theorem all_proper_iff (hne : ∀ i ∈ Icc 1 N, (L i).Nonempty) :
    (∀ f, Respects N L f → SchurColoring N f) ↔ TripleTest N L := by
  constructor
  · intro hall a b ha hb hab c hca hcb hcz
    have hpick (i : ℕ) : ∃ d : Fin k, i ∈ Icc 1 N → d ∈ L i := by
      by_cases hi : i ∈ Icc 1 N
      · obtain ⟨d, hd⟩ := hne i hi
        exact ⟨d, fun _ => hd⟩
      · exact ⟨c, fun h => (hi h).elim⟩
    choose g hg using hpick
    let f (i : ℕ) := if i = a ∨ i = b ∨ i = a + b then c else g i
    have hf : Respects N L f := by
      intro i hi
      by_cases he : i = a ∨ i = b ∨ i = a + b
      · simp only [f, ite_eq_left he]
        rcases he with rfl | rfl | rfl
        · exact hca
        · exact hcb
        · exact hcz
      · simpa [f, he] using hg i hi
    exact hall f hf a b ha hb hab (by simp [f]) (by simp [f])
  · exact fun h _ hf => h.proper hf

/-- A triple certifies removal of a colour at one site when every other
distinct site in the triple has that colour as its only choice. -/
def Removable (N : ℕ) (L : ℕ → Finset (Fin k)) (t : ℕ) (c : Fin k) : Prop :=
  ∃ a b, 0 < a ∧ 0 < b ∧ a + b ≤ N ∧
    (t = a ∨ t = b ∨ t = a + b) ∧
    ∀ i, (i = a ∨ i = b ∨ i = a + b) → i ≠ t → L i = {c}

/-- A proper selection cannot use a colour at a site where the lists certify
its removal. Both summands may be the same site. -/
theorem Removable.ne (h : Removable N L t c) {f : ℕ → Fin k}
    (hf : Respects N L f) (hp : SchurColoring N f) : f t ≠ c := by
  obtain ⟨a, b, ha, hb, hab, _, hfixed⟩ := h
  intro htc
  have hcolour (i : ℕ) (hi : i ∈ Icc 1 N) (hs : i = a ∨ i = b ∨ i = a + b) :
      f i = c := by
    by_cases hit : i = t
    · simpa only [hit] using htc
    · simpa only [hfixed i hs hit, mem_singleton] using hf i hi
  have hca := hcolour a (mem_Icc.mpr ⟨ha, by omega⟩) (Or.inl rfl)
  have hcb := hcolour b (mem_Icc.mpr ⟨hb, by omega⟩) (Or.inr (Or.inl rfl))
  have hcz := hcolour (a + b) (mem_Icc.mpr ⟨by omega, hab⟩) (Or.inr (Or.inr rfl))
  exact hp a b ha hb hab (hca.trans hcb.symm) (hcz.trans hca.symm)

/-- Remove all the listed colours from their corresponding sites. -/
def prune (L D : ℕ → Finset (Fin k)) (t : ℕ) : Finset (Fin k) :=
  L t \ D t

/-- Simultaneous certified removals preserve precisely the proper selections.
Each certificate is checked against the original lists. -/
theorem proper_respects_prune_iff {D : ℕ → Finset (Fin k)} {f : ℕ → Fin k}
    (hsound : ∀ t ∈ Icc 1 N, ∀ c ∈ D t, Removable N L t c) :
    (Respects N (prune L D) f ∧ SchurColoring N f) ↔
      (Respects N L f ∧ SchurColoring N f) := by
  constructor
  · rintro ⟨hf, hp⟩
    exact ⟨fun t ht => (mem_sdiff.mp (hf t ht)).1, hp⟩
  · rintro ⟨hf, hp⟩
    refine ⟨fun t ht => mem_sdiff.mpr ⟨hf t ht, ?_⟩, hp⟩
    intro hmem
    exact (hsound t ht (f t) hmem).ne hf hp rfl

/-- When the reduced lists pass the triple test, they describe exactly
the original proper selections. -/
theorem respects_prune_iff_of_tripleTest {D : ℕ → Finset (Fin k)} {f : ℕ → Fin k}
    (hsound : ∀ t ∈ Icc 1 N, ∀ c ∈ D t, Removable N L t c)
    (h : TripleTest N (prune L D)) :
    Respects N (prune L D) f ↔ Respects N L f ∧ SchurColoring N f := by
  refine ⟨fun hf => (proper_respects_prune_iff hsound).mp ⟨hf, h.proper hf⟩, ?_⟩
  intro hf
  exact ((proper_respects_prune_iff hsound).mpr hf).1

/-- Finite selections on the interval, with no colour data outside it. -/
def selections (N : ℕ) (L : ℕ → Finset (Fin k)) :
    Finset ((Icc 1 N : Finset ℕ) → Fin k) :=
  Fintype.piFinset fun i => L i

/-- Each partition is represented by its relation of having the same colour. -/
def partition (f : (Icc 1 N : Finset ℕ) → Fin k) :
    Set ((Icc 1 N : Finset ℕ) × (Icc 1 N : Finset ℕ)) :=
  {p | f p.1 = f p.2}

/-- Every colour has a site whose list consists only of that colour. -/
def Anchored (N : ℕ) (L : ℕ → Finset (Fin k)) : Prop :=
  ∀ c, ∃ i ∈ Icc 1 N, L i = {c}

/-- Singleton anchors allow the selection to be recovered from its partition. -/
theorem Anchored.partition_injOn (h : Anchored N L) :
    Set.InjOn (partition (N := N) (k := k)) (selections N L : Set _) := by
  intro f hf g hg he
  funext i
  obtain ⟨j, hj, hlist⟩ := h (f i)
  let a : (Icc 1 N : Finset ℕ) := ⟨j, hj⟩
  have anchor (w : (Icc 1 N : Finset ℕ) → Fin k) (hw : w ∈ selections N L) :
      w a = f i := by
    have hm := Fintype.mem_piFinset.mp hw a
    change w a ∈ L j at hm
    rwa [hlist, mem_singleton] at hm
  have hp : (i, a) ∈ partition f := (anchor f hf).symm
  rw [he] at hp
  have hsame : g i = g a := hp
  exact (hsame.trans (anchor g hg)).symm

/-- The set of distinct partitions obtained by making independent choices. -/
noncomputable def partitions (N : ℕ) (L : ℕ → Finset (Fin k)) :
    Finset (Set ((Icc 1 N : Finset ℕ) × (Icc 1 N : Finset ℕ))) := by
  classical
  exact (selections N L).image partition

/-- Every partition in the family comes from a proper selection when
the lists pass the triple test. -/
theorem TripleTest.proper_of_mem_partitions (h : TripleTest N L)
    (fallback : Fin k) {p : Set ((Icc 1 N : Finset ℕ) × (Icc 1 N : Finset ℕ))}
    (hp : p ∈ partitions N L) :
    ∃ f : ℕ → Fin k, Respects N L f ∧ SchurColoring N f ∧
      partition (fun i => f i.val) = p := by
  classical
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hp
  let f (i : ℕ) : Fin k := if hi : i ∈ Icc 1 N then w ⟨i, hi⟩ else fallback
  have hf : Respects N L f := by
    intro i hi
    simpa only [f, dite_eq_left hi] using Fintype.mem_piFinset.mp hw ⟨i, hi⟩
  refine ⟨f, hf, h.proper hf, congrArg partition ?_⟩
  funext i
  simp only [f, dite_eq_left i.property]

/-- Under singleton anchors, distinct partitions are counted by the product
of the list sizes. -/
theorem Anchored.card_partitions (h : Anchored N L) :
    (partitions N L).card = ∏ i ∈ Icc 1 N, (L i).card := by
  classical
  rw [partitions, card_image_of_injOn h.partition_injOn, selections, Fintype.card_piFinset]
  rw [← attach_eq_univ]
  exact prod_attach _ fun i => (L i).card

/-- The forced blockers indexed by the chosen smaller endpoints. -/
def forcedBlockers (M : ℕ) (P : Finset ℕ) (L : ℕ → Finset (Fin k)) (c : Fin k) :
    Finset ℕ :=
  P.filter fun i => L i = {c} ∧ L (M - i) = {c}

/-- The actual blockers indexed by the chosen smaller endpoints. -/
def blockers (M : ℕ) (P : Finset ℕ) (f : ℕ → Fin k) (c : Fin k) : Finset ℕ :=
  P.filter fun i => f i = c ∧ f (M - i) = c

private theorem endpoint_mem {P : Finset ℕ} (hP : P ⊆ Icc 1 (M / 2))
    {i : ℕ} (hi : i ∈ P) : i ∈ Icc 1 (M - 1) ∧ M - i ∈ Icc 1 (M - 1) := by
  obtain ⟨hi₁, hi₂⟩ := mem_Icc.mp (hP hi)
  simp only [mem_Icc]
  omega

/-- Forced blockers remain blockers in every selection, including the midpoint. -/
theorem forcedBlockers_subset {P : Finset ℕ} (hP : P ⊆ Icc 1 (M / 2))
    {f : ℕ → Fin k} (hf : Respects (M - 1) L f) (c : Fin k) :
    forcedBlockers M P L c ⊆ blockers M P f c := by
  intro i hi
  obtain ⟨hi, ha, hb⟩ := mem_filter.mp hi
  obtain ⟨hleft, hright⟩ := endpoint_mem hP hi
  have hl := hf i hleft
  have hr := hf (M - i) hright
  rw [ha, mem_singleton] at hl
  rw [hb, mem_singleton] at hr
  exact mem_filter.mpr ⟨hi, hl, hr⟩

/-- The full set of reflection pairs gives the corresponding bound for
the ordinary blocker count. -/
theorem forcedBlockers_card_le_blockerCount {f : ℕ → Fin k}
    (hf : Respects (M - 1) L f) (c : Fin k) :
    (forcedBlockers M (Icc 1 (M / 2)) L c).card ≤ blockerCount f M c :=
  card_le_card (forcedBlockers_subset Subset.rfl hf c)

/-- Choosing a colour other than `c` wherever possible attains the lower bound
simultaneously on every subset of reflection pairs. -/
theorem exists_exact_blockers
    (hne : ∀ i ∈ Icc 1 (M - 1), (L i).Nonempty) (c : Fin k) :
    ∃ f, Respects (M - 1) L f ∧
      ∀ P ⊆ Icc 1 (M / 2), blockers M P f c = forcedBlockers M P L c := by
  classical
  have hpick (i : ℕ) :
      ∃ d : Fin k, i ∈ Icc 1 (M - 1) → d ∈ L i ∧ (d = c ↔ L i = {c}) := by
    by_cases hi : i ∈ Icc 1 (M - 1)
    · by_cases h : ∃ d ∈ L i, d ≠ c
      · obtain ⟨d, hd, hdc⟩ := h
        refine ⟨d, fun _ => ⟨hd, iff_of_false hdc ?_⟩⟩
        intro he
        exact hdc (mem_singleton.mp (he ▸ hd))
      · have hall (d : Fin k) (hd : d ∈ L i) : d = c := by
          by_contra hdc
          exact h ⟨d, hd, hdc⟩
        obtain ⟨d, hd⟩ := hne i hi
        have hc : c ∈ L i := hall d hd ▸ hd
        have he : L i = {c} := by
          ext x
          simp only [mem_singleton]
          exact ⟨hall x, fun e => e ▸ hc⟩
        exact ⟨c, fun _ => ⟨hc, iff_of_true rfl he⟩⟩
    · exact ⟨c, fun h => (hi h).elim⟩
  choose f hf using hpick
  refine ⟨f, fun i hi => (hf i hi).1, ?_⟩
  intro P hP
  apply Subset.antisymm _ (forcedBlockers_subset hP (fun i hi => (hf i hi).1) c)
  intro i hi
  obtain ⟨hi, ha, hb⟩ := mem_filter.mp hi
  obtain ⟨hleft, hright⟩ := endpoint_mem hP hi
  exact mem_filter.mpr ⟨hi, (hf i hleft).2.mp ha, (hf (M - i) hright).2.mp hb⟩

/-- A proper selection can attain the minimum number of blockers in the
specified colour, even when every reflection pair is included. -/
theorem exists_proper_min_blockerCount
    (hne : ∀ i ∈ Icc 1 (M - 1), (L i).Nonempty) (h : TripleTest (M - 1) L) (c : Fin k) :
    ∃ f, Respects (M - 1) L f ∧ SchurColoring (M - 1) f ∧
      blockerCount f M c = (forcedBlockers M (Icc 1 (M / 2)) L c).card := by
  obtain ⟨f, hf, he⟩ := exists_exact_blockers hne c
  exact ⟨f, hf, h.proper hf, congrArg Finset.card (he _ Subset.rfl)⟩

end ClassicalSchur.IndependentSites
