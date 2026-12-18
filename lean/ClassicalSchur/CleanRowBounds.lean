import Mathlib

/-!
Finite clean-set bounds for tasks 8 and 9 of
`docs/classical-schur-s6/universal-obstruction.md` in the main Schur numbers
repository. The proofs take the relevant two-part decomposition as a hypothesis.
-/

namespace ClassicalSchur.CleanRowBounds

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- A set is clean when it contains no member of the forbidden family. -/
def Clean (forbidden : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ T ∈ forbidden, ¬ T ⊆ A

/-- The maximum clean-subset size of `A` is at most `j`. -/
def CleanBound (forbidden : Finset (Finset α)) (A : Finset α) (j : ℕ) : Prop :=
  ∀ C ⊆ A, Clean forbidden C → C.card ≤ j

omit [DecidableEq α] in
theorem Clean.mono {forbidden : Finset (Finset α)} {A C : Finset α}
    (h : Clean forbidden A) (hCA : C ⊆ A) : Clean forbidden C :=
  fun T hT hTC => h T hT (hTC.trans hCA)

omit [DecidableEq α] in
theorem CleanBound.mono {forbidden : Finset (Finset α)} {A C : Finset α} {j : ℕ}
    (h : CleanBound forbidden A j) (hCA : C ⊆ A) : CleanBound forbidden C j :=
  fun D hDC => h D (hDC.trans hCA)

/-- The other vertices of some forbidden edge containing `x` lie in `C`. -/
def Blocks (forbidden : Finset (Finset α)) (C : Finset α) (x : α) : Prop :=
  ∃ T ∈ forbidden, x ∈ T ∧ T.erase x ⊆ C

theorem blocks_iff_pair {forbidden : Finset (Finset α)}
    (htriples : ∀ T ∈ forbidden, T.card = 3) {C : Finset α} {x : α} :
    Blocks forbidden C x ↔ ∃ P ⊆ C, P.card = 2 ∧ x ∉ P ∧ insert x P ∈ forbidden := by
  constructor
  · rintro ⟨T, hT, hxT, hsubset⟩
    refine ⟨T.erase x, hsubset, ?_, Finset.notMem_erase x T, ?_⟩
    · rw [Finset.card_erase_of_mem hxT, htriples T hT]
    · rwa [Finset.insert_erase hxT]
  · rintro ⟨P, hP, _, hxP, hforbidden⟩
    refine ⟨insert x P, hforbidden, Finset.mem_insert_self x P, ?_⟩
    rwa [Finset.erase_insert hxP]

private theorem clean_insert_iff {forbidden : Finset (Finset α)} {C : Finset α}
    (hC : Clean forbidden C) (x : α) :
    Clean forbidden (insert x C) ↔ ¬ Blocks forbidden C x := by
  constructor
  · rintro h ⟨T, hT, hxT, hTC⟩
    apply h T hT
    rw [← Finset.insert_erase hxT]
    exact Finset.insert_subset_insert x hTC
  · intro h T hT hsub
    apply h
    have hxT : x ∈ T := by
      by_contra hxT
      apply hC T hT
      intro y hy
      exact (Finset.mem_insert.mp (hsub hy)).resolve_left
        (fun hyx => hxT (hyx ▸ hy))
    refine ⟨T, hT, hxT, ?_⟩
    intro y hy
    obtain ⟨hne, hyT⟩ := Finset.mem_erase.mp hy
    exact (Finset.mem_insert.mp (hsub hyT)).resolve_left hne

/-- Intersection of the blocking sets over all clean `j`-subsets. -/
def Allowed (forbidden : Finset (Finset α)) (A : Finset α) (j : ℕ) : Set α :=
  {x | ∀ C ⊆ A, C.card = j → Clean forbidden C → Blocks forbidden C x}

/-- The search may add an outside site precisely when every clean subset of
size `j` blocks it. -/
theorem cleanBound_insert_iff {forbidden : Finset (Finset α)} {A : Finset α} {j : ℕ}
    (hA : CleanBound forbidden A j) {x : α} (hx : x ∉ A) :
    CleanBound forbidden (insert x A) j ↔ x ∈ Allowed forbidden A j := by
  classical
  constructor
  · intro h C hCA hcard hC
    by_contra hblock
    have hc := h (insert x C) (Finset.insert_subset_insert x hCA)
      ((clean_insert_iff hC x).mpr hblock)
    rw [Finset.card_insert_of_notMem (fun hxC => hx (hCA hxC)), hcard] at hc
    omega
  · intro h D hDA hD
    by_contra! hcard
    obtain ⟨E, hED, hEcard⟩ := Finset.exists_subset_card_eq (show j + 1 ≤ D.card by omega)
    have hE := hD.mono hED
    have hEA := hED.trans hDA
    have hxE : x ∈ E := by
      by_contra hxE
      have hsub : E ⊆ A := fun y hy => (Finset.mem_insert.mp (hEA hy)).resolve_left
        (fun hyx => hxE (hyx ▸ hy))
      have := hA E hsub hE
      omega
    have herase : E.erase x ⊆ A := by
      intro y hy
      obtain ⟨hne, hyE⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hEA hyE)).resolve_left hne
    have heraseCard : (E.erase x).card = j := by
      rw [Finset.card_erase_of_mem hxE, hEcard]
      omega
    have hClean := hE.mono (Finset.erase_subset x E)
    have hblock := h (E.erase x) herase heraseCard hClean
    have hinsert : Clean forbidden (insert x (E.erase x)) := by
      simpa only [Finset.insert_erase hxE] using hE
    exact (clean_insert_iff hClean x).mp hinsert hblock

theorem allowed_anti {forbidden : Finset (Finset α)} {A B : Finset α} {j : ℕ}
    (hAB : A ⊆ B) : Allowed forbidden B j ⊆ Allowed forbidden A j :=
  fun _ hx C hCA => hx C (hCA.trans hAB)

/-- Every viable completion uses only allowed sites outside the selected set. -/
theorem mem_allowed_of_cleanBound_completion {forbidden : Finset (Finset α)}
    {A B : Finset α} {j : ℕ} (hAB : A ⊆ B) (hB : CleanBound forbidden B j)
    {x : α} (hxA : x ∉ A) (hxB : x ∈ B) : x ∈ Allowed forbidden A j :=
  (cleanBound_insert_iff (hB.mono hAB) hxA).mp (hB.mono (Finset.insert_subset hxB hAB))

/-- After filtering the optional sites by the intersection rule, their count
bounds the size of every surviving completion. -/
theorem completion_card_le {forbidden : Finset (Finset α)} {A B F : Finset α}
    {j : ℕ} (hAB : A ⊆ B) (hBF : B ⊆ A ∪ F) (hB : CleanBound forbidden B j)
    [DecidablePred (· ∈ Allowed forbidden A j)] :
    B.card ≤ A.card + (F.filter (· ∈ Allowed forbidden A j)).card := by
  have hsub : B ⊆ A ∪ F.filter (· ∈ Allowed forbidden A j) := by
    intro x hx
    by_cases hA : x ∈ A
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_union.mp (hBF hx)).resolve_left hA,
          mem_allowed_of_cleanBound_completion hAB hB hA hx⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- A part of an enumerated partition that is entirely contained in `A`. -/
def fullColumns (indices : Finset β) (column : β → Finset α) (A : Finset α) : Finset β :=
  indices.filter fun i => column i ⊆ A

theorem fullColumns_erase {indices : Finset β} {column : β → Finset α}
    (hdisjoint : (↑indices : Set β).PairwiseDisjoint column) {A : Finset α}
    {i : β} (hi : i ∈ fullColumns indices column A) {x : α} (hx : x ∈ column i) :
    fullColumns indices column (A.erase x) = (fullColumns indices column A).erase i := by
  have hiIndices := (Finset.mem_filter.mp hi).1
  ext q
  simp only [fullColumns, Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hsub⟩
    refine ⟨?_, hq, hsub.trans (Finset.erase_subset x A)⟩
    rintro rfl
    exact Finset.notMem_erase x A (hsub hx)
  · rintro ⟨hne, hq, hsub⟩
    refine ⟨hq, ?_⟩
    intro y hy
    apply Finset.mem_erase.mpr
    refine ⟨?_, hsub hy⟩
    rintro rfl
    exact Finset.disjoint_left.mp (hdisjoint hq hiIndices hne) hy hx

/-- Delete one site from each excess full column until at most `k` remain. -/
theorem exists_trimmed_set {indices : Finset β} {column : β → Finset α}
    (hne : ∀ i ∈ indices, (column i).Nonempty)
    (hdisjoint : (↑indices : Set β).PairwiseDisjoint column)
    (A : Finset α) (k : ℕ) :
    ∃ B ⊆ A, (fullColumns indices column B).card ≤ k ∧
      B.card = A.card - ((fullColumns indices column A).card - k) := by
  by_cases hle : (fullColumns indices column A).card ≤ k
  · exact ⟨A, Finset.Subset.rfl, hle, by simp [Nat.sub_eq_zero_of_le hle]⟩
  · have hpos : 0 < (fullColumns indices column A).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    obtain ⟨x, hx⟩ := hne i (Finset.mem_filter.mp hi).1
    have hxA : x ∈ A := (Finset.mem_filter.mp hi).2 hx
    have hcard : (fullColumns indices column (A.erase x)).card =
        (fullColumns indices column A).card - 1 := by
      rw [fullColumns_erase hdisjoint hi hx, Finset.card_erase_of_mem hi]
    obtain ⟨B, hBA, hBfull, hBcard⟩ := exists_trimmed_set hne hdisjoint (A.erase x) k
    refine ⟨B, hBA.trans (Finset.erase_subset x A), hBfull, ?_⟩
    rw [hBcard, hcard, Finset.card_erase_of_mem hxA]
    omega
termination_by (fullColumns indices column A).card
decreasing_by omega

/-- A two-part decomposition hypothesis forces extra full columns in any row
whose size exceeds twice its clean-subset bound. -/
theorem fullColumn_lower_bound {forbidden : Finset (Finset α)}
    {indices : Finset β} {column : β → Finset α}
    (hne : ∀ i ∈ indices, (column i).Nonempty)
    (hdisjoint : (↑indices : Set β).PairwiseDisjoint column) {k : ℕ}
    (hparts : ∀ B : Finset α, (fullColumns indices column B).card ≤ k →
      ∃ P Q : Finset α, P ∪ Q = B ∧ Clean forbidden P ∧ Clean forbidden Q)
    {A : Finset α} {j : ℕ} (hA : CleanBound forbidden A j) (hsize : 2 * j < A.card) :
    A.card - 2 * j + k ≤ (fullColumns indices column A).card := by
  obtain ⟨B, hBA, hBfull, hBcard⟩ := exists_trimmed_set hne hdisjoint A k
  obtain ⟨P, Q, hunion, hP, hQ⟩ := hparts B hBfull
  have hp := hA P ((hunion ▸ Finset.subset_union_left).trans hBA) hP
  have hq := hA Q ((hunion ▸ Finset.subset_union_right).trans hBA) hQ
  have hBsize : B.card ≤ 2 * j := by
    rw [← hunion]
    exact (Finset.card_union_le P Q).trans (by omega)
  omega


omit [DecidableEq α] in
theorem Clean.map {forbidden : Finset (Finset α)} {C : Finset α} (hC : Clean forbidden C)
    (e : α ≃ α) (hpres : ∀ T, T ∈ forbidden ↔ T.map e.toEmbedding ∈ forbidden) :
    Clean forbidden (C.map e.toEmbedding) := by
  intro T hT hsub
  have hforbidden : T.map e.symm.toEmbedding ∈ forbidden := by
    apply (hpres _).mpr
    simpa [Finset.map_map] using hT
  exact hC _ hforbidden ((Finset.map_symm_subset (f := e)).mpr hsub)

omit [DecidableEq α] in
/-- A rotation representative may be used for every clean bound if it
preserves membership in the forbidden family. -/
theorem cleanBound_map {forbidden : Finset (Finset α)} (e : α ≃ α)
    (hpres : ∀ T, T ∈ forbidden ↔ T.map e.toEmbedding ∈ forbidden)
    {A : Finset α} {j : ℕ} (hA : CleanBound forbidden A j) :
    CleanBound forbidden (A.map e.toEmbedding) j := by
  intro C hC hclean
  have hsubset : C.map e.symm.toEmbedding ⊆ A := by
    simpa using (Finset.subset_map_symm (f := e.symm)).mp hC
  have hpres' : ∀ T, T ∈ forbidden ↔ T.map e.symm.toEmbedding ∈ forbidden := by
    intro T
    simpa [Finset.map_map] using (hpres (T.map e.symm.toEmbedding)).symm
  simpa using hA _ hsubset (hclean.map e.symm hpres')

section Cyclic

private def fibre {n m : ℕ} [NeZero n] [NeZero m] (q : ZMod n →+* ZMod m)
    (a : ZMod m) : Finset (ZMod n) :=
  Finset.univ.filter fun x => q x = a

private theorem fibre_map_addRight {n m : ℕ} [NeZero n] [NeZero m] (q : ZMod n →+* ZMod m)
    (a : ZMod m) (t : ZMod n) :
    (fibre q a).map (Equiv.addRight t).toEmbedding = fibre q (a + q t) := by
  ext y
  simp only [fibre, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.coe_addRight,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simp [hx]
  · intro hy
    exact ⟨y - t, by simp [map_sub, hy], by simp⟩

/-- The column of a site in the 42-cycle is its residue modulo 14. -/
def columnResidue42 : ZMod 42 →+* ZMod 14 :=
  ZMod.castHom (by decide : 14 ∣ 42) (ZMod 14)

/-- The fibre with a fixed residue modulo 14. -/
def rowColumn42 (a : ZMod 14) : Finset (ZMod 42) :=
  fibre columnResidue42 a

theorem rowColumn42_zero : rowColumn42 0 = {0, 14, 28} := by decide

theorem rowColumn42_nonempty (a : ZMod 14) : (rowColumn42 a).Nonempty := by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (by decide : 14 ∣ 42) a
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

theorem rowColumn42_pairwiseDisjoint :
    ((↑(Finset.univ : Finset (ZMod 14))) : Set (ZMod 14)).PairwiseDisjoint rowColumn42 := by
  intro a _ b _ hne
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  exact hne ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)

theorem fullColumns42_map_addRight (A : Finset (ZMod 42)) (t : ZMod 42) :
    fullColumns Finset.univ rowColumn42 (A.map (Equiv.addRight t).toEmbedding) =
      (fullColumns Finset.univ rowColumn42 A).map (Equiv.addRight (columnResidue42 t)).toEmbedding := by
  ext a
  simp only [fullColumns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.toEmbedding_apply, Equiv.coe_addRight]
  constructor
  · intro ha
    refine ⟨a - columnResidue42 t, ?_, by simp⟩
    apply (Finset.map_subset_map (f := (Equiv.addRight t).toEmbedding)).mp
    rwa [rowColumn42, fibre_map_addRight, sub_add_cancel, ← rowColumn42]
  · rintro ⟨b, hb, rfl⟩
    rw [rowColumn42, ← fibre_map_addRight, ← rowColumn42]
    exact Finset.map_subset_map.mpr hb

/-- The parity counts can be compared by their minimum since a rotation can
exchange the two fibres. -/
def smallerParityCount42 (A : Finset (ZMod 42)) : ℕ :=
  let q := ZMod.castHom (by decide : 2 ∣ 42) (ZMod 2)
  min (A ∩ fibre q 0).card (A ∩ fibre q 1).card

theorem smallerParityCount42_map_addRight (A : Finset (ZMod 42)) (t : ZMod 42) :
    smallerParityCount42 (A.map (Equiv.addRight t).toEmbedding) = smallerParityCount42 A := by
  let q := ZMod.castHom (by decide : 2 ∣ 42) (ZMod 2)
  have hcards (a : ZMod 2) :
      (A.map (Equiv.addRight t).toEmbedding ∩ fibre q (a + q t)).card =
        (A ∩ fibre q a).card := by
    rw [← fibre_map_addRight, ← Finset.map_inter, Finset.card_map]
  change min (A.map _ ∩ fibre q 0).card (A.map _ ∩ fibre q 1).card = _
  have hq : q t = 0 ∨ q t = 1 := by
    have hlt := (q t).val_lt
    have hval : (q t).val = 0 ∨ (q t).val = 1 := by omega
    have hone : (1 : ZMod 2).val = 1 := by decide
    simpa only [← (ZMod.val_zero : (0 : ZMod 2).val = 0), ← hone,
      (ZMod.val_injective 2).eq_iff] using hval
  rcases hq with hzero | hone
  · simpa [smallerParityCount42, hzero] using congrArg₂ min (hcards 0) (hcards 1)
  · have hsum : (1 : ZMod 2) + 1 = 0 := by decide
    simpa [smallerParityCount42, hone, hsum, min_comm] using
      congrArg₂ min (hcards 1) (hcards 0)

/-- A row above twice its clean bound can be rotated to contain the origin
column, with its size, clean bound, full-column count and smaller parity count
preserved. The two-part and rotation hypotheses are signature-specific. -/
theorem anchor_row42 {forbidden : Finset (Finset (ZMod 42))} {k : ℕ}
    (hparts : ∀ B : Finset (ZMod 42), (fullColumns Finset.univ rowColumn42 B).card ≤ k →
      ∃ P Q : Finset (ZMod 42), P ∪ Q = B ∧ Clean forbidden P ∧ Clean forbidden Q)
    (hrotate : ∀ t : ZMod 42, ∀ T, T ∈ forbidden ↔
      T.map (Equiv.addRight t).toEmbedding ∈ forbidden)
    {A : Finset (ZMod 42)} {j : ℕ} (hA : CleanBound forbidden A j) (hsize : 2 * j < A.card) :
    ∃ t : ZMod 42, let B := A.map (Equiv.addRight t).toEmbedding
      rowColumn42 0 ⊆ B ∧ B.card = A.card ∧ CleanBound forbidden B j ∧
        (fullColumns Finset.univ rowColumn42 B).card =
          (fullColumns Finset.univ rowColumn42 A).card ∧
        smallerParityCount42 B = smallerParityCount42 A := by
  have hlower := fullColumn_lower_bound (fun a _ => rowColumn42_nonempty a)
    rowColumn42_pairwiseDisjoint hparts hA hsize
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (fullColumns Finset.univ rowColumn42 A).card by
    omega)
  obtain ⟨t, ht⟩ := ZMod.castHom_surjective (by decide : 14 ∣ 42) (-a)
  change columnResidue42 t = -a at ht
  refine ⟨t, ?_, Finset.card_map _, cleanBound_map _ (hrotate t) hA, ?_,
    smallerParityCount42_map_addRight A t⟩
  · have hzero : a + columnResidue42 t = 0 := by simp [ht]
    rw [← hzero, rowColumn42, ← fibre_map_addRight, ← rowColumn42]
    exact Finset.map_subset_map.mpr (Finset.mem_filter.mp ha).2
  · rw [fullColumns42_map_addRight, Finset.card_map]

/-- A row suitable for the rotation check omits at most one site per column. -/
def Saturated42 (A : Finset (ZMod 42)) : Prop :=
  ∀ a, (rowColumn42 a \ A).card ≤ 1

/-- Any row with at most `k` full columns is contained in a saturated row
with exactly `k` full columns. -/
theorem exists_saturated42 {A : Finset (ZMod 42)} {k : ℕ} (hk : k ≤ 14)
    (hA : (fullColumns Finset.univ rowColumn42 A).card ≤ k) :
    ∃ B ⊇ A, (fullColumns Finset.univ rowColumn42 B).card = k ∧ Saturated42 B := by
  classical
  obtain ⟨I, hAI, _, hIcard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ _) hA
    (show k ≤ (Finset.univ : Finset (ZMod 14)).card by simpa using hk)
  let J : Finset (ZMod 14) := Finset.univ \ I
  have hmissing (a : ZMod 14) : ∃ x : ZMod 42, a ∈ J → x ∈ rowColumn42 a ∧ x ∉ A := by
    by_cases ha : a ∈ J
    · have hn := (Finset.mem_sdiff.mp ha).2
      have hsub : ¬ rowColumn42 a ⊆ A :=
        fun h => hn (hAI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      obtain ⟨x, hxc, hxA⟩ := Finset.not_subset.mp hsub
      exact ⟨x, fun _ => ⟨hxc, hxA⟩⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose omitSite homit using hmissing
  let omitted := J.image omitSite
  let B := Finset.univ \ omitted
  have hcode (a : ZMod 14) (ha : a ∈ J) : columnResidue42 (omitSite a) = a :=
    (Finset.mem_filter.mp (homit a ha).1).2
  have hAB : A ⊆ B := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro hxo
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxo
    exact (homit a ha).2 hx
  have hfull : fullColumns Finset.univ rowColumn42 B = I := by
    ext a
    simp only [fullColumns, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      by_contra hn
      have haJ : a ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩
      exact (Finset.mem_sdiff.mp (ha (homit a haJ).1)).2 (Finset.mem_image_of_mem _ haJ)
    · intro ha x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro hxo
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxo
      exact (Finset.mem_sdiff.mp hb).2 ((hcode b hb).symm.trans (Finset.mem_filter.mp hx).2 ▸ ha)
  refine ⟨B, hAB, hfull ▸ hIcard, ?_⟩
  intro a
  have hsingle : rowColumn42 a \ B ⊆ {omitSite a} := by
    intro x hx
    obtain ⟨hxc, hxn⟩ := Finset.mem_sdiff.mp hx
    have hxo : x ∈ omitted := by simpa [B] using hxn
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxo
    have hba := (hcode b hb).symm.trans (Finset.mem_filter.mp hxc).2
    simp [hba]
  exact (Finset.card_le_card hsingle).trans (by simp)

private theorem saturated42_map {A : Finset (ZMod 42)} (hA : Saturated42 A) (t : ZMod 42) :
    Saturated42 (A.map (Equiv.addRight t).toEmbedding) := by
  intro a
  have hcol : rowColumn42 a =
      (rowColumn42 (a - columnResidue42 t)).map (Equiv.addRight t).toEmbedding := by
    change fibre columnResidue42 a =
      (fibre columnResidue42 (a - columnResidue42 t)).map (Equiv.addRight t).toEmbedding
    rw [fibre_map_addRight, sub_add_cancel]
  rw [hcol, ← Finset.map_sdiff, Finset.card_map]
  exact hA _

/-- Checking saturated minimum-rank rotation representatives suffices to
supply the two-part hypothesis for every row with at most `k` full columns. -/
theorem two_parts_of_saturated_rotation_representatives
    {forbidden : Finset (Finset (ZMod 42))} {k : ℕ} (hk : k ≤ 14)
    (rank : Finset (ZMod 42) → ℕ)
    (hrotate : ∀ t : ZMod 42, ∀ T, T ∈ forbidden ↔
      T.map (Equiv.addRight t).toEmbedding ∈ forbidden)
    (hcheck : ∀ B : Finset (ZMod 42), (fullColumns Finset.univ rowColumn42 B).card = k →
      Saturated42 B → (∀ t : ZMod 42, rank B ≤ rank (B.map (Equiv.addRight t).toEmbedding)) →
      ∃ P Q : Finset (ZMod 42), P ∪ Q = B ∧ Clean forbidden P ∧ Clean forbidden Q)
    (A : Finset (ZMod 42)) (hA : (fullColumns Finset.univ rowColumn42 A).card ≤ k) :
    ∃ P Q : Finset (ZMod 42), P ∪ Q = A ∧ Clean forbidden P ∧ Clean forbidden Q := by
  obtain ⟨B, hAB, hBfull, hBsat⟩ := exists_saturated42 hk hA
  let rotate (t : ZMod 42) := B.map (Equiv.addRight t).toEmbedding
  obtain ⟨t, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun t => rank (rotate t))
    Finset.univ_nonempty
  have hrank (u : ZMod 42) :
      rank (rotate t) ≤ rank ((rotate t).map (Equiv.addRight u).toEmbedding) := by
    have hcomp : (rotate t).map (Equiv.addRight u).toEmbedding = rotate (t + u) := by
      change (B.map _).map _ = B.map (Equiv.addRight (t + u)).toEmbedding
      rw [Finset.map_map]
      congr 1
      ext x
      exact add_assoc x t u
    rw [hcomp]
    exact hmin _ (Finset.mem_univ _)
  have hfull : (fullColumns Finset.univ rowColumn42 (rotate t)).card = k := by
    change (fullColumns Finset.univ rowColumn42 (B.map (Equiv.addRight t).toEmbedding)).card = k
    rw [fullColumns42_map_addRight, Finset.card_map, hBfull]
  obtain ⟨P, Q, hunion, hP, hQ⟩ := hcheck _ hfull (saturated42_map hBsat t) hrank
  let e := Equiv.addRight (-t)
  have hcover : P.map e.toEmbedding ∪ Q.map e.toEmbedding = B := by
    rw [← Finset.map_union, hunion]
    change (B.map (Equiv.addRight t).toEmbedding).map e.toEmbedding = B
    rw [show e = (Equiv.addRight t).symm by simp [e]]
    exact (Equiv.finsetCongr (Equiv.addRight t)).symm_apply_apply B
  refine ⟨P.map e.toEmbedding ∩ A, Q.map e.toEmbedding ∩ A, ?_,
    (hP.map e (hrotate (-t))).mono Finset.inter_subset_left,
    (hQ.map e (hrotate (-t))).mono Finset.inter_subset_left⟩
  rw [← Finset.union_inter_distrib_right, hcover, Finset.inter_eq_right.mpr hAB]

end Cyclic

end ClassicalSchur.CleanRowBounds
