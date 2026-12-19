/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FiniteTriangleRamsey
import ClassicalSchur.MixedPair546

/-! Alternating selections and the sparse terminal class, from
`docs/audits/s6-early-witness-2026-12-17/sparse-terminal.md`. -/
namespace ClassicalSchur.SparseTerminal

open MixedPairCore

/-- Starting from the least vertex of each step run, keep every other vertex.
`P` consists of the selected vertices that have a partner one step above. -/
structure StepCover (x : ℤ) (A I P : Finset ℤ) : Prop where
  pairs_subset : P ⊆ I
  independent : ∀ a ∈ I, a + x ∉ I
  cover : A = I ∪ P.image (· + x)

theorem exists_stepCover (x : ℤ) (hx : 0 < x) (A : Finset ℤ) :
    ∃ I P, StepCover x A I P := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hempty : A.Nonempty
    · let a := A.min' hempty
      have ha : a ∈ A := Finset.min'_mem _ _
      have hmin : ∀ b ∈ A, a ≤ b := fun b hb ↦ Finset.min'_le _ _ hb
      let B := (A.erase a).erase (a + x)
      have hBA : B ⊆ A := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have haB : a ∉ B := by simp [B]
      obtain ⟨I, P, h⟩ := ih B (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, by
        intro he
        exact haB (he ▸ ha)⟩)
      have hIB : I ⊆ B := by
        rw [h.cover]
        exact Finset.subset_union_left
      have haIx : a + x ∉ I := by
        intro hm
        exact (Finset.notMem_erase _ _) (hIB hm)
      have hind : ∀ b ∈ insert a I, b + x ∉ insert a I := by
        intro b hb hb'
        rcases Finset.mem_insert.mp hb with (rfl | hb)
        · rcases Finset.mem_insert.mp hb' with (e | hm)
          · omega
          · exact haIx hm
        · rcases Finset.mem_insert.mp hb' with (e | hm)
          · have := hmin b (hBA (hIB hb))
            omega
          · exact h.independent b hb hm
      by_cases hap : a + x ∈ A
      · refine ⟨insert a I, insert a P, ⟨?_, hind, ?_⟩⟩
        · exact Finset.insert_subset_insert a h.pairs_subset
        · rw [Finset.image_insert]
          ext b
          have hB : b ∈ B ↔ b ∈ I ∪ P.image (· + x) := by rw [h.cover]
          simp only [Finset.mem_union, Finset.mem_insert] at hB ⊢
          have hErase : b ∈ B ↔ b ≠ a + x ∧ b ≠ a ∧ b ∈ A := by simp [B]
          by_cases h₀ : b = a
          · subst b
            simp [ha]
          by_cases h₁ : b = a + x
          · subst b
            simp [hap]
          tauto
      · refine ⟨insert a I, P, ⟨h.pairs_subset.trans (Finset.subset_insert _ _), hind, ?_⟩⟩
        ext b
        have hB : b ∈ B ↔ b ∈ I ∪ P.image (· + x) := by rw [h.cover]
        simp only [Finset.mem_union, Finset.mem_insert] at hB ⊢
        have hErase : b ∈ B ↔ b ≠ a + x ∧ b ≠ a ∧ b ∈ A := by simp [B]
        have hne : b ∈ A → b ≠ a + x := fun hm he ↦ hap (he ▸ hm)
        by_cases h₀ : b = a
        · subst b
          simp [ha]
        tauto
    · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
      subst A
      exact ⟨∅, ∅, ⟨by simp, by simp, by simp⟩⟩

theorem StepCover.card {x : ℤ} {A I P : Finset ℤ} (h : StepCover x A I P) :
    A.card = I.card + P.card := by
  have hd : Disjoint I (P.image (· + x)) := by
    refine Finset.disjoint_left.mpr fun v hv hm ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact h.independent p (h.pairs_subset hp) hv
  rw [h.cover, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (add_left_injective x)]

/-- At saturation every vertex has a partner, either above or below. -/
theorem StepCover.neighbor_of_card_eq {x : ℤ} {A I P : Finset ℤ}
    (h : StepCover x A I P) {v : ℤ} (hv : v ∈ A) (heq : A.card = 2 * I.card) :
    v + x ∈ A ∨ v - x ∈ A := by
  have hc := h.card
  have hPI := Finset.eq_of_subset_of_card_le h.pairs_subset (by omega)
  rw [hPI] at h
  rw [h.cover] at hv ⊢
  rcases Finset.mem_union.mp hv with (hi | hi)
  · exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hi
    right
    simpa using Finset.mem_union_left (I.image (· + x)) hp

/-- At saturation the population in each residue class modulo the step is even. -/
theorem StepCover.even_residue_of_card_eq {x : ℤ} {A I P : Finset ℤ}
    (h : StepCover x A I P) (heq : A.card = 2 * I.card) (r : ℤ) :
    Even ((A.filter (fun v ↦ v % x = r)).card) := by
  have hc := h.card
  have hPI := Finset.eq_of_subset_of_card_le h.pairs_subset (by omega)
  rw [hPI] at h
  let J := I.filter fun v ↦ v % x = r
  have hJ : StepCover x (A.filter fun v ↦ v % x = r) J J := by
    refine ⟨fun _ hmem ↦ hmem, fun v hv hm ↦ h.independent v (Finset.mem_filter.mp hv).1
      (Finset.mem_filter.mp hm).1, ?_⟩
    rw [h.cover]
    ext v
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, J]
    constructor
    · rintro ⟨hv | ⟨p, hp, rfl⟩, hr⟩
      · exact Or.inl ⟨hv, hr⟩
      · exact Or.inr ⟨p, ⟨hp, by simpa [Int.add_emod] using hr⟩, rfl⟩
    · rintro (⟨hv, hr⟩ | ⟨p, ⟨hp, hr⟩, rfl⟩)
      · exact ⟨Or.inl hv, hr⟩
      · exact ⟨Or.inr ⟨p, hp, rfl⟩, by simpa [Int.add_emod] using hr⟩
  exact ⟨J.card, hJ.card⟩

private def dist (a b : ℤ) : ℕ := (b - a).natAbs

private theorem dist_comm (a b : ℤ) : dist a b = dist b a := by
  unfold dist
  omega

/-- If the difference colouring of a vertex set avoids `d` and uses `L`
only at step `x`, the alternating selection has at most 59 vertices. -/
theorem exists_stepCover_card_le_59 {N : ℕ} {x : ℤ} {c : ℕ → Fin 6} (hc : Proper N c)
    (hR : TriangleRamsey 4 60) (hx : 0 < x) (A : Finset ℤ) (d L : Fin 6) (hdL : d ≠ L)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, a < b → (b - a).natAbs ≤ N)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a < b → c (b - a).natAbs ≠ d)
    (hL : ∀ a ∈ A, ∀ b ∈ A, a < b → c (b - a).natAbs = L → b = a + x) :
    ∃ I P, StepCover x A I P ∧ I.card ≤ 59 := by
  classical
  obtain ⟨I, P, h⟩ := exists_stepCover x hx A
  refine ⟨I, P, h, ?_⟩
  have hIA : I ⊆ A := by
    rw [h.cover]
    exact Finset.subset_union_left
  let K : Finset (Fin 6) := (Finset.univ.erase d).erase L
  have hK : K.card ≤ 4 := by
    dsimp [K]
    have hLm : L ∈ (Finset.univ : Finset (Fin 6)).erase d := by simp [Ne.symm hdL]
    rw [Finset.card_erase_of_mem hLm, Finset.card_erase_of_mem (Finset.mem_univ d)]
    decide
  have hcolour (a : ℤ) (ha : a ∈ I) (b : ℤ) (hb : b ∈ I) (hab : a < b) :
      c (dist a b) ∈ K := by
    simp only [K, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun he ↦ h.independent a ha (hL a (hIA ha) b (hIA hb) hab he ▸ hb),
      hd a (hIA ha) b (hIA hb) hab⟩
  have hsorted (a b v : ℤ) (ha : a ∈ I) (hv : v ∈ I) (hab : a < b) (hbv : b < v)
      (he : c (dist a b) = c (dist b v)) (he' : c (dist a b) = c (dist a v)) : False := by
    have hsum : dist a b + dist b v = dist a v := by unfold dist; omega
    exact hc (dist a b) (dist b v) (by unfold dist; omega) (by unfold dist; omega)
      (hsum ▸ hbound a (hIA ha) v (hIA hv) (by omega)) ⟨he, by rw [hsum, ← he] ; exact he'⟩
  have hcard := finite_card_lt_of_triangle_free hR
    (⟨Encodable.encode, Encodable.encode_injective⟩ : ℤ ↪ ℕ) I K
    (fun a b ↦ c (dist a b)) hK (by
      intro a ha b hb hn
      rcases lt_or_gt_of_ne hn with hab | hba
      · exact hcolour a ha b hb hab
      · rw [dist_comm]
        exact hcolour b hb a ha hba) (by
      intro a ha b hb v hv hab hbv hav ⟨he, he'⟩
      rcases lt_or_gt_of_ne hab with h₁ | h₁ <;>
        rcases lt_or_gt_of_ne hbv with h₂ | h₂ <;>
        rcases lt_or_gt_of_ne hav with h₃ | h₃
      · exact hsorted a b v ha hv h₁ h₂ he he'
      · omega
      · exact hsorted a v b ha hb h₃ h₂
          (by rw [dist_comm v b, ← he']; exact he) he'.symm
      · exact hsorted v a b hv hb h₃ h₁
          (by rw [dist_comm v a]; exact he'.symm)
          (by rw [dist_comm v a, dist_comm v b, ← he]; exact he'.symm)
      · exact hsorted b a v hb hv h₁ h₃
          (by rw [dist_comm b a]; exact he')
          (by rw [dist_comm b a]; exact he)
      · exact hsorted b v a hb ha h₂ h₃
          (by rw [dist_comm v a, ← he']; exact he.symm)
          (by rw [dist_comm b a]; exact he.symm)
      · omega
      · exact hsorted v b a hv ha h₂ h₁
          (by rw [dist_comm v b, dist_comm b a]; exact he.symm)
          (by rw [dist_comm v b, dist_comm v a, ← he]; exact he'))
  omega

private theorem StepCover.bound_and_equality {x : ℤ} {A I P : Finset ℤ}
    (h : StepCover x A I P) (hI : I.card ≤ 59) :
    A.card ≤ 118 ∧ (A.card = 118 →
      (∀ v ∈ A, v + x ∈ A ∨ v - x ∈ A) ∧
      ∀ r : ℤ, Even ((A.filter (fun v ↦ v % x = r)).card)) := by
  have hcard := h.card
  have hP := Finset.card_le_card h.pairs_subset
  refine ⟨by omega, fun heq ↦ ⟨?_, ?_⟩⟩
  · exact fun v hv ↦ h.neighbor_of_card_eq hv (by omega)
  · exact h.even_residue_of_card_eq (by omega)

/-- A vertex set under the alternating-selection hypotheses has size at most
118. At equality every vertex has a partner and each residue count is even. -/
theorem card_le_118_and_equality {N : ℕ} {x : ℤ} {c : ℕ → Fin 6} (hc : Proper N c)
    (hR : TriangleRamsey 4 60) (hx : 0 < x) (A : Finset ℤ) (d L : Fin 6) (hdL : d ≠ L)
    (hbound : ∀ a ∈ A, ∀ b ∈ A, a < b → (b - a).natAbs ≤ N)
    (hd : ∀ a ∈ A, ∀ b ∈ A, a < b → c (b - a).natAbs ≠ d)
    (hL : ∀ a ∈ A, ∀ b ∈ A, a < b → c (b - a).natAbs = L → b = a + x) :
    A.card ≤ 118 ∧ (A.card = 118 →
      (∀ v ∈ A, v + x ∈ A ∨ v - x ∈ A) ∧
      ∀ r : ℤ, Even ((A.filter (fun v ↦ v % x = r)).card)) := by
  obtain ⟨I, P, h, hI⟩ := exists_stepCover_card_le_59 hc hR hx A d L hdL hbound hd hL
  exact h.bound_and_equality hI

/-- The upper site of a same-colour pair with gap `x` is split when
the ordinary colour of the pair is the colour at `546 - x`. -/
theorem mixed_upper_of_pair {c : ℕ → Fin 6} (hc : Proper 546 c)
    {x y : ℕ} (hy : 0 < y) (hbound : y + x < 546)
    (hlo : c y = c (546 - x)) (hhi : c (y + x) = c (546 - x)) :
    Mixed 546 c (y + x) := by
  intro he
  have hsum : y + (546 - (y + x)) = 546 - x := by omega
  have href : c (546 - (y + x)) = c (546 - x) := he.symm.trans hhi
  exact hc y (546 - (y + x)) (by omega) (by omega) (by omega)
    ⟨hlo.trans href.symm, by rw [hsum, href]⟩

/-- The terminal colour has exactly one occurrence below 546, at a positive site. -/
structure TerminalTwice (c : ℕ → Fin 6) (x : ℕ) : Prop where
  positive : 0 < x
  below : x < 546
  only : ∀ i, 0 < i → i < 546 → (c i = c 546 ↔ i = x)

/-- The sites of a colour below 546, as integer vertices. -/
def sites (c : ℕ → Fin 6) (d : Fin 6) : Finset ℤ :=
  (Finset.Icc 1 545).filter fun i ↦ c i.toNat = d

theorem mem_sites {c : ℕ → Fin 6} {d : Fin 6} {i : ℤ} :
    i ∈ sites c d ↔ (1 ≤ i ∧ i ≤ 545) ∧ c i.toNat = d := by
  simp [sites]

/-- The reflected site of the earlier terminal occurrence has a different colour. -/
theorem terminal_partner_ne {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (ht : TerminalTwice c x) : c (546 - x) ≠ c 546 := by
  intro he
  have hx := (ht.only x ht.positive ht.below).mpr rfl
  have hxb := ht.below
  have hs : x + (546 - x) = 546 := by omega
  exact hc x (546 - x) ht.positive (by omega) (by omega)
    ⟨hx.trans he.symm, by rwa [hs]⟩

theorem sites_stepCover {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hd : d ≠ c 546) :
    ∃ I P, StepCover (x : ℤ) (sites c d) I P ∧ I.card ≤ 59 := by
  have hx := ht.positive
  apply exists_stepCover_card_le_59 hc hR (by omega : 0 < (x : ℤ)) (sites c d) d (c 546) hd
  · intro a ha b hb _
    have h₁ := (mem_sites.mp ha).1
    have h₂ := (mem_sites.mp hb).1
    omega
  · intro a ha b hb hab he
    have ⟨h₁, ha⟩ := mem_sites.mp ha
    have ⟨h₂, hb⟩ := mem_sites.mp hb
    have hsum : a.toNat + (b - a).natAbs = b.toNat := by omega
    exact hc a.toNat (b - a).natAbs (by omega) (by omega) (by omega)
      ⟨ha.trans he.symm, by rw [hsum, hb, he]⟩
  · intro a ha b hb hab he
    have h₁ := (mem_sites.mp ha).1
    have h₂ := (mem_sites.mp hb).1
    have he' := (ht.only (b - a).natAbs (by omega) (by omega)).mp he
    omega

theorem sites_card_le_118 {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hd : d ≠ c 546) :
    (sites c d).card ≤ 118 := by
  obtain ⟨I, P, h, hI⟩ := sites_stepCover hc hR ht hd
  have h₁ := h.card
  have h₂ := Finset.card_le_card h.pairs_subset
  omega

/-- An upper step-pair site of colour `c (546-x)` reserves its folded split
label. Such sites have distinct labels and unreserved predecessors. -/
theorem exists_reserved_splits_with_predecessors {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) :
    ∃ U : Finset ℤ,
      (sites c (c (546 - x))).card ≤ 59 + U.card ∧
      (∀ u ∈ U, (x : ℤ) < u ∧ u ∈ sites c (c (546 - x))) ∧
      (U.image (fun u ↦ rep 546 u.toNat)).card = U.card ∧
      U.image (fun u ↦ rep 546 u.toNat) ⊆ (MixedPair546.mixedLabels c).toFinset ∧
      (∀ u ∈ U, u - (x : ℤ) ∈ sites c (c (546 - x)) ∧ u - (x : ℤ) ∉ U) := by
  classical
  obtain ⟨I, P, h, hI⟩ := sites_stepCover hc hR ht (terminal_partner_ne hc ht)
  let U := P.image (· + (x : ℤ))
  have hcardU : U.card = P.card :=
    Finset.card_image_of_injective _ (add_left_injective _)
  have hA := h.card
  have hU (u : ℤ) (hu : u ∈ U) :
      (x : ℤ) < u ∧ u ∈ sites c (c (546 - x)) ∧ Mixed 546 c u.toNat := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    have hlo : y ∈ sites c (c (546 - x)) := by
      rw [h.cover]
      exact Finset.mem_union_left _ (h.pairs_subset hy)
    have hhi : y + (x : ℤ) ∈ sites c (c (546 - x)) := by
      rw [h.cover]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)
    have ⟨hy', hyc⟩ := mem_sites.mp hlo
    have ⟨hyx, hyxc⟩ := mem_sites.mp hhi
    have hconv : (y + (x : ℤ)).toNat = y.toNat + x := by omega
    refine ⟨by omega, hhi, ?_⟩
    rw [hconv] at hyxc ⊢
    exact mixed_upper_of_pair hc (by omega) (by omega) hyc hyxc
  refine ⟨U, by omega, fun u hu ↦ ⟨(hU u hu).1, (hU u hu).2.1⟩, ?_, ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro u hu v hv he
    have ⟨h₁, hcol₁⟩ := mem_sites.mp (hU u hu).2.1
    have ⟨h₂, hcol₂⟩ := mem_sites.mp (hU v hv).2.1
    change rep 546 u.toNat = rep 546 v.toNat at he
    unfold rep at he
    have hh : u.toNat = v.toNat ∨ v.toNat = 546 - u.toNat := by omega
    rcases hh with heq | heq
    · omega
    · exact ((hU u hu).2.2 (hcol₁.trans (heq ▸ hcol₂).symm)).elim
  · intro r hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    have ⟨hb, _⟩ := mem_sites.mp (hU u hu).2.1
    have hne := (hU u hu).2.2
    have hmid : u.toNat ≠ 273 := by
      intro he
      apply hne
      simp [he]
    have hl : 1 ≤ rep 546 u.toNat := by unfold rep; omega
    have hh : rep 546 u.toNat ≤ 272 := by unfold rep; omega
    have hrm := (mixed_rep (by omega : u.toNat < 546)).mpr hne
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr
      ⟨List.mem_range'.mpr ⟨rep 546 u.toNat - 1, by omega, by omega⟩, decide_eq_true hrm⟩
  · intro u hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
    rw [add_sub_cancel_right]
    refine ⟨?_, ?_⟩
    · rw [h.cover]
      exact Finset.mem_union_left _ (h.pairs_subset hy)
    · intro hyU
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyU
      exact h.independent z (h.pairs_subset hz) (h.pairs_subset hy)

/-- The partner-colour population gives a lower bound on the number of
distinct reserved labels. -/
theorem exists_reserved_splits {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) :
    ∃ U : Finset ℤ,
      (sites c (c (546 - x))).card ≤ 59 + U.card ∧
      (∀ u ∈ U, (x : ℤ) < u ∧ u ∈ sites c (c (546 - x))) ∧
      (U.image (fun u ↦ rep 546 u.toNat)).card = U.card ∧
      U.image (fun u ↦ rep 546 u.toNat) ⊆ (MixedPair546.mixedLabels c).toFinset := by
  obtain ⟨U, hcard, hsite, himage, hsub, _⟩ := exists_reserved_splits_with_predecessors hc hR ht
  exact ⟨U, hcard, hsite, himage, hsub⟩

open scoped BigOperators in
/-- Of the 545 sites below the endpoint, exactly one has terminal colour. -/
theorem nonterminal_site_sum {c : ℕ → Fin 6} {x : ℕ} (ht : TerminalTwice c x) :
    ∑ d ∈ Finset.univ.erase (c 546), (sites c d).card = 544 := by
  have hx := ht.positive
  have hxb := ht.below
  classical
  have hh : ((Finset.Icc (1 : ℤ) 545).filter
      (fun i ↦ c i.toNat ∈ Finset.univ.erase (c 546))) = (Finset.Icc 1 545).erase (x : ℤ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hi : 1 ≤ i ∧ i ≤ 545
    · have he : c i.toNat = c 546 ↔ i = x := by
        rw [ht.only i.toNat (by omega) (by omega)]
        omega
      simp [hi, he]
    · simp [hi]
  simpa only [sites, Finset.sum_card_fiberwise_eq_card_filter, hh,
    Finset.card_erase_of_mem (Finset.mem_Icc.mpr (show 1 ≤ (x : ℤ) ∧ (x : ℤ) ≤ 545 by omega))]
    using (show (Finset.Icc (1 : ℤ) 545).card - 1 = 544 by norm_num [Int.card_Icc])

open scoped BigOperators in
theorem thirteen_splits_and_saturation {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) :
    13 ≤ (MixedPair546.mixedLabels c).length ∧
    ((MixedPair546.mixedLabels c).length = 13 →
      (sites c (c (546 - x))).card = 72 ∧
      (∀ d : Fin 6, d ≠ c 546 → d ≠ c (546 - x) → (sites c d).card = 118) ∧
      ∀ r ∈ (MixedPair546.mixedLabels c).toFinset,
        ∃ u ∈ sites c (c (546 - x)), (x : ℤ) < u ∧ rep 546 u.toNat = r) := by
  classical
  let d₀ := c (546 - x)
  let K := (Finset.univ.erase (c 546)).erase d₀
  have hd₀ : d₀ ≠ c 546 := terminal_partner_ne hc ht
  have hm : d₀ ∈ Finset.univ.erase (c 546) := by simp [hd₀]
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hsum : (∑ d ∈ K, (sites c d).card) + (sites c d₀).card = 544 :=
    (Finset.sum_erase_add _ _ hm).trans (nonterminal_site_sum ht)
  have hcap : ∀ d ∈ K, (sites c d).card ≤ 118 := by
    intro d hd
    exact sites_card_le_118 hc hR ht (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have hsumcap : ∑ d ∈ K, (sites c d).card ≤ 472 := by
    calc
      _ ≤ ∑ _d ∈ K, 118 := Finset.sum_le_sum hcap
      _ = _ := by simp [hK]
  obtain ⟨U, hUc, hU, hUr, hsub⟩ := exists_reserved_splits hc hR ht
  have hcard := Finset.card_le_card hsub
  have hlist := List.toFinset_card_le (MixedPair546.mixedLabels c)
  change (sites c d₀).card ≤ 59 + U.card at hUc
  refine ⟨by omega, fun he ↦ ⟨?_, ?_, ?_⟩⟩
  · change (sites c d₀).card = 72
    omega
  · intro d hdL hdd
    by_contra hn
    have hdK : d ∈ K := by simp [K, hdL, hdd, d₀]
    have hstrict : ∑ d ∈ K, (sites c d).card < ∑ _d ∈ K, 118 :=
      Finset.sum_lt_sum hcap ⟨d, hdK, by have := hcap d hdK; omega⟩
    simp [hK] at hstrict
    omega
  · intro r hr
    have hfull := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← hfull] at hr
    obtain ⟨u, hu, hur⟩ := Finset.mem_image.mp hr
    exact ⟨u, (hU u hu).2, (hU u hu).1, hur⟩

/-- The signed displacements from `t` to sites of distance colour `d`
among the vertices 0 through 545. -/
def neighbours (c : ℕ → Fin 6) (d : Fin 6) (t : ℤ) : Finset ℤ :=
  ((sites c d).filter fun v ↦ v ≤ 545 - t) ∪
    (((sites c d).filter fun v ↦ v ≤ t).image fun v ↦ -v)

theorem mem_neighbours {c : ℕ → Fin 6} {d : Fin 6} {t v : ℤ} (ht : 0 ≤ t ∧ t ≤ 545) :
    v ∈ neighbours c d t ↔ (-t ≤ v ∧ v ≤ 545 - t) ∧ v ≠ 0 ∧ c v.natAbs = d := by
  simp only [neighbours, Finset.mem_union, Finset.mem_filter, Finset.mem_image, mem_sites]
  constructor
  · rintro (⟨⟨⟨hv, hvb⟩, hd⟩, hhi⟩ | ⟨a, ⟨⟨⟨ha, hab⟩, hd⟩, halo⟩, rfl⟩)
    · exact ⟨⟨by omega, hhi⟩, by omega, by rwa [show v.natAbs = v.toNat by omega]⟩
    · exact ⟨⟨by omega, by omega⟩, by omega, by rwa [show (-a).natAbs = a.toNat by omega]⟩
  · rintro ⟨⟨hlo, hhi⟩, hv, hd⟩
    rcases lt_or_gt_of_ne hv with hneg | hpos
    · exact Or.inr ⟨-v, ⟨⟨⟨by omega, by omega⟩, by
        rwa [show (-v).toNat = v.natAbs by omega]⟩, by omega⟩, by omega⟩
    · exact Or.inl ⟨⟨⟨by omega, by omega⟩, by rwa [show v.toNat = v.natAbs by omega]⟩, hhi⟩

theorem neighbours_card_add_high {c : ℕ → Fin 6} {d : Fin 6} {t : ℤ} :
    (neighbours c d t).card + ((sites c d).filter fun v ↦ 545 - t < v).card =
      (sites c d).card + ((sites c d).filter fun v ↦ v ≤ t).card := by
  have hdis : Disjoint ((sites c d).filter fun v ↦ v ≤ 545 - t)
      (((sites c d).filter fun v ↦ v ≤ t).image fun v ↦ -v) := by
    refine Finset.disjoint_left.mpr fun v hv hm ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    have h₁ := (mem_sites.mp (Finset.mem_filter.mp ha).1).1
    have h₂ := (mem_sites.mp (Finset.mem_filter.mp hv).1).1
    omega
  rw [neighbours, Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ neg_injective, add_right_comm]
  rw [← Finset.card_filter_add_card_filter_not (s := sites c d) (fun v ↦ v ≤ 545 - t)]
  simp only [not_le, add_left_comm, add_comm]

/-- The four-colour bound applies to the alternating selection in any subset
of the signed neighbours. -/
private theorem exists_neighbours_stepCover_card_le_59 {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hd : d ≠ c 546) (t : ℤ) (A : Finset ℤ) (ht' : 0 ≤ t ∧ t ≤ 545)
    (hsub : A ⊆ neighbours c d t) :
    ∃ I P, StepCover (x : ℤ) A I P ∧ I.card ≤ 59 := by
  have hx := ht.positive
  have hmem {a : ℤ} (ha : a ∈ A) := (mem_neighbours ht').mp (hsub ha)
  apply exists_stepCover_card_le_59 hc hR (by omega : 0 < (x : ℤ)) A d (c 546) hd
  · intro a ha b hb _
    have h₁ := (hmem ha).1
    have h₂ := (hmem hb).1
    omega
  · intro a ha b hb hab he
    have ⟨ha', ha₀, hac⟩ := hmem ha
    have ⟨hb', hb₀, hbc⟩ := hmem hb
    by_cases hbpos : 0 < b
    · by_cases hapos : 0 < a
      · have hsum : a.natAbs + (b - a).natAbs = b.natAbs := by omega
        exact hc a.natAbs (b - a).natAbs (by omega) (by omega) (by omega)
          ⟨hac.trans he.symm, by rw [hsum, hbc, he]⟩
      · have hsum : a.natAbs + b.natAbs = (b - a).natAbs := by omega
        exact hc a.natAbs b.natAbs (by omega) (by omega) (by omega)
          ⟨hac.trans hbc.symm, by rw [hsum, hbc, he]⟩
    · have hsum : b.natAbs + (b - a).natAbs = a.natAbs := by omega
      exact hc b.natAbs (b - a).natAbs (by omega) (by omega) (by omega)
        ⟨hbc.trans he.symm, by rw [hsum, hac, he]⟩
  · intro a ha b hb hab he
    have h₁ := (hmem ha).1
    have h₂ := (hmem hb).1
    have he' := (ht.only (b - a).natAbs (by omega) (by omega)).mp he
    omega

theorem independent_neighbours_card_le {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hd : d ≠ c 546) (t : ℤ) (A : Finset ℤ) (ht' : 0 ≤ t ∧ t ≤ 545)
    (hsub : A ⊆ neighbours c d t) (hstep : ∀ z ∈ A, z + (x : ℤ) ∉ A) : A.card ≤ 59 := by
  obtain ⟨I, P, h, hcard⟩ := exists_neighbours_stepCover_card_le_59 hc hR ht hd t A ht' hsub
  have hP : P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    have hzA : z ∈ A := by
      rw [h.cover]
      exact Finset.mem_union_left _ (h.pairs_subset hz)
    apply hstep z hzA
    rw [h.cover]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  simpa [h.card, hP] using hcard

theorem neighbours_card_le_118 {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6} {t : ℤ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (ht' : 0 ≤ t ∧ t ≤ 545) (hd : d ≠ c 546) :
    (neighbours c d t).card ≤ 118 ∧ ((neighbours c d t).card = 118 →
      (∀ v ∈ neighbours c d t, v + (x : ℤ) ∈ neighbours c d t ∨
        v - (x : ℤ) ∈ neighbours c d t) ∧
      ∀ r : ℤ, Even (((neighbours c d t).filter (fun v ↦ v % (x : ℤ) = r)).card)) := by
  obtain ⟨I, P, h, hI⟩ := exists_neighbours_stepCover_card_le_59 hc hR ht hd t
    (neighbours c d t) ht' (Finset.Subset.refl _)
  exact h.bound_and_equality hI

private theorem sites_reflect_card {c : ℕ → Fin 6} {d : Fin 6} {t : ℕ}
    (_ht : t ≤ 545) (he : ∀ i, 1 ≤ i → i ≤ t → (c i = d ↔ c (546 - i) = d)) :
    ((sites c d).filter fun v ↦ 545 - (t : ℤ) < v).card =
      ((sites c d).filter fun v ↦ v ≤ (t : ℤ)).card := by
  refine Finset.card_bij (fun v _ ↦ (546 : ℤ) - v) ?_ (by intro a _ b _ heq; omega) ?_
  · intro v hv
    have ⟨hv, hlarge⟩ := Finset.mem_filter.mp hv
    have ⟨⟨h₁, h₂⟩, hcolor⟩ := mem_sites.mp hv
    refine Finset.mem_filter.mpr ⟨mem_sites.mpr ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    have hco : (546 - (546 - v).toNat : ℕ) = v.toNat := by omega
    exact (he (546 - v).toNat (by omega) (by omega)).mpr (hco ▸ hcolor)
  · intro v hv
    have ⟨hv, hsmall⟩ := Finset.mem_filter.mp hv
    have ⟨⟨h₁, h₂⟩, hcolor⟩ := mem_sites.mp hv
    refine ⟨546 - v, Finset.mem_filter.mpr ⟨mem_sites.mpr ⟨⟨by omega, by omega⟩, ?_⟩,
      by omega⟩, by omega⟩
    have hco : (546 - v : ℤ).toNat = 546 - v.toNat := by omega
    rw [hco]
    exact (he v.toNat (by omega) (by omega)).mp hcolor

theorem mem_split_of_mixed {c : ℕ → Fin 6} {t : ℕ}
    (ht : 0 < t) (ht' : t < 546) (hm : Mixed 546 c t) :
    rep 546 t ∈ (MixedPair546.mixedLabels c).toFinset := by
  have hmid : t ≠ 273 := by
    intro he
    apply hm
    simp [he]
  have h₁ : 1 ≤ rep 546 t := by unfold rep; omega
  have h₂ : rep 546 t ≤ 272 := by unfold rep; omega
  apply List.mem_toFinset.mpr
  exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨rep 546 t - 1, by omega, by omega⟩,
    decide_eq_true ((mixed_rep ht').mpr hm)⟩

theorem terminal_step_dvd_and_bound {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hfive : NoFive) (ht : TerminalTwice c x) :
    6 ∣ x ∧ x ≤ 161 := by
  have hocc (d : ℕ) (hd : 0 < d) (hdb : 161 * d < 546) :
      d ∣ x ∧ x ≤ 161 * d := by
    obtain ⟨j, hj⟩ := ColourPresence.colour_occurs (n := 161) (c := fun i ↦ c (i * d))
      (i := c 546) le_rfl (by
        intro a b ha hb hab
        have hmul := Nat.mul_le_mul_right d hab
        rw [Nat.add_mul] at hmul
        simpa only [Nat.add_mul] using hc (a * d) (b * d)
          (Nat.mul_pos ha hd) (Nat.mul_pos hb hd) (by omega)) (by
        intro f
        by_contra! h
        exact hfive f fun a b ha hb hab he ↦ h a b ha hb hab he.1 he.2)
    simp only [TwoColourCore.colour, decide_eq_true_eq] at hj
    have hmul := Nat.mul_le_mul_right d hj.2.1
    have he := (ht.only (j * d) (Nat.mul_pos hj.1 hd) (by omega)).mp hj.2.2
    exact ⟨⟨j, by simpa [Nat.mul_comm] using he.symm⟩, by omega⟩
  have h₂ := (hocc 2 (by decide) (by decide)).1
  have h₃ := (hocc 3 (by decide) (by decide)).1
  exact ⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h₂ h₃,
    (hocc 1 (by decide) (by decide)).2⟩

private theorem matched_below_of_thirteen_splits {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hnum : (MixedPair546.mixedLabels c).length = 13)
    (t : ℕ) (hpos : 0 < t) (htx : t < x) : c t = c (546 - t) := by
  obtain ⟨_, hlarge, hreserve⟩ := (thirteen_splits_and_saturation hc hR ht).2 hnum
  have hxb := ht.below
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_contra hm
    have hdL : c t ≠ c 546 := by
      intro hn
      have := (ht.only t hpos (by omega)).mp hn
      omega
    obtain ⟨u, hu, hux, hur⟩ := hreserve _ (mem_split_of_mixed hpos (by omega) hm)
    have ⟨hub, huc⟩ := mem_sites.mp hu
    have hu_eq : u.toNat = 546 - t := by unfold rep at hur; omega
    have hd : c t ≠ c (546 - x) := by
      intro he
      rw [hu_eq] at huc
      exact hm (he.trans huc.symm)
    have hsat := hlarge (c t) hdL hd
    have hprev := sites_reflect_card (c := c) (d := c t) (t := t - 1) (by omega) (by
      intro i hip hit
      rw [ih i (by omega) hip (by omega)])
    have hhigh : ((sites c (c t)).filter (fun v ↦ 545 - (t : ℤ) < v)) =
        ((sites c (c t)).filter (fun v ↦ 545 - ((t - 1 : ℕ) : ℤ) < v)) := by
      ext v
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hvb⟩
        have hne : v ≠ 546 - (t : ℤ) := by
          intro heq
          have hvc := (mem_sites.mp hv).2
          have hvc' : v.toNat = 546 - t := by omega
          rw [hvc'] at hvc
          exact hm hvc.symm
        exact ⟨hv, by omega⟩
      · rintro ⟨hv, hvb⟩
        exact ⟨hv, by omega⟩
    have hlow : ((sites c (c t)).filter (fun v ↦ v ≤ ((t - 1 : ℕ) : ℤ))).card <
        ((sites c (c t)).filter (fun v ↦ v ≤ (t : ℤ))).card := by
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro v hv
        obtain ⟨hv, hvb⟩ := Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hv, by omega⟩
      · intro he
        have hhere : (t : ℤ) ∈ (sites c (c t)).filter (fun v ↦ v ≤ (t : ℤ)) :=
          Finset.mem_filter.mpr ⟨mem_sites.mpr ⟨⟨by omega, by omega⟩, by simp⟩, le_rfl⟩
        rw [← he] at hhere
        have := (Finset.mem_filter.mp hhere).2
        omega
    have hcnt := neighbours_card_add_high (c := c) (d := c t) (t := (t : ℤ))
    rw [hhigh, hprev, hsat] at hcnt
    have hcap := (neighbours_card_le_118 hc hR ht
      (show 0 ≤ (t : ℤ) ∧ (t : ℤ) ≤ 545 by omega) hdL).1
    omega

/-- The thirteen-split case cannot occur when the terminal colour occurs twice. -/
theorem fourteen_le_splits {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (hfive : NoFive) (ht : TerminalTwice c x) :
    14 ≤ (MixedPair546.mixedLabels c).length := by
  have ⟨hmin, hsaturation⟩ := thirteen_splits_and_saturation hc hR ht
  by_contra hlt
  have heq : (MixedPair546.mixedLabels c).length = 13 := by omega
  obtain ⟨_, hlarge, _⟩ := hsaturation heq
  have hxpos := ht.positive
  have hxb := ht.below
  have hforce (t : ℕ) (hpos : 0 < t) (htx : t < x) (hd : c t ≠ c (546 - x)) :
      c (x - t) = c t := by
    have hdL : c t ≠ c 546 := by
      intro hn
      have := (ht.only t hpos (by omega)).mp hn
      omega
    have hsat := hlarge (c t) hdL hd
    have hreflect := sites_reflect_card (c := c) (d := c t) (t := t) (by omega) (by
      intro i hip hit
      rw [matched_below_of_thirteen_splits hc hR ht heq i hip (by omega)])
    have hcnt := neighbours_card_add_high (c := c) (d := c t) (t := (t : ℤ))
    rw [hreflect, hsat] at hcnt
    have ht' : 0 ≤ (t : ℤ) ∧ (t : ℤ) ≤ 545 := by omega
    have hmem : -(t : ℤ) ∈ neighbours c (c t) t := (mem_neighbours ht').mpr
      ⟨⟨le_rfl, by omega⟩, by omega, by simp⟩
    have hnb := ((neighbours_card_le_118 hc hR ht ht' hdL).2 (by omega)).1 _ hmem
    rcases hnb with hnb | hnb
    · have hc' := ((mem_neighbours ht').mp hnb).2.2
      have he : (-(t : ℤ) + (x : ℤ)).natAbs = x - t := by omega
      rwa [he] at hc'
    · have := ((mem_neighbours ht').mp hnb).1.1
      omega
  have ⟨q, hq⟩ := (terminal_step_dvd_and_bound hc hfive ht).1
  let t := x / 3
  have hsum : t + (t + t) = x := by dsimp [t]; omega
  have hpos : 0 < t := by dsimp [t]; omega
  have hne : c t ≠ c (t + t) := fun he ↦ hc t t hpos hpos (by omega) ⟨rfl, he⟩
  by_cases he : c t = c (546 - x)
  · have he' := hforce (t + t) (by omega) (by omega) (fun hn ↦ hne (he.trans hn.symm))
    rw [show x - (t + t) = t by omega] at he'
    exact hne he'
  · have he' := hforce t hpos (by omega) he
    rw [show x - t = t + t by omega] at he'
    exact hne he'.symm

private theorem residue_eq_of_replace {x a b : ℤ} {A B : Finset ℤ} (ha : a ∈ A)
    (hB : B = insert b (A.erase a))
    (hA : ∀ r : ℤ, Even ((A.filter (fun v ↦ v % x = r)).card))
    (hB' : ∀ r : ℤ, Even ((B.filter (fun v ↦ v % x = r)).card)) :
    a % x = b % x := by
  by_contra hne
  let D := (A.erase a).filter (fun v ↦ v % x = a % x)
  have hne' : b % x ≠ a % x := Ne.symm hne
  have haD : a ∉ D := by simp [D]
  have heA : A.filter (fun v ↦ v % x = a % x) = insert a D := by
    calc
      _ = (insert a (A.erase a)).filter (fun v ↦ v % x = a % x) :=
        congrArg (fun T : Finset ℤ ↦ T.filter (fun v ↦ v % x = a % x)) (Finset.insert_erase ha).symm
      _ = _ := by rw [Finset.filter_insert]; simp [D]
  have heB : B.filter (fun v ↦ v % x = a % x) = D := by
    simp [hB, D, Finset.filter_insert, hne']
  obtain ⟨k, hk⟩ := hA (a % x)
  obtain ⟨j, hj⟩ := hB' (a % x)
  rw [heA, Finset.card_insert_of_notMem haD] at hk
  rw [heB] at hj
  omega

/-- A saturated colour whose first occurrence precedes `x` has a split
site in its upper neighbourhood when the step does not divide 546. -/
theorem high_split_of_first_saturated {c : ℕ → Fin 6} {x t : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hndiv : ¬ x ∣ 546) (hd : d ≠ c 546) (hsat : (sites c d).card = 118)
    (hpos : 0 < t) (htx : t < x) (hdt : c t = d)
    (hfirst : ∀ i, 0 < i → i < t → c i ≠ d) :
    t ≤ 272 ∧ ∃ u : ℕ, 546 - t ≤ u ∧ u < 546 ∧ c u = d ∧ Mixed 546 c u := by
  have hxb := ht.below
  have hx := ht.positive
  have ht' : 0 ≤ (t : ℤ) ∧ (t : ℤ) ≤ 545 := by omega
  have htmem : (t : ℤ) ∈ sites c d := mem_sites.mpr ⟨⟨by omega, by omega⟩, by simpa⟩
  obtain ⟨I, P, hcover, hI⟩ := sites_stepCover hc hR ht hd
  have hcard := hcover.card
  have hP := Finset.card_le_card hcover.pairs_subset
  have heq : (sites c d).card = 2 * I.card := by omega
  have hupper : (t : ℤ) + (x : ℤ) ∈ sites c d := by
    rcases hcover.neighbor_of_card_eq htmem heq with h | h
    · exact h
    · have := (mem_sites.mp h).1.1
      omega
  have hupper' := (mem_sites.mp hupper).1.2
  refine ⟨by omega, ?_⟩
  by_contra! hno
  let H := (sites c d).filter fun v ↦ 545 - (t : ℤ) < v
  have hlow : ((sites c d).filter fun v ↦ v ≤ (t : ℤ)) = {(t : ℤ)} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨?_, fun he ↦ ?_⟩
    · rintro ⟨hv, hle⟩
      have ⟨hv', hcol⟩ := mem_sites.mp hv
      by_contra hne
      exact hfirst v.toNat (by omega) (by omega) hcol
    · subst v
      exact ⟨htmem, le_rfl⟩
  have hN := neighbours_card_add_high (c := c) (d := d) (t := (t : ℤ))
  rw [hlow, hsat, Finset.card_singleton] at hN
  have hneigh := neighbours_card_le_118 hc hR ht ht' hd
  change (neighbours c d t).card + H.card = 118 + 1 at hN
  have hNcap := hneigh.1
  have hHnon : H.Nonempty := Finset.card_pos.mp (by omega)
  have hHunique {u : ℤ} (hu : u ∈ H) : u = 546 - (t : ℤ) := by
    obtain ⟨hu, hulo⟩ := Finset.mem_filter.mp hu
    have ⟨⟨hub, hub'⟩, hcol⟩ := mem_sites.mp hu
    have hmat : c u.toNat = c (546 - u.toNat) := by
      simpa only [Mixed, not_not] using hno u.toNat (by omega) (by omega) hcol
    have href : c (546 - u.toNat) = d := hmat.symm.trans hcol
    by_contra hne
    exact hfirst (546 - u.toNat) (by omega) (by omega) href
  obtain ⟨u, hu⟩ := hHnon
  have hH : H = {546 - (t : ℤ)} := by
    ext v
    simp only [Finset.mem_singleton]
    exact ⟨hHunique, fun he ↦ he.symm ▸ (hHunique hu ▸ hu)⟩
  have hlast : (546 - (t : ℤ)) ∈ sites c d := by
    rw [hHunique hu] at hu
    exact (Finset.mem_filter.mp hu).1
  have hreplace : neighbours c d t = insert (-(t : ℤ)) ((sites c d).erase (546 - (t : ℤ))) := by
    rw [neighbours, hlow, Finset.image_singleton, Finset.union_comm, Finset.singleton_union]
    apply congrArg (insert (-(t : ℤ)))
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hv, hvb⟩
      exact ⟨by omega, hv⟩
    · rintro ⟨hne, hv⟩
      have hnot : v ∉ H := fun hin ↦ hne (hHunique hin)
      refine ⟨hv, ?_⟩
      by_contra! hvb
      exact hnot (Finset.mem_filter.mpr ⟨hv, hvb⟩)
  have hHN : H.card = 1 := by rw [hH]; simp
  have hm := residue_eq_of_replace hlast hreplace (hcover.even_residue_of_card_eq heq)
    ((hneigh.2 (by omega)).2)
  have hdv := Int.modEq_iff_dvd.mp (show -(t : ℤ) ≡ 546 - (t : ℤ) [ZMOD (x : ℤ)] from hm.symm)
  have hdv' : (x : ℤ) ∣ (546 : ℤ) := by convert hdv using 1; omega
  exact hndiv (by exact_mod_cast hdv')

/-- The colours that occur strictly before the first terminal-colour site. -/
def prefixPalette (c : ℕ → Fin 6) (x : ℕ) : Finset (Fin 6) :=
  (Finset.Icc 1 (x - 1)).image c

open scoped BigOperators in
/-- If the step does not divide 546, each prefix colour uses an available
split beyond the twelve charged by the sparse terminal class. -/
theorem prefix_palette_bound {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hndiv : ¬ x ∣ 546) :
    (prefixPalette c x).card + 12 ≤ (MixedPair546.mixedLabels c).length := by
  classical
  let d₀ := c (546 - x)
  let K := (Finset.univ.erase (c 546)).erase d₀
  let Q := K.filter fun d ↦ (sites c d).card < 118
  let C := prefixPalette c x
  let F := C.filter fun d ↦ d ≠ d₀ ∧ (sites c d).card = 118
  let S := (MixedPair546.mixedLabels c).toFinset
  have hxb := ht.below
  have hx := ht.positive
  have hC (d : Fin 6) (hd : d ∈ C) : ∃ t : ℕ, 0 < t ∧ t < x ∧ c t = d := by
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hd
    have := Finset.mem_Icc.mp ht
    exact ⟨t, by omega, by omega, he⟩
  have hd₀ : d₀ ∈ Finset.univ.erase (c 546) := by simp [d₀, terminal_partner_ne hc ht]
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem hd₀, Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hcap (d : Fin 6) (hd : d ∈ K) : (sites c d).card ≤ 118 :=
    sites_card_le_118 hc hR ht (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have hsum : (∑ d ∈ K, (sites c d).card) + (sites c d₀).card = 544 :=
    (Finset.sum_erase_add _ _ hd₀).trans (nonterminal_site_sum ht)
  have hsum' : (∑ d ∈ K, (118 - (sites c d).card)) + ∑ d ∈ K, (sites c d).card = 472 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _d ∈ K, 118 := Finset.sum_congr rfl fun d hd ↦ by have := hcap d hd; omega
      _ = _ := by simp [hK]
  have hQ : Q.card ≤ ∑ d ∈ K, (118 - (sites c d).card) := by
    calc
      _ = ∑ d ∈ K, if (sites c d).card < 118 then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp [Q]
      _ ≤ _ := Finset.sum_le_sum fun d _ ↦ by split <;> omega
  obtain ⟨U, hUsize, hU, hUr, hsub⟩ := exists_reserved_splits hc hR ht
  let R := U.image (fun u ↦ rep 546 u.toNat)
  change (sites c d₀).card ≤ 59 + U.card at hUsize
  change R.card = U.card at hUr
  change R ⊆ S at hsub
  have hF : F.card ≤ (S \ R).card := by
    refine (Finset.card_le_card
      (show F ⊆ (S \ R).image (fun r ↦ c (546 - r)) from ?_)).trans Finset.card_image_le
    intro d hd
    obtain ⟨hdC, hd₀', hsat⟩ := Finset.mem_filter.mp hd
    have he := hC d hdC
    let t := Nat.find he
    obtain ⟨htpos, htx, htcol⟩ : 0 < t ∧ t < x ∧ c t = d := Nat.find_spec he
    have hfirst (i : ℕ) (hi : 0 < i) (hit : i < t) : c i ≠ d := by
      intro hco
      exact (not_le_of_gt hit) (Nat.find_min' he ⟨hi, by omega, hco⟩)
    have hdL : d ≠ c 546 := by
      intro hn
      have := (ht.only t htpos (by omega)).mp (htcol.trans hn)
      omega
    obtain ⟨htb, u, hulo, huhi, huc, hum⟩ :=
      high_split_of_first_saturated hc hR ht hndiv hdL hsat htpos htx htcol hfirst
    have hur : rep 546 u = 546 - u := by unfold rep; omega
    refine Finset.mem_image.mpr ⟨rep 546 u, Finset.mem_sdiff.mpr
      ⟨mem_split_of_mixed (by omega) huhi hum, ?_⟩, by
        rw [hur, show 546 - (546 - u) = u by omega, huc]⟩
    intro hm
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hm
    obtain ⟨hvx, hvs⟩ := hU v hv
    have ⟨hvb, hvc⟩ := mem_sites.mp hvs
    have hev : v.toNat = u := by unfold rep at heq; omega
    rw [hev, huc] at hvc
    exact hd₀' hvc
  have hCbound : C.card ≤ Q.card + F.card + 1 := by
    have hcov : C ⊆ insert d₀ (Q ∪ F) := by
      intro d hd
      by_cases hd' : d = d₀
      · exact Finset.mem_insert.mpr (Or.inl hd')
      obtain ⟨t, htpos, htx, htcol⟩ := hC d hd
      have hdL : d ≠ c 546 := by
        intro hn
        have := (ht.only t htpos (by omega)).mp (htcol.trans hn)
        omega
      have hdK : d ∈ K := by simp [K, hd', hdL]
      have hcd := hcap d hdK
      apply Finset.mem_insert_of_mem
      by_cases heq : (sites c d).card = 118
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, hd', heq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdK, by omega⟩)
    have ha := Finset.card_le_card hcov
    have hb := Finset.card_insert_le (s := Q ∪ F) d₀
    have hd := Finset.card_union_le Q F
    omega
  have hdiff := Finset.card_sdiff_add_card_eq_card hsub
  have hlist : S.card ≤ (MixedPair546.mixedLabels c).length := List.toFinset_card_le _
  change C.card + 12 ≤ (MixedPair546.mixedLabels c).length
  omega

end ClassicalSchur.SparseTerminal
