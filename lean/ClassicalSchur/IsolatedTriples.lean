/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Ramsey

/-!
# Complete graphs with isolated monochromatic triples

Task 42 of `universal-obstruction.md`, following the counting argument of
`audits/s6-early-witness-2026-12-17/isolated-triples.md`. We count the
triples wholly contained in each neighbourhood. Deleting one vertex per
such triple gives the degree bound for that colour.
-/

namespace ClassicalSchur.IsolatedTriples

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
  {V : Finset α} {K : Finset β} {c : α → α → β} {e : β} {T : Finset (Finset α)}

/-- The members of `T` are precisely the monochromatic triangles. The
colour on a loop is immaterial. -/
structure Graph (V : Finset α) (K : Finset β) (c : α → α → β)
    (e : β) (T : Finset (Finset α)) : Prop where
  mem : e ∈ K
  symm : ∀ x ∈ V, ∀ y ∈ V, c x y = c y x
  palette : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → c x y ∈ K
  sub : ∀ t ∈ T, t ⊆ V
  size : ∀ t ∈ T, t.card = 3
  disj : (T : Set (Finset α)).PairwiseDisjoint id
  uniform : ∀ t ∈ T, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → c x y = e
  mono : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → y ≠ z → x ≠ z →
    c x y = c y z → c x y = c x z → c x y = e ∧ {x, y, z} ∈ T

def covered (T : Finset (Finset α)) := T.biUnion id

def nb (V : Finset α) (c : α → α → β) (x : α) (b : β) :=
  (V.erase x).filter fun y => c x y = b

def full (T : Finset (Finset α)) (U : Finset α) := T.filter fun t => t ⊆ U

variable (g : Graph V K c e T) {x : α} {b : β}

namespace Graph

include g

omit [DecidableEq β] in
theorem covered_sub : covered T ⊆ V := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx
  exact g.sub t ht hxt

omit [DecidableEq β] in
theorem covered_card : (covered T).card = 3 * T.card := by
  rw [covered, card_biUnion g.disj, sum_congr rfl (show ∀ t ∈ T, (id t).card = 3 from g.size)]
  simp [mul_comm]

omit [DecidableEq β] in
private theorem unique {t u : Finset α} (ht : t ∈ T) (hu : u ∈ T)
    (hxt : x ∈ t) (hxu : x ∈ u) : t = u := by
  by_contra h
  exact disjoint_left.mp (g.disj ht hu h) hxt hxu

omit g in
private theorem nb_mem {y : α} (hy : y ∈ nb V c x b) :
    y ≠ x ∧ y ∈ V ∧ c x y = b := by
  simp only [nb, mem_filter, mem_erase] at hy
  exact ⟨hy.1.1, hy.1.2, hy.2⟩

theorem restrict (hx : x ∈ V) (_hb : b ∈ K) (hne : b ≠ e) :
    Graph (nb V c x b) (K.erase b) c e (full T (nb V c x b)) where
  mem := mem_erase.mpr ⟨hne.symm, g.mem⟩
  symm y hy z hz := g.symm y (nb_mem hy).2.1 z (nb_mem hz).2.1
  palette y hy z hz hyz := by
    obtain ⟨hyx, hyV, hcy⟩ := nb_mem hy
    obtain ⟨hzx, hzV, hcz⟩ := nb_mem hz
    refine mem_erase.mpr ⟨fun h => hne ?_, g.palette y hyV z hzV hyz⟩
    exact hcy.symm.trans (g.mono x hx y hyV z hzV hyx.symm hyz hzx.symm
      (hcy.trans h.symm) (hcy.trans hcz.symm)).1
  sub _ ht := (mem_filter.mp ht).2
  size t ht := g.size t (mem_filter.mp ht).1
  disj := fun _ ht _ hu => g.disj (mem_filter.mp ht).1 (mem_filter.mp hu).1
  uniform t ht := g.uniform t (mem_filter.mp ht).1
  mono y hy z hz w hw h₁ h₂ h₃ h₄ h₅ := by
    obtain ⟨h, ht⟩ := g.mono y (nb_mem hy).2.1 z (nb_mem hz).2.1 w (nb_mem hw).2.1
      h₁ h₂ h₃ h₄ h₅
    exact ⟨h, mem_filter.mpr ⟨ht, insert_subset hy (insert_subset hz (singleton_subset_iff.mpr hw))⟩⟩

variable [Countable α] [Countable β] {k H : ℕ}

/-- A subset avoiding both colour `b` and every full triple has size at most `H`. -/
private theorem clean (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    (hb : b ∈ K) {U : Finset α} (hu : U ⊆ V)
    (avoid : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → c y z ≠ b)
    (no : ∀ t ∈ T, ¬ t ⊆ U) : U.card ≤ H := by
  classical
  by_contra! h
  have : Nonempty α := (card_pos.mp (show 0 < U.card by omega)).to_subtype.map Subtype.val
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  obtain ⟨d, hd⟩ := Countable.exists_injective_nat β
  let p := Function.invFun f
  have hp (y) : p (f y) = y := Function.leftInverse_invFun hf y
  obtain ⟨a, ha, u, hu', v, hv, hau, huv, h₁, h₂⟩ :=
    hR (U.image f) ((K.erase b).image d) (fun y z => d (c (p y) (p z)))
      (by rw [card_image_of_injective _ hd, card_erase_of_mem hb]; omega)
      (by rw [card_image_of_injective _ hf]; omega) (by
        intro y hy z hz hyz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
        have hij : i ≠ j := fun he => hyz.ne (congrArg f he)
        rw [hp, hp]
        exact mem_image_of_mem _ (mem_erase.mpr
          ⟨avoid _ hi _ hj hij, g.palette _ (hu hi) _ (hu hj) hij⟩))
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu'
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hv
  simp only [hp, hd.eq_iff] at h₁ h₂
  exact no _ (g.mono i (hu hi) j (hu hj) l (hu hl)
    (fun h => hau.ne (congrArg f h)) (fun h => huv.ne (congrArg f h))
    (fun h => (hau.trans huv).ne (congrArg f h)) h₁ h₂).2
    (insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hl)))


theorem degree_other (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    (hx : x ∈ V) (hb : b ∈ K) (hne : b ≠ e) :
    (nb V c x b).card ≤ H + (full T (nb V c x b)).card := by
  classical
  let U := nb V c x b
  let S := full T U
  have pick : ∀ t ∈ S, ∃ y, y ∈ t := fun t ht =>
    card_pos.mp (by rw [g.size t (mem_filter.mp ht).1]; decide)
  have : Nonempty α := ⟨x⟩
  choose! f hf using pick
  have hU : U ⊆ V := fun _ hy => (nb_mem hy).2.1
  have h := g.clean hR hk hb (U := U \ S.image f) (sdiff_subset.trans hU)
    (fun y hy z hz hyz => (mem_erase.mp ((g.restrict hx hb hne).palette y
      (mem_sdiff.mp hy).1 z (mem_sdiff.mp hz).1 hyz)).1) (by
        intro t ht hsub
        have htS : t ∈ S := mem_filter.mpr ⟨ht, hsub.trans sdiff_subset⟩
        exact (mem_sdiff.mp (hsub (hf t htS))).2 (mem_image_of_mem f htS))
  have hh := card_le_card_sdiff_add_card (s := U) (t := S.image f)
  exact hh.trans (Nat.add_le_add h card_image_le)

private theorem clean_e (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    {U : Finset α} (hu : U ⊆ V) (avoid : ∀ y ∈ U, ∀ z ∈ U, y ≠ z → c y z ≠ e) :
    U.card ≤ H := by
  apply g.clean hR hk g.mem hu avoid
  intro t ht hsub
  obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp (show 1 < t.card by rw [g.size t ht]; decide)
  exact avoid y (hsub hy) z (hsub hz) hyz (g.uniform t ht y hy z hz hyz)

omit [Countable α] [Countable β] in
private theorem e_triangle (hx : x ∈ V) {y z : α} (hy : y ∈ nb V c x e)
    (hz : z ∈ nb V c x e) (hyz : y ≠ z) (h : c y z = e) : {x, y, z} ∈ T := by
  obtain ⟨hyx, hyV, hyc⟩ := nb_mem hy
  obtain ⟨hzx, hzV, hzc⟩ := nb_mem hz
  exact (g.mono x hx y hyV z hzV hyx.symm hyz hzx.symm
    (hyc.trans h.symm) (hyc.trans hzc.symm)).2

theorem degree_e (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    (hx : x ∈ V) : (nb V c x e).card ≤ H + if x ∈ covered T then 1 else 0 := by
  have hU : nb V c x e ⊆ V := fun _ hy => (nb_mem hy).2.1
  by_cases ha : ∀ y ∈ nb V c x e, ∀ z ∈ nb V c x e, y ≠ z → c y z ≠ e
  · exact (g.clean_e hR hk hU ha).trans (Nat.le_add_right ..)
  push Not at ha
  obtain ⟨y, hy, z, hz, hyz, h⟩ := ha
  have ht := g.e_triangle hx hy hz hyz h
  rw [ite_eq_left (show x ∈ covered T from mem_biUnion.mpr ⟨_, ht, mem_insert_self ..⟩)]
  have hh := g.clean_e hR hk ((erase_subset y _).trans hU) (by
    intro u hu v hv huv he
    obtain ⟨huy, hu⟩ := mem_erase.mp hu
    obtain ⟨hvy, hv⟩ := mem_erase.mp hv
    have hsame := g.unique ht (g.e_triangle hx hu hv huv he)
      (mem_insert_self ..) (mem_insert_self ..)
    have : y ∈ ({x, u, v} : Finset α) := hsame ▸ (by simp : y ∈ ({x, y, z} : Finset α))
    simp [(nb_mem hy).1, huy.symm, hvy.symm] at this)
  rw [card_erase_of_mem hy] at hh
  omega


omit [Countable α] [Countable β] in
private theorem triple_count (hx : x ∈ V) {t : Finset α} (ht : t ∈ T) :
    (t ∩ nb V c x e).card +
      ((K.erase e).filter fun b => t ⊆ nb V c x b).card ≤ 1 + if x ∈ t then 1 else 0 := by
  let B := (K.erase e).filter fun b => t ⊆ nb V c x b
  have hn : t.Nonempty := card_pos.mp (by rw [g.size t ht]; decide)
  obtain ⟨y, hy⟩ := hn
  have hB : B.card ≤ 1 := card_le_one_iff.mpr (by
    intro a b ha hb
    exact (nb_mem ((mem_filter.mp ha).2 hy)).2.2.symm.trans (nb_mem ((mem_filter.mp hb).2 hy)).2.2)
  by_cases h : B.Nonempty
  · obtain ⟨b, hb⟩ := h
    obtain ⟨hb', hsub⟩ := mem_filter.mp hb
    have he : t ∩ nb V c x e = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro z hz
      obtain ⟨hz, hzn⟩ := mem_inter.mp hz
      exact (mem_erase.mp hb').1 ((nb_mem (hsub hz)).2.2.symm.trans (nb_mem hzn).2.2))
    rw [he, card_empty, zero_add]
    exact hB.trans (Nat.le_add_right ..)
  · change _ + B.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, add_zero]
    split
    next hxt =>
      have hsub : t ∩ nb V c x e ⊆ t.erase x := by
        intro z hz
        exact mem_erase.mpr ⟨(nb_mem (mem_inter.mp hz).2).1, (mem_inter.mp hz).1⟩
      exact (card_le_card hsub).trans (by rw [card_erase_of_mem hxt, g.size t ht])
    next hxt =>
      apply card_le_one_iff.mpr
      intro a d ha hd
      obtain ⟨ha, han⟩ := mem_inter.mp ha
      obtain ⟨hd, hdn⟩ := mem_inter.mp hd
      by_contra had
      have hm := g.e_triangle hx han hdn had (g.uniform t ht a ha d hd had)
      have ht' := g.unique ht hm ha (show a ∈ ({x,a,d} : Finset α) by simp)
      exact hxt (ht'.symm ▸ mem_insert_self ..)

omit [Countable α] [Countable β] in
private theorem budget (hx : x ∈ V) :
    ((nb V c x e) ∩ covered T).card +
      (∑ b ∈ K.erase e, (full T (nb V c x b)).card) ≤
        T.card + if x ∈ covered T then 1 else 0 := by
  have hown : (T.filter fun t => x ∈ t).card ≤ if x ∈ covered T then 1 else 0 := by
    split
    · exact card_le_one_iff.mpr (fun ht hu => g.unique (mem_filter.mp ht).1
        (mem_filter.mp hu).1 (mem_filter.mp ht).2 (mem_filter.mp hu).2)
    next h =>
      rw [show (T.filter fun t => x ∈ t) = ∅ from eq_empty_iff_forall_notMem.mpr
        (fun t ht => h (mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩))]
      exact le_rfl
  have hsum := sum_le_sum (s := T) (fun _ ht => g.triple_count hx ht)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  simp only [sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one] at hsum
  have heq : (∑ b ∈ K.erase e, (full T (nb V c x b)).card) =
      ∑ t ∈ T, ((K.erase e).filter fun b => t ⊆ nb V c x b).card := by
    simp only [full, card_filter]
    exact sum_comm
  rw [heq, inter_comm, covered, biUnion_inter]
  exact (Nat.add_le_add card_biUnion_le le_rfl).trans (hsum.trans (Nat.add_le_add le_rfl hown))


omit [Countable α] [Countable β] in
private theorem degree_sum (hx : x ∈ V) :
    V.card = 1 + (nb V c x e).card + ∑ b ∈ K.erase e, (nb V c x b).card := by
  have h : (V.erase x).card = ∑ b ∈ K, (nb V c x b).card :=
    card_eq_sum_card_fiberwise (f := c x) (fun y hy =>
      g.palette x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm)
  rw [card_erase_of_mem hx, ← add_sum_erase _ _ g.mem] at h
  have := card_pos.mpr ⟨x, hx⟩
  omega

private theorem degree_count (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    (hx : x ∈ V) :
    V.card + ((nb V c x e) ∩ covered T).card ≤
      1 + (nb V c x e).card + k * H + T.card + if x ∈ covered T then 1 else 0 := by
  have h := sum_le_sum (s := K.erase e) (fun b hb =>
    g.degree_other hR hk hx (mem_of_mem_erase hb) (ne_of_mem_erase hb))
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem g.mem] at h
  have := Nat.mul_le_mul_right H (show K.card - 1 ≤ k by omega)
  have h₁ := g.degree_sum hx
  have h₂ := g.budget hx
  omega

omit [Countable α] [Countable β] in
private theorem cross_sum :
    ∑ x ∈ covered T, (nb V c x e \ covered T).card =
      ∑ y ∈ V \ covered T, (nb V c y e ∩ covered T).card := by
  have h₁ (x) : nb V c x e \ covered T =
      (V \ covered T).filter (fun y => y ≠ x ∧ c x y = e) := by
    ext y
    simp only [nb, mem_filter, mem_sdiff, mem_erase]
    tauto
  have h₂ (y) (hy : y ∈ V \ covered T) : nb V c y e ∩ covered T =
      (covered T).filter (fun x => y ≠ x ∧ c x y = e) := by
    ext x
    simp only [nb, mem_filter, mem_inter, mem_erase]
    by_cases hx : x ∈ covered T
    · have hxV := g.covered_sub hx
      rw [g.symm y (mem_sdiff.mp hy).1 x hxV, ne_comm]
      tauto
    · tauto
  rw [sum_congr rfl (fun y hy => congrArg card (h₂ y hy))]
  simp only [h₁, card_filter]
  exact sum_comm


/-- Count e-edges from the triples to the remaining vertices in both directions.
Here r = k + 1, j = |T| and n = |V| − j. -/
theorem incidence (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1) :
    3 * T.card * (V.card - T.card - 2 - k * H) ≤
      (V.card - 3 * T.card) * ((k+1) * H + 1 - (V.card - T.card)) := by
  have lo (x) (hx : x ∈ covered T) :
      V.card - T.card - 2 - k * H ≤ (nb V c x e \ covered T).card := by
    have h := g.degree_count hR hk (g.covered_sub hx)
    rw [ite_eq_left hx] at h
    have := card_sdiff_add_card_inter (nb V c x e) (covered T)
    omega
  have hi (y) (hy : y ∈ V \ covered T) :
      (nb V c y e ∩ covered T).card ≤ (k+1) * H + 1 - (V.card - T.card) := by
    obtain ⟨hy, hyt⟩ := mem_sdiff.mp hy
    have h := g.degree_count hR hk hy
    have he := g.degree_e hR hk hy
    simp only [hyt, ↓reduceIte] at h he
    have hcard := card_le_card g.covered_sub
    rw [g.covered_card] at hcard
    rw [Nat.add_mul, one_mul]
    omega
  have h := (sum_le_sum lo).trans (g.cross_sum.le.trans (sum_le_sum hi))
  simpa only [sum_const, smul_eq_mul, card_sdiff_of_subset g.covered_sub, g.covered_card] using h

theorem after_deletions (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    (hH : 0 < H) : V.card - T.card ≤ (k+1) * H + 1 := by
  by_cases h : (V \ covered T).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨hx, hxt⟩ := mem_sdiff.mp hx
    have h := g.degree_count hR hk hx
    have he := g.degree_e hR hk hx
    simp only [hxt, ↓reduceIte] at h he
    rw [Nat.add_mul, one_mul]
    omega
  · have hs := card_sdiff_add_card_eq_card g.covered_sub
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, g.covered_card] at hs
    have hi := g.incidence hR hk
    rw [show V.card - 3 * T.card = 0 by omega, zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at hi
    rw [Nat.add_mul, one_mul]
    omega

/-- With two colours, six vertices force two full triples. -/
theorem two (hk : K.card ≤ 2) : V.card ≤ 6 ∧ (V.card = 6 → T.card = 2) := by
  have hR : TriangleRamsey 1 (2 + 1) := triangleRamsey_ramseyBound 1
  have hv := g.after_deletions hR hk (by decide)
  have ht := card_le_card g.covered_sub
  rw [g.covered_card] at ht
  have hi := g.incidence hR hk
  have : T.card ≤ 2 := by omega
  have hV : V.card ≤ 7 := by omega
  interval_cases T.card <;> interval_cases V.card <;> norm_num at hi <;> omega


/-- Each size-six neighbourhood in a colour other than e uses two
triples. This doubles the cost of its excess over five. -/
private theorem three_local (hk : K.card ≤ 3) (hx : x ∈ V) :
    2 * V.card ≤ 27 + T.card + (nb V c x e \ covered T).card +
      (if x ∈ covered T then 2 else 0) := by
  have hR : TriangleRamsey 2 (5 + 1) := triangleRamsey_ramseyBound 2
  have hother (b) (hb : b ∈ K.erase e) :
      2 * (nb V c x b).card ≤ 10 + (full T (nb V c x b)).card := by
    have hbk := mem_of_mem_erase hb
    have hh := (g.restrict hx hbk (ne_of_mem_erase hb)).two (by
      rw [card_erase_of_mem hbk]; omega)
    omega
  have h := sum_le_sum hother
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem g.mem] at h
  have he := g.degree_e hR hk hx
  have hb := g.budget hx
  have hd := g.degree_sum hx
  have hs := card_sdiff_add_card_inter (nb V c x e) (covered T)
  by_cases ht : x ∈ covered T <;> simp only [ht, ↓reduceIte] at he hb ⊢ <;> omega

private theorem three_singletons (hk : K.card ≤ 3) (hv : 17 ≤ V.card)
    (hx : x ∈ V \ covered T) :
    (V \ covered T).card < 2 * (nb V c x e \ covered T).card := by
  have hR : TriangleRamsey 2 (5 + 1) := triangleRamsey_ramseyBound 2
  have hd := g.after_deletions hR hk (by decide)
  have h := g.three_local hk (mem_sdiff.mp hx).1
  simp only [(mem_sdiff.mp hx).2, ↓reduceIte] at h
  rw [card_sdiff_of_subset g.covered_sub, g.covered_card]
  have hs := card_le_card g.covered_sub
  rw [g.covered_card] at hs
  by_cases hv' : V.card = 17
  · have hi := g.incidence hR hk
    rw [hv'] at hi
    by_cases ht : T.card ≤ 3
    · interval_cases T.card <;> norm_num at hi; omega
    · omega
  · omega

/-- A three-coloured complete graph with isolated monochromatic triangles
all of one colour has at most sixteen vertices. -/
theorem three (hk : K.card ≤ 3) : V.card ≤ 16 := by
  by_contra! hv
  have hS : (V \ covered T).Nonempty := by
    by_contra h
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < V.card by omega)
    have hlocal := g.three_local hk hx
    have hsub : V ⊆ covered T := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h)
    have he : nb V c x e ⊆ covered T := fun _ hy => hsub (nb_mem hy).2.1
    rw [sdiff_eq_empty_iff_subset.mpr he, card_empty, ite_eq_left (hsub hx)] at hlocal
    have hs := congrArg card (Subset.antisymm g.covered_sub hsub)
    rw [g.covered_card] at hs
    omega
  obtain ⟨x, hx⟩ := hS
  have h₁ := g.three_singletons hk hv hx
  have hsub (x) : nb V c x e \ covered T ⊆ V \ covered T :=
    fun _ hy => mem_sdiff.mpr ⟨(nb_mem (mem_sdiff.mp hy).1).2.1, (mem_sdiff.mp hy).2⟩
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nb V c x e \ covered T).card by omega)
  have h₂ := g.three_singletons hk hv (hsub x hy)
  have hdisj : Disjoint (nb V c x e \ covered T) (nb V c y e \ covered T) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have ht := g.e_triangle (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 (mem_sdiff.mp hz).1
      (nb_mem (mem_sdiff.mp hz').1).1.symm (nb_mem (mem_sdiff.mp hz').1).2.2
    exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨_, ht, mem_insert_self ..⟩)
  have hu := card_le_card (union_subset (hsub x) (hsub y))
  rw [card_union_of_disjoint hdisj] at hu
  omega


/-- Count neighbours in the special colour and in each of the other colours. -/
theorem step {D : ℕ} (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1)
    (ih : ∀ (W : Finset α) (L : Finset β) (S : Finset (Finset α)),
      Graph W L c e S → L.card ≤ k → W.card ≤ D) :
    V.card ≤ 2 + H + k * D := by
  rcases V.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have he := g.degree_e hR hk hx
  have hd := g.degree_sum hx
  have hb (b) (hb : b ∈ K.erase e) : (nb V c x b).card ≤ D := by
    have hbk := mem_of_mem_erase hb
    exact ih _ _ _ (g.restrict hx hbk (ne_of_mem_erase hb)) (by
      rw [card_erase_of_mem hbk]; omega)
  have hh := sum_le_sum hb
  rw [sum_const, smul_eq_mul, card_erase_of_mem g.mem] at hh
  have := Nat.mul_le_mul_right D (show K.card - 1 ≤ k by omega)
  split at he <;> omega

theorem four (hk : K.card ≤ 4) : V.card ≤ 66 :=
  g.step (k := 3) (H := 16) (D := 16) (triangleRamsey_ramseyBound 3) hk
    (fun _ _ _ h => h.three)

theorem five (hR : TriangleRamsey 4 (H + 1)) (hk : K.card ≤ 5) :
    V.card ≤ 2 + H + 4 * 66 :=
  g.step hR hk (fun _ _ _ h => h.four)

theorem five_331 (hk : K.card ≤ 5) : V.card ≤ 331 :=
  g.five (H := 65) (triangleRamsey_ramseyBound 4) hk

theorem five_325 (hR : TriangleRamsey 4 60) (hk : K.card ≤ 5) : V.card ≤ 325 :=
  g.five (H := 59) hR hk


/-- The four-colour inequality used when averaging over translations. -/
theorem four_linear (hk : K.card ≤ 4) : 5 * V.card ≤ 325 + 2 * T.card := by
  have hv := g.four hk
  by_cases hv' : V.card = 66
  · have hR : TriangleRamsey 3 (16 + 1) := triangleRamsey_ramseyBound 3
    have hd := g.after_deletions hR hk (by decide)
    have hi := g.incidence hR hk
    rw [hv'] at hi
    by_cases ht : T.card ≤ 2
    · interval_cases T.card <;> norm_num at hi; omega
    · omega
  · omega

/-- Polynomial form of the incidence bound. Write n = |V| − j and
P = 1 + (k+1)H. Moving 2Hj to the left avoids signed subtraction in
the coefficient of j. -/
theorem quadratic (hR : TriangleRamsey k (H + 1)) (hk : K.card ≤ k + 1) (hH : 0 < H) :
    (V.card - T.card) * V.card + 2 * H * T.card ≤
      (V.card - T.card) * ((k+1)*H + 1) + (4 + k*H)*T.card := by
  have h := g.incidence hR hk
  have hd := g.after_deletions hR hk hH
  have hsub := card_le_card g.covered_sub
  rw [g.covered_card] at hsub
  have h₁ := Nat.mul_le_mul_left (3 * T.card)
    (show V.card - T.card ≤ V.card - T.card - 2 - k*H + 2 + k*H by omega)
  have h₂ := congrArg (fun a => (V.card - 3 * T.card) * a)
    (Nat.sub_add_cancel hd)
  have h₃ := congrArg (fun a => a * ((k+1)*H + 1)) (Nat.sub_add_cancel hsub)
  have h₄ := congrArg (fun a => a * (V.card - T.card)) (Nat.sub_add_cancel hsub)
  have h₅ := congrArg (fun a => a * ((k+1)*H + 1))
    (Nat.sub_add_cancel (show T.card ≤ V.card by omega))
  nlinarith only [h, h₁, h₂, h₃, h₄, h₅]

end Graph

end ClassicalSchur.IsolatedTriples
