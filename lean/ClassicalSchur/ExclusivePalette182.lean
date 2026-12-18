import ClassicalSchur.TranslatedProjection182

/-!
# Exclusive lift palettes in the 182-cycle

Task 63 of `docs/classical-schur-s6/universal-obstruction.md` in the main
Schur numbers repository. The counting argument and the 65,160 threshold
come from `docs/audits/s6-early-witness-2026-12-17/diagonal182.md`.
-/

namespace ClassicalSchur.Translated182

open Finset

variable {A B C : Finset (Fin 182)}

private theorem shifted_disjoint (h : Disjoint A B) (u : Fin 182) :
    Disjoint (shift A u) (shift B u) := by
  rw [disjoint_left] at h ⊢
  exact fun x hx hy => h (mem_shift.mp hx) (mem_shift.mp hy)

/-- A sum over the two independent shifts counts each ordered triple once. -/
theorem total_triple_overlap (A B C : Finset (Fin 182)) :
    ∑ u : Fin 182, ∑ v : Fin 182, (A ∩ shift B u ∩ shift C v).card =
      A.card * B.card * C.card := by
  simp_rw [total_overlap]
  rw [← sum_mul, total_overlap]

/-- Only the 181 times 180 ordered pairs of distinct nonzero shifts can contribute. -/
theorem triple_product_le (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) (m : ℕ)
    (hcap : ∀ u v, (A ∩ shift B u ∩ shift C v).card ≤ m) :
    A.card * B.card * C.card ≤ 181 * 180 * m := by
  let S : Finset (Fin 182) := univ.erase 0
  have hS : S.card = 181 := by simp [S]
  have hz : A ∩ shift B 0 = ∅ := by simpa using disjoint_iff_inter_eq_empty.mp hab
  rw [← total_triple_overlap]
  calc
    _ = ∑ u ∈ S, ∑ v : Fin 182, (A ∩ shift B u ∩ shift C v).card := by
      symm
      apply sum_subset (subset_univ _)
      intro u _ hu
      have hu0 : u = 0 := by simpa [S] using hu
      rw [hu0]
      simp only [hz, empty_inter, card_empty, sum_const_zero]
    _ ≤ ∑ _u ∈ S, 180 * m := by
      apply sum_le_sum
      intro u hu
      have hSu : (S.erase u).card = 180 := by rw [card_erase_of_mem hu, hS]
      have hCu : A ∩ shift B u ∩ shift C u = ∅ := by
        rw [inter_assoc, disjoint_iff_inter_eq_empty.mp (shifted_disjoint hbc u), inter_empty]
      have hCz : A ∩ shift B u ∩ shift C 0 = ∅ := by
        rw [inter_right_comm, shift_zero, disjoint_iff_inter_eq_empty.mp hac, empty_inter]
      calc
        _ = ∑ v ∈ S.erase u, (A ∩ shift B u ∩ shift C v).card := by
          symm
          apply sum_subset (subset_univ _)
          intro v _ hv
          by_cases he : v = u
          · simp [he, hCu]
          · have hv0 : v = 0 := by simpa [mem_erase, S, he] using hv
            rw [hv0, hCz, card_empty]
        _ ≤ ∑ _v ∈ S.erase u, m := sum_le_sum fun v _ => hcap u v
        _ = 180 * m := by simp [hSu]
    _ = 181 * 180 * m := by simpa [hS] using (Nat.mul_assoc 181 180 m).symm

variable {w : ℕ → Fin 6}

/-- Every lift of either sign of `r` has its colour in `K`. -/
def LiftPalette (w : ℕ → Fin 6) (r : Fin 182) (K : Finset (Fin 6)) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 546 → (residue d = r ∨ residue d = -r) → w d ∈ K

theorem LiftPalette.neg {r : Fin 182} {K : Finset (Fin 6)}
    (h : LiftPalette w r K) : LiftPalette w (-r) K := by
  intro d hd hd' hs
  apply h d hd hd'
  rw [neg_neg, or_comm] at hs
  exact hs

private theorem liftPalette_difference {X : Finset (Fin 182)} {K : Finset (Fin 6)}
    (hp : Palette w X K) {x y : Fin 182} (hx : x ∈ X) (hy : y ∈ X) :
    LiftPalette w (y - x) K := by
  intro d hd hd' h
  rcases h with h | h
  · exact hp x hx d hd hd' (by rw [h]; simpa)
  · exact hp y hy d hd hd' (by rw [h]; simpa)

private theorem majority_intersection_palette (hw : MixedPairCore.Proper 546 w)
    (i j k : Fin 6) (u v : Fin 182) :
    Palette w (majority w i ∩ shift (majority w j) u ∩ shift (majority w k) v)
      ({i, j, k}ᶜ) := by
  intro x hx d hd hd' hy
  obtain ⟨⟨hxi, hxj⟩, hxk⟩ := mem_inter.mp hx |>.imp_left mem_inter.mp
  obtain ⟨⟨hyi, hyj⟩, hyk⟩ := mem_inter.mp hy |>.imp_left mem_inter.mp
  have hi := two_good hw hxi hyi hd hd' rfl
  have hj := two_good hw (mem_shift.mp hxj) (mem_shift.mp hyj) hd hd' (by abel)
  have hk := two_good hw (mem_shift.mp hxk) (mem_shift.mp hyk) hd hd' (by abel)
  simpa using ⟨hi, hj, hk⟩

/-- If the terminal colour occurs at a special site, the two special colours
cannot cover all lifts of a nonzero signed step. -/
theorem not_two_colour_liftPalette (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364) {r : Fin 182} (hr : r ≠ 0) :
    ¬ LiftPalette w r {w 182, w 364} := by
  intro h
  let x := r.val
  let y := 182 - x
  have hx : 0 < x := Fin.pos_iff_ne_zero.mpr hr
  have hx' : x < 182 := r.isLt
  have hy : 0 < y := by dsimp [y]; omega
  have hxy : x + y = 182 := by dsimp [y]; omega
  have hres (t : ℕ) (ht : t = x ∨ t = y) (a : ℕ) (ha : a < 3) :
      w (t + a * 182) = w 182 ∨ w (t + a * 182) = w 364 := by
    have htpos : 0 < t := by rcases ht with rfl | rfl <;> assumption
    have htlt : t < 182 := by rcases ht with rfl | rfl <;> omega
    have ha' : t + a * 182 ≤ 546 := by omega
    have he : residue (t + a * 182) = r ∨ residue (t + a * 182) = -r := by
      rcases ht with rfl | rfl
      · left
        apply Fin.ext
        change (x + a * 182) % 182 = x
        omega
      · right
        apply Fin.ext
        rw [Fin.val_neg, ite_eq_right hr]
        change (y + a * 182) % 182 = y
        omega
    simpa only [mem_insert, mem_singleton] using h _ (by omega) ha' he
  have hsite (t a : ℕ) (ht : t = x ∨ t = y) (ha : a < 3) :
      w (t + 182 * a) = w 182 ∨ w (t + 182 * a) = w 364 := by
    rw [Nat.mul_comm 182 a]
    exact hres t ht a ha
  have impossible (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u + v = 182)
      (hU : u = x ∨ u = y) (hV : v = x ∨ v = y) (huB : w u = w 364) : False := by
    have hu2 : w (u + 364) = w 182 := by
      have hchoices := hsite u 2 hU (by decide)
      rcases hchoices with hA | hB
      · exact hA
      · exact (hw u 364 hu (by decide) (by omega) ⟨huB, hB.symm⟩).elim
    have hu1 : w (u + 182) = w 364 := by
      have hchoices := hsite u 1 hU (by decide)
      rcases hchoices with hA | hB
      · exact (hw (u + 182) 182 (by omega) (by decide) (by omega) ⟨hA, by
          rw [show u + 182 + 182 = u + 364 by omega, hu2]⟩).elim
      · exact hB
    have hvA : w v = w 182 := by
      have hchoices := hsite v 0 hV (by decide)
      simp only [Nat.mul_zero, add_zero] at hchoices
      rcases hchoices with hA | hB
      · exact hA
      · exact (hw (u + 182) v (by omega) hv (by omega) ⟨hu1.trans hB.symm, by
          rw [show u + 182 + v = 364 by omega, hB]⟩).elim
    have hv1 : w (v + 182) = w 364 := by
      have hchoices := hsite v 1 hV (by decide)
      rcases hchoices with hA | hB
      · exact (hw v 182 hv (by decide) (by omega) ⟨hvA, hA.symm⟩).elim
      · exact hB
    rcases hL with hA | hB
    · exact hw (u + 364) v (by omega) hv (by omega) ⟨hu2.trans hvA.symm, by
        rw [show u + 364 + v = 546 by omega, hA, hvA]⟩
    · exact hw (u + 182) (v + 182) (by omega) (by omega) (by omega)
        ⟨hu1.trans hv1.symm, by rw [show u + 182 + (v + 182) = 546 by omega, hB, hv1]⟩
  have hX := hsite x 0 (Or.inl rfl) (by decide)
  have hY := hsite y 0 (Or.inr rfl) (by decide)
  simp only [Nat.mul_zero, add_zero] at hX hY
  rcases hX with hXA | hXB
  · rcases hY with hYA | hYB
    · exact hw x y hx hy (by omega) ⟨hXA.trans hYA.symm, by rw [hxy, hYA]⟩
    · exact impossible y x hy hx (by omega) (Or.inr rfl) (Or.inl rfl) hYB
  · exact impossible x y hx hy hxy (Or.inl rfl) (Or.inr rfl) hXB

private theorem majority_eq_palette_colour (hw : MixedPairCore.Proper 546 w)
    {r : Fin 182} {i k : Fin 6} (hr : r ∈ majority w i)
    (hp : LiftPalette w r {w 182, w 364, k}) : i = k := by
  have h182 : w 182 ≠ i := two_good hw hr hr (by decide) (by decide)
    (show r + 0 = r from add_zero r)
  have h364 : w 364 ≠ i := two_good hw hr hr (by decide) (by decide)
    (show r + 0 = r from add_zero r)
  obtain ⟨d, hd⟩ := card_pos.mp ((by decide : 0 < 2).trans_le (mem_majority.mp hr))
  obtain ⟨hd0, _, hdr, hdi⟩ := mem_lifts.mp hd
  have h := hp d.val hd0 (by omega) (Or.inl hdr)
  rw [hdi, mem_insert, mem_insert, mem_singleton] at h
  exact h.resolve_left (Ne.symm h182) |>.resolve_left (Ne.symm h364)

/-- Two different good neighbours of one vertex cannot occur in this palette. -/
theorem exclusive_good_matching (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364) {X : Finset (Fin 182)} {k : Fin 6}
    (hp : Palette w X {w 182, w 364, k}) {x y z : Fin 182}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hyz : y ≠ z)
    (hxy : y - x ∈ good w) (hxz : z - x ∈ good w) : False := by
  obtain ⟨i, hi⟩ := mem_good.mp hxy
  obtain ⟨j, hj⟩ := mem_good.mp hxz
  have hik := majority_eq_palette_colour hw hi (liftPalette_difference hp hx hy)
  have hjk := majority_eq_palette_colour hw hj (liftPalette_difference hp hx hz)
  subst i
  subst j
  apply not_two_colour_liftPalette hw hL (sub_ne_zero.mpr hyz.symm)
  intro d hd hd' he
  have hk : w d ≠ k := by
    rcases he with he | he
    · exact two_good hw hi hj hd hd' (by rw [he]; abel)
    · exact two_good hw hj hi hd hd' (by rw [he]; abel)
  have h := liftPalette_difference hp hy hz d hd hd' he
  simp only [mem_insert, mem_singleton] at h ⊢
  rcases h with h182 | h364 | heq
  · exact Or.inl h182
  · exact Or.inr h364
  · exact (hk heq).elim

private theorem good_of_no_noncentral_deficiency {K : Finset (Fin 6)}
    (h : ¬ ∃ d : Fin 182, 0 < d.val ∧ d.val < 91 ∧ DeficientLabel w d.val ∧
      LiftPalette w d K) {r : Fin 182} (hr : r ≠ 0) (hr91 : r ≠ 91)
    (hp : LiftPalette w r K) : r ∈ good w := by
  have hrpos : 0 < r.val := Fin.pos_iff_ne_zero.mpr hr
  have hrlt : r.val < 182 := r.isLt
  have hrne : r.val ≠ 91 := fun he => hr91 (Fin.ext he)
  have hfold (d : Fin 182) (hd0 : 0 < d.val) (hd91 : d.val < 91)
      (hd : LiftPalette w d K) : d ∈ good w := by
    by_contra hn
    have hn' : -d ∉ good w := fun he => hn (by simpa using good_neg w (-d) he)
    have hm : d ∈ deficientPairs (good w) := mem_filter.mpr ⟨mem_univ _, hd0, hd91, hn, hn'⟩
    exact h ⟨d, hd0, hd91, deficient_of_missing hm, hd⟩
  by_cases hsmall : r.val < 91
  · exact hfold r hrpos hsmall hp
  · have he : (-r).val = 182 - r.val := by rw [Fin.val_neg, ite_eq_right hr]
    have hg := hfold (-r) (by omega) (by omega) hp.neg
    simpa using good_neg w (-r) hg

/-- With no noncentral deficient step in the palette, three vertices would
give two incident good edges, since antipodal edges form a matching. -/
theorem exclusive_palette_card_le_two (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364) {X : Finset (Fin 182)} {k : Fin 6}
    (hp : Palette w X {w 182, w 364, k})
    (h : ¬ ∃ d : Fin 182, 0 < d.val ∧ d.val < 91 ∧ DeficientLabel w d.val ∧
      LiftPalette w d {w 182, w 364, k}) : X.card ≤ 2 := by
  by_contra! hcard
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp hcard
  have good_edge (a b : Fin 182) (ha : a ∈ X) (hb : b ∈ X)
      (hne : a ≠ b) (hn91 : b - a ≠ 91) : b - a ∈ good w :=
    good_of_no_noncentral_deficiency h (sub_ne_zero.mpr hne.symm) hn91
      (liftPalette_difference hp ha hb)
  by_cases hxy91 : y - x = 91
  · have hxz91 : z - x ≠ 91 := fun he => hyz (sub_left_injective (hxy91.trans he.symm))
    have hyz91 : z - y ≠ 91 := by
      intro he
      apply hxz
      apply sub_eq_zero.mp
      calc
        x - z = -((y - x) + (z - y)) := by abel
        _ = 0 := by rw [hxy91, he]; decide
    have hzx := good_edge x z hx hz hxz hxz91
    have hzy := good_edge y z hy hz hyz hyz91
    apply exclusive_good_matching hw hL hp hz hx hy hxy
    · simpa [neg_sub] using good_neg w (z - x) hzx
    · simpa [neg_sub] using good_neg w (z - y) hzy
  · have hyx := good_edge x y hx hy hxy hxy91
    by_cases hxz91 : z - x = 91
    · have hyz91 : z - y ≠ 91 := fun he => hxy
        (sub_right_injective (hxz91.trans he.symm))
      exact exclusive_good_matching hw hL hp hy hx hz hxz
        (by simpa [neg_sub] using good_neg w (y - x) hyx) (good_edge y z hy hz hyz hyz91)
    · exact exclusive_good_matching hw hL hp hx hy hz hyz hyx (good_edge x z hx hz hxz hxz91)

/-- A product above 65,160 supplies a noncentral deficient label whose full
lift palette is contained in the two special colours and the fourth colour. -/
theorem exclusive_palette_witness (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364) {i j k l : Fin 6}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : ({i, j, k}ᶜ : Finset (Fin 6)) = {w 182, w 364, l})
    (hprod : 65160 < (majority w i).card * (majority w j).card * (majority w k).card) :
    ∃ d : Fin 182, 0 < d.val ∧ d.val < 91 ∧ DeficientLabel w d.val ∧
      LiftPalette w d {w 182, w 364, l} := by
  by_contra h
  have hb := triple_product_le (majority_disjoint hij) (majority_disjoint hik)
    (majority_disjoint hjk) 2 (fun u v => by
      have hp := majority_intersection_palette hw i j k u v
      rw [hc] at hp
      exact exclusive_palette_card_le_two hw hL hp h)
  exact (not_lt_of_ge hb) hprod

/-- A nonzero label cannot witness the palette bound for two different fourth colours. -/
theorem exclusive_liftPalettes_disjoint (hw : MixedPairCore.Proper 546 w)
    (hL : w 546 = w 182 ∨ w 546 = w 364) {r : Fin 182} (hr : r ≠ 0)
    {k l : Fin 6} (hkl : k ≠ l) (hk : LiftPalette w r {w 182, w 364, k})
    (hl : LiftPalette w r {w 182, w 364, l}) : False := by
  apply not_two_colour_liftPalette hw hL hr
  intro d hd hd' he
  have h₁ := hk d hd hd' he
  have h₂ := hl d hd hd' he
  simp only [mem_insert, mem_singleton] at h₁ h₂ ⊢
  rcases h₁ with hA | hB | hK
  · exact Or.inl hA
  · exact Or.inr hB
  · rcases h₂ with hA | hB | hL'
    · exact Or.inl hA
    · exact Or.inr hB
    · exact (hkl (hK.symm.trans hL')).elim

end ClassicalSchur.Translated182
