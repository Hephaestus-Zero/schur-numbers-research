import ClassicalSchur.TranslatedProjection182

/-!
# Nonconstant subgroup selectors in the 182-cycle

Task 49 in the main Schur numbers repository's
`docs/classical-schur-s6/universal-obstruction.md`, following the reduction
in `docs/audits/s6-early-witness-2026-12-17/extra-selector.md`.
The palette omits the colours of 182 and 364. If the colour of 546 remains
in the palette, it can serve as the dummy on any relaxed step.
-/

namespace ClassicalSchur.SubgroupSelector182

open Finset Translated182

variable {w : ℕ → Fin 6} {i : Fin 6} {r s : Fin 182} {H R : Finset (Fin 182)}

private def Allowed (w : ℕ → Fin 6) (r : Fin 182) (i : Fin 6) : Prop :=
  i ≠ w 182 ∧ i ≠ w 364 ∧
    (i = w 546 ∨ ∃ d, 0 < d ∧ d ≤ 546 ∧ (residue d = r ∨ residue d = -r) ∧ w d = i)

private theorem Allowed.neg (h : Allowed w r i) : Allowed w (-r) i := by
  refine ⟨h.1, h.2.1, h.2.2.imp_right ?_⟩
  rintro ⟨d, hp, hl, he, hi⟩
  exact ⟨d, hp, hl, by simpa only [neg_neg, or_comm] using he, hi⟩

/-- The two-colour argument in `universal182.md`, with the summand of
colour w(364) placed first. -/
private theorem two_colours (hw : MixedPairCore.Proper 546 w)
    {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : x+y = 182)
    (hxb : w x = w 364)
    (h : ∀ d, d = x+364 ∨ d = x+182 ∨ d = y ∨ d = y+182 → w d = w 182 ∨ w d = w 364)
    (he : w 546 = w 182 ∨ w 546 = w 364) : False := by
  have hxa : w (x+364) = w 182 :=
    (h _ (.inl rfl)).resolve_right fun e =>
      hw x 364 hx (by decide) (by omega) ⟨hxb, e.symm⟩
  have hxb' : w (x+182) = w 364 :=
    (h _ (.inr (.inl rfl))).resolve_left fun e =>
      hw (x+182) 182 (by omega) (by decide) (by omega) ⟨e, by rw [show x+182+182 = x+364 by omega, hxa]⟩
  have hya : w y = w 182 :=
    (h _ (.inr (.inr (.inl rfl)))).resolve_right fun e =>
      hw (x+182) y (by omega) hy (by omega)
        ⟨hxb'.trans e.symm, by rw [show x+182+y = 364 by omega, e]⟩
  have hyb : w (y+182) = w 364 :=
    (h _ (.inr (.inr (.inr rfl)))).resolve_left fun e =>
      hw y 182 hy (by decide) (by omega) ⟨hya, e.symm⟩
  rcases he with e | e
  · exact hw (x+364) y (by omega) hy (by omega)
      ⟨hxa.trans hya.symm, by rw [show x+364+y = 546 by omega, hya, e]⟩
  · exact hw (x+182) (y+182) (by omega) (by omega) (by omega)
      ⟨hxb'.trans hyb.symm, by rw [show x+182+(y+182) = 546 by omega, hyb, e]⟩

private theorem available (hw : MixedPairCore.Proper 546 w) (hr : r ≠ 0) :
    ∃ i, Allowed w r i := by
  by_contra h
  have he : w 546 = w 182 ∨ w 546 = w 364 := by
    by_contra! he
    exact h ⟨_, he.1, he.2, .inl rfl⟩
  have hcol (d : ℕ) (hp : 0 < d) (hl : d ≤ 546)
      (hd : residue d = r ∨ residue d = -r) : w d = w 182 ∨ w d = w 364 := by
    by_contra! hn
    exact h ⟨_, hn.1, hn.2, .inr ⟨d, hp, hl, hd, rfl⟩⟩
  let x := r.val
  let y := 182 - x
  have hx : 0 < x := Nat.pos_of_ne_zero (fun e => hr (Fin.ext e))
  have hy : 0 < y := by unfold y x; omega
  have hs : x+y = 182 := by unfold y x; omega
  have hh (d : ℕ) (hd : d = x ∨ d = x+182 ∨ d = x+364 ∨ d = y ∨ d = y+182 ∨ d = y+364) :
      w d = w 182 ∨ w d = w 364 := by
    apply hcol d (by omega) (by omega)
    rw [Fin.ext_iff, Fin.ext_iff (a := residue d) (b := -r), Fin.val_neg, ite_eq_right hr]
    change d % 182 = r.val ∨ d % 182 = 182 - r.val
    unfold y x at hd
    omega
  rcases hh x (.inl rfl) with ha | hb
  · have hb := (hh y (by tauto)).resolve_left fun e =>
      hw x y hx hy (by omega) ⟨ha.trans e.symm, by rw [hs, e]⟩
    exact two_colours hw hy hx (by omega) hb (fun d hd => hh d (by tauto)) he
  · exact two_colours hw hx hy hs hb (fun d hd => hh d (by tauto)) he

private theorem majority_allowed (hw : MixedPairCore.Proper 546 w)
    (h : r ∈ majority w i) : Allowed w r i := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (lifts w i r).card from
    lt_of_lt_of_le (by decide) (mem_majority.mp h))
  obtain ⟨hp, _, hc, hi⟩ := mem_lifts.mp hx
  exact ⟨(two_good hw h h (d := 182) (by decide) (by decide) (by exact add_zero r)).symm,
    (two_good hw h h (d := 364) (by decide) (by decide) (by exact add_zero r)).symm,
    .inr ⟨x.val, hp, by omega, .inl hc, hi⟩⟩

private theorem outside_pair (hH : 4 < H.card) (x : Fin 182) :
    ∃ y ∈ H, y ≠ 0 ∧ y ≠ x ∧ y ≠ -x := by
  by_contra! hn
  have hs : H ⊆ {0, x, -x} := by
    intro y hy
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr fun h => or_iff_not_imp_left.mpr (hn y hy h)
  have hc := (card_le_card hs).trans (card_insert_le _ _)
  have hd := card_insert_le x ({-x} : Finset (Fin 182))
  rw [card_singleton] at hd
  omega

/-- If one colour sufficed on every nonzero internal step, the lifts
of H would use at most that colour and the two excluded colours. -/
private theorem alternative (hw : MixedPairCore.Proper 546 w)
    (hH : 4 < H.card) (hsub : ∀ x ∈ H, ∀ y ∈ H, y-x ∈ H) (c : Fin 6) :
    ∃ x ∈ H, x ≠ 0 ∧ ∃ i, Allowed w x i ∧ i ≠ c := by
  by_contra! hn
  obtain ⟨z, hz, hz0, _⟩ := outside_pair hH 0
  apply hH.not_ge
  apply FiveResidues.card_le_four hw (K := {w 182, w 364, c})
  · have h := card_insert_le (w 182) ({w 364, c} : Finset (Fin 6))
    have h' := card_insert_le (w 364) ({c} : Finset (Fin 6))
    rw [card_singleton] at h'
    omega
  intro x hx d hp hl hy
  simp only [mem_insert, mem_singleton]
  by_cases ha : w d = w 182
  · exact .inl ha
  by_cases hb : w d = w 364
  · exact .inr (.inl hb)
  apply Or.inr
  apply Or.inr
  have hd : residue d ∈ H := by
    simpa only [add_sub_cancel_left] using hsub x hx (x + residue d) hy
  by_cases h0 : residue d = 0
  · have hd0 : d % 182 = 0 := congrArg Fin.val h0
    rcases (show d = 182 ∨ d = 364 ∨ d = 546 by omega) with rfl | rfl | rfl
    · exact (ha rfl).elim
    · exact (hb rfl).elim
    · exact hn z hz hz0 _ ⟨ha, hb, .inl rfl⟩
  exact hn _ hd h0 _ ⟨ha, hb, .inr ⟨d, hp, hl, .inl rfl, rfl⟩⟩

private def Valid (w : ℕ → Fin 6) (R : Finset (Fin 182)) (r : Fin 182) (i : Fin 6) : Prop :=
  r ≠ 0 → Allowed w r i ∧ (r ∉ R → r ∈ majority w i)

private theorem first_choice (hw : MixedPairCore.Proper 546 w)
    (hR : ∀ x ∈ R, -x ∈ R) (hg : ∀ x ∉ R, x ∈ good w) :
    ∃ f : Fin 182 → Fin 6, (∀ x, f (-x) = f x) ∧ ∀ x, Valid w R x (f x) := by
  have hh (x : Fin 182) : ∃ i, Valid w R x i := by
    by_cases hx : x = 0
    · exact ⟨0, fun h => (h hx).elim⟩
    by_cases hr : x ∈ R
    · obtain ⟨i, hi⟩ := available hw hx
      exact ⟨i, fun _ => ⟨hi, fun hn => (hn hr).elim⟩⟩
    obtain ⟨i, hi⟩ := mem_good.mp (hg x hr)
    exact ⟨i, fun _ => ⟨majority_allowed hw hi, fun _ => hi⟩⟩
  choose f hf using hh
  refine ⟨fun x => f (min x (-x)), fun x => by simp only [neg_neg, min_comm], ?_⟩
  intro x
  change Valid w R x (f (min x (-x)))
  rcases le_total x (-x) with h | h
  · rw [min_eq_left h]
    exact hf x
  rw [min_eq_right h]
  intro hx
  obtain ⟨ha, hm⟩ := hf (-x) (neg_ne_zero.mpr hx)
  refine ⟨by simpa only [neg_neg] using ha.neg, fun hr => ?_⟩
  have hn : -x ∉ R := fun he => hr (by simpa using hR _ he)
  simpa only [neg_neg] using majority_neg (hm hn)

/-- The internal colours differ on two nonzero steps. -/
def Nonconstant {α : Type} (H : Finset (Fin 182)) (f : Fin 182 → α) : Prop :=
  ∃ x ∈ H, x ≠ 0 ∧ ∃ y ∈ H, y ≠ 0 ∧ f x ≠ f y

private theorem choose_nonconstant (hw : MixedPairCore.Proper 546 w)
    (hH : 4 < H.card) (hsub : ∀ x ∈ H, ∀ y ∈ H, y-x ∈ H)
    (hin : H ⊆ R) (hR : ∀ x ∈ R, -x ∈ R) (hg : ∀ x ∉ R, x ∈ good w) :
    ∃ f : Fin 182 → Fin 6, (∀ x, f (-x) = f x) ∧ (∀ x, Valid w R x (f x)) ∧
      Nonconstant H f := by
  obtain ⟨f, hs, hf⟩ := first_choice hw hR hg
  by_cases hn : Nonconstant H f
  · exact ⟨f, hs, hf, hn⟩
  obtain ⟨z, hz, hz0, _⟩ := outside_pair hH 0
  obtain ⟨x, hx, hx0, i, hi, hne⟩ := alternative hw hH hsub (f z)
  obtain ⟨y, hy, hy0, hyx, hyx'⟩ := outside_pair hH x
  have he : f y = f z := by
    by_contra hd
    exact hn ⟨y, hy, hy0, z, hz, hz0, hd⟩
  let g (r : Fin 182) := if r = x ∨ r = -x then i else f r
  refine ⟨g, ?_, ?_, x, hx, hx0, y, hy, hy0, ?_⟩
  · intro r
    simp only [g, neg_eq_iff_eq_neg, neg_neg, hs, or_comm]
  · intro r
    unfold g
    split
    · rename_i hr
      rcases hr with rfl | rfl
      · exact fun _ => ⟨hi, fun h => (h (hin hx)).elim⟩
      · exact fun _ => ⟨hi.neg, fun h => (h (hR _ (hin hx))).elim⟩
    · exact hf r
  · simpa [g, hyx, hyx', he] using hne

private theorem rename_palette (hw : MixedPairCore.Proper 546 w) :
    ∃ g : Fin 6 → Fin 4, ∀ x y i j, Allowed w x i → Allowed w y j → g i = g j → i = j := by
  have hne : w 364 ≠ w 182 := fun e => hw 182 182 (by decide) (by decide) (by decide)
    ⟨rfl, e.symm⟩
  let P := (univ.erase (w 182)).erase (w 364)
  have hP : P.card = 4 := by
    simp only [P, card_erase_of_mem (show w 364 ∈ univ.erase (w 182) by simp [hne]),
      card_erase_of_mem (mem_univ (w 182)), card_univ, Fintype.card_fin]
  let e := P.equivFinOfCardEq hP
  let g (i : Fin 6) := if h : i ∈ P then e ⟨i, h⟩ else 0
  refine ⟨g, ?_⟩
  intro x y i j hi hj he
  have h1 : i ∈ P := by simp [P, hi.1, hi.2.1]
  have h2 : j ∈ P := by simp [P, hj.1, hj.2.1]
  simp only [g, dite_eq_left h1, dite_eq_left h2] at he
  exact congrArg Subtype.val (e.injective he)

private theorem forbids (hw : MixedPairCore.Proper 546 w)
    (hr : r ∈ majority w i) (hs : s ∈ majority w i) (ha : Allowed w (s-r) i) : False := by
  rcases ha.2.2 with he | ⟨d, hp, hl, hd, hi⟩
  · exact two_good hw hr hr (d := 546) (by decide) le_rfl (add_zero r) he.symm
  rcases hd with he | he
  · exact two_good hw hr hs hp hl (by rw [he]; abel) hi
  · exact two_good hw hs hr hp hl (by rw [he]; abel) hi

/-- A folded colouring. Put the common endpoint of any two unrelaxed
edges at zero. The opposite edge then has step y−x. Vertices must be
distinct, but the two folded labels may coincide. -/
structure Selector (H R : Finset (Fin 182)) (f : Fin 182 → Fin 4) : Prop where
  symm : ∀ x, f (-x) = f x
  varies : Nonconstant H f
  triangle : ∀ x ∉ R, ∀ y ∉ R, x ≠ y → f x = f y → f (y-x) ≠ f x

/-- The task 49 reduction, for any subgroup with more than four elements.
The relaxed set R contains the subgroup, is closed under negation, and
covers every step without a matched majority. -/
theorem exists_selector (hw : MixedPairCore.Proper 546 w)
    (hH : 4 < H.card) (hsub : ∀ x ∈ H, ∀ y ∈ H, y-x ∈ H)
    (hin : H ⊆ R) (hR : ∀ x ∈ R, -x ∈ R) (hg : ∀ x ∉ R, x ∈ good w) :
    ∃ f, Selector H R f := by
  obtain ⟨f, hs, hf, hx⟩ := choose_nonconstant hw hH hsub hin hR hg
  obtain ⟨g, hg'⟩ := rename_palette hw
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < H.card by omega)
  have h0 : (0 : Fin 182) ∈ R := hin (by simpa using hsub _ hz _ hz)
  refine ⟨fun x => g (f x), fun r => congrArg g (hs r), ?_, ?_⟩
  · obtain ⟨x, hx, hx0, y, hy, hy0, hne⟩ := hx
    exact ⟨x, hx, hx0, y, hy, hy0,
      fun he => hne (hg' _ _ _ _ (hf _ hx0).1 (hf _ hy0).1 he)⟩
  · intro x hx y hy hne he hd
    obtain ⟨ax, mx⟩ := hf x (ne_of_mem_of_not_mem h0 hx).symm
    obtain ⟨ay, my⟩ := hf y (ne_of_mem_of_not_mem h0 hy).symm
    have ad := (hf (y-x) (sub_ne_zero.mpr hne.symm)).1
    have hxy := hg' _ _ _ _ ax ay he
    have hdx := hg' _ _ _ _ ad ax hd
    exact forbids hw (mx hx) (hxy.symm ▸ my hy) (hdx ▸ ad)

/-- One representative of each exterior, noncentral sign pair. -/
def exterior (H : Finset (Fin 182)) : Finset (Fin 182) :=
  univ.filter fun x => 0 < x.val ∧ x.val < 91 ∧ x ∉ H

/-- Relax H, the antipode, and both signs of the exceptional steps. -/
def relaxed (H E : Finset (Fin 182)) : Finset (Fin 182) :=
  H ∪ {91} ∪ E ∪ E.image Neg.neg

/-- The full negative-search obligation, before taking orbits. -/
def NoSelectors (H : Finset (Fin 182)) : Prop :=
  ∀ E ⊆ exterior H, E.card = 3 → ¬ ∃ f, Selector H (relaxed H E) f

/-- Fewer than four deficiencies would give a selector for one of the
three-exception cases, padding the deficient set if necessary. -/
theorem four_exterior (hw : MixedPairCore.Proper 546 w)
    (hH : 4 < H.card) (hsub : ∀ x ∈ H, ∀ y ∈ H, y-x ∈ H)
    (he : 3 ≤ (exterior H).card) (hn : NoSelectors H) :
    4 ≤ (deficientPairs (good w) \ H).card := by
  by_contra! h
  have hs : deficientPairs (good w) \ H ⊆ exterior H := by
    intro x hx
    obtain ⟨hd, hh⟩ := mem_sdiff.mp hx
    obtain ⟨_, hp, hl, _⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_univ _, hp, hl, hh⟩
  obtain ⟨E, hE, hEs, hEc⟩ := exists_subsuperset_card_eq hs (show _ ≤ 3 by omega) he
  apply hn E hEs hEc
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < H.card by omega)
  have hz0 : (0 : Fin 182) ∈ H := by simpa using hsub _ hz _ hz
  have hneg (x : Fin 182) (hx : x ∈ H) : -x ∈ H := by simpa using hsub _ hx _ hz0
  apply exists_selector hw hH hsub
  · exact fun x hx => mem_union_left _ (mem_union_left _ (mem_union_left _ hx))
  · intro x hx
    simp only [relaxed, mem_union, mem_singleton] at hx ⊢
    rcases hx with ((hx | rfl) | hx) | hx
    · exact .inl (.inl (.inl (hneg x hx)))
    · exact .inl (.inl (.inr (by decide)))
    · exact .inr (mem_image_of_mem _ hx)
    · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact .inl (.inr (by simpa using hy))
  intro x hx
  simp only [relaxed, mem_union, mem_singleton, not_or] at hx
  obtain ⟨⟨⟨hh, h91⟩, hxE⟩, hnE⟩ := hx
  have hx0 : x ≠ 0 := fun e => hh (e ▸ hz0)
  have hxp : 0 < x.val := Nat.pos_of_ne_zero (fun e => hx0 (Fin.ext e))
  have hxc : x.val ≠ 91 := fun e => h91 (Fin.ext e)
  by_contra hg
  have hng : -x ∉ good w := fun he => hg (by simpa using good_neg w _ he)
  rcases lt_or_ge x.val 91 with hlt | hge
  · exact hxE (hE (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxp, hlt, hg, hng⟩, hh⟩))
  · apply hnE
    refine mem_image.mpr ⟨-x, hE (mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨mem_univ _, ?_, ?_, hng, by simpa using hg⟩, ?_⟩), neg_neg x⟩
    · rw [Fin.val_neg, ite_eq_right hx0]
      omega
    · rw [Fin.val_neg, ite_eq_right hx0]
      omega
    · exact fun he => hh (by simpa using hneg _ he)

/-- The subgroup of steps divisible by m, for m dividing 182. -/
def multiples (m : ℕ) : Finset (Fin 182) := univ.filter fun x => x.val % m = 0

/-- Conditional task 49 conclusion for the order-13 subgroup. -/
theorem four_outside_multiples14 (hw : MixedPairCore.Proper 546 w)
    (hn : NoSelectors (multiples 14)) :
    4 ≤ (deficientPairs (good w) \ multiples 14).card := by
  apply four_exterior hw (by decide +kernel) _ (by decide +kernel) hn
  simp only [multiples, mem_filter, mem_univ, true_and, Fin.val_sub]
  intros
  omega

/-- Conditional task 49 conclusion for the order-14 subgroup. -/
theorem four_outside_multiples13 (hw : MixedPairCore.Proper 546 w)
    (hn : NoSelectors (multiples 13)) :
    4 ≤ (deficientPairs (good w) \ multiples 13).card := by
  apply four_exterior hw (by decide +kernel) _ (by decide +kernel) hn
  simp only [multiples, mem_filter, mem_univ, true_and, Fin.val_sub]
  intros
  omega

/-- To cover E by a representative T, give a cyclic automorphism taking
the internal steps onto themselves and the unrelaxed steps for T to
unrelaxed steps for E. The automorphism acts on the selector alone. -/
def OrbitCover (H : Finset (Fin 182)) (reps : Finset (Finset (Fin 182))) : Prop :=
  ∀ E ⊆ exterior H, E.card = 3 → ∃ T ∈ reps, ∃ e : Fin 182 ≃+ Fin 182,
    (∀ x, e x ∈ H ↔ x ∈ H) ∧ (∀ x ∉ relaxed H T, e x ∉ relaxed H E)

/-- Separate finite obligation for the negative certificates. -/
def Negative (H : Finset (Fin 182)) (reps : Finset (Finset (Fin 182))) : Prop :=
  ∀ T ∈ reps, ¬ ∃ f, Selector H (relaxed H T) f

/-- Pulling a selector back along a cyclic automorphism reduces the full
search to two independent checks on the same representative set. -/
theorem noSelectors_of_cover {reps : Finset (Finset (Fin 182))}
    (hc : OrbitCover H reps) (hn : Negative H reps) : NoSelectors H := by
  rintro E he h3 ⟨f, hf⟩
  obtain ⟨T, ht, e, hh, hr⟩ := hc E he h3
  apply hn T ht
  refine ⟨fun x => f (e x), ?_, ?_, ?_⟩
  · intro x
    simp only [map_neg, hf.symm]
  · obtain ⟨x, hx, hx0, y, hy, hy0, hne⟩ := hf.varies
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact ⟨a, (hh _).mp hx, fun h => hx0 (by rw [h, map_zero]),
      b, (hh _).mp hy, fun h => hy0 (by rw [h, map_zero]), hne⟩
  · intro x hx y hy hne heq
    simpa only [map_sub] using hf.triangle _ (hr _ hx) _ (hr _ hy) (e.injective.ne hne) heq

end ClassicalSchur.SubgroupSelector182
