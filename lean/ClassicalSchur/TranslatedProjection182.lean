import ClassicalSchur.FiveResidues
import ClassicalSchur.Translated182
import ClassicalSchur.SevenColumnGeometry
import ClassicalSchur.Ramsey

/-!
# Majority projection of a proper word through 546

The two-good rule of `universal182.md` and its use in `translated182.md`
in the main repository's `docs/audits/s6-early-witness-2026-12-17/`.
-/

namespace ClassicalSchur.Translated182

open Finset SevenColumnGeometry

variable {w : ℕ → Fin 6} {i j k : Fin 6} {r s : Fin 182}

/-- The matched lifts of one colour and residue. -/
def lifts (w : ℕ → Fin 6) (i : Fin 6) (r : Fin 182) : Finset (Fin 546) :=
  (actualMatched w).filter fun x => column x = r ∧ w x.val = i

theorem mem_lifts {x : Fin 546} :
    x ∈ lifts w i r ↔ 0 < x.val ∧ w x.val = w (546 - x.val) ∧ column x = r ∧ w x.val = i := by
  simp [lifts, actualMatched, and_assoc]

/-- At least two of the three lifts are matched in the chosen colour. -/
def majority (w : ℕ → Fin 6) (i : Fin 6) : Finset (Fin 182) :=
  univ.filter fun r => 2 ≤ (lifts w i r).card

@[simp] theorem mem_majority : r ∈ majority w i ↔ 2 ≤ (lifts w i r).card := by
  simp [majority]

private theorem add_column (x t : Fin 546) :
    column (x + t) = column x + column t := by
  apply Fin.ext
  simp only [column, Fin.val_add]
  omega

private theorem neg_column (x : Fin 546) : column (-x) = -column x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← add_column, neg_add_cancel]
  rfl

theorem majority_neg (hr : r ∈ majority w i) : -r ∈ majority w i := by
  have hs : (lifts w i r).image Neg.neg ⊆ lifts w i (-r) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨hp, he, hc, hi⟩ := mem_lifts.mp hx
    have hx0 : x ≠ 0 := fun e => by subst x; simp at hp
    rw [mem_lifts, neg_column, hc, Fin.val_neg, ite_eq_right hx0,
      show 546 - (546 - x.val) = x.val by omega]
    exact ⟨by omega, he.symm, rfl, he.symm.trans hi⟩
  have ht := card_le_card hs
  rw [card_image_of_injective _ neg_injective] at ht
  exact mem_majority.mpr ((mem_majority.mp hr).trans ht)

/-- Two matched majorities intersect after any shift aligning their columns. -/
private theorem align (hr : r ∈ majority w i) (hs : s ∈ majority w j)
    (t : Fin 546) (ht : r + column t = s) :
    ∃ x ∈ lifts w i r, x + t ∈ lifts w j s := by
  let X := (lifts w i r).image (· + t)
  let Y := lifts w j s
  have hc : X.card = (lifts w i r).card := card_image_of_injective _ (add_left_injective t)
  have hsub : X ∪ Y ⊆ {⟨s.val, by omega⟩, ⟨s.val + 182, by omega⟩,
      (⟨s.val + 364, by omega⟩ : Fin 546)} := by
    intro z hz
    have hcol : column z = s := by
      rcases mem_union.mp hz with hx | hy
      · obtain ⟨x, h, rfl⟩ := mem_image.mp hx
        rw [add_column, (mem_lifts.mp h).2.2.1, ht]
      · exact (mem_lifts.mp hy).2.2.1
    simpa only [mem_insert, mem_singleton, Fin.ext_iff] using column_members z s hcol
  have hub := card_le_card hsub
  have hx : 2 ≤ X.card := hc.symm ▸ mem_majority.mp hr
  have hy : 2 ≤ Y.card := mem_majority.mp hs
  have hu : (X ∪ Y).card ≤ 3 := by
    refine hub.trans ?_
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (card_insert_le _ _).trans (by simp)
  have := card_union_add_card_inter X Y
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (X ∩ Y).card by omega)
  obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
  obtain ⟨x, h, rfl⟩ := mem_image.mp hzx
  exact ⟨x, h, hzy⟩

theorem majority_disjoint (hij : i ≠ j) : Disjoint (majority w i) (majority w j) := by
  apply disjoint_left.mpr
  intro r hr hs
  obtain ⟨x, hx, hy⟩ := align hr hs 0 (by change r + 0 = r; simp)
  rw [add_zero] at hy
  exact hij ((mem_lifts.mp hx).2.2.2.symm.trans (mem_lifts.mp hy).2.2.2)

/-- Reduction of a positive gap to the column cycle. -/
def residue (d : ℕ) : Fin 182 := ⟨d % 182, by omega⟩

/-- Every positive lift of a difference of majority steps avoids their colour. -/
theorem two_good (hw : MixedPairCore.Proper 546 w)
    (hr : r ∈ majority w i) (hs : s ∈ majority w i)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 546) (he : r + residue d = s) : w d ≠ i := by
  let t : Fin 546 := ⟨d % 546, by omega⟩
  have ht : column t = residue d := by
    apply Fin.ext
    change d % 546 % 182 = d % 182
    omega
  obtain ⟨x, hx, hy⟩ := align hr hs t (by rw [ht, he])
  obtain ⟨hp, hm, _, hxi⟩ := mem_lifts.mp hx
  obtain ⟨hq, _, _, hyi⟩ := mem_lifts.mp hy
  have hg : (x+t).val = (x.val + d % 546) % 546 := rfl
  intro hdi
  by_cases h : x.val + d < 546
  · have heq : x.val + d = (x+t).val := by omega
    exact hw x.val d hp hd (by omega) ⟨hxi.trans hdi.symm, by rw [heq, hyi, hdi]⟩
  · have heq : (x+t).val + (546 - x.val) = d := by omega
    apply hw (x+t).val (546 - x.val) hq (by omega) (by omega)
    rw [heq, hyi, hdi, ← hm, hxi]
    simp

theorem majority_free (hw : MixedPairCore.Proper 546 w) (i : Fin 6) :
    Free (majority w i) := by
  intro x hx y hy hs
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (lifts w i x).card from
    lt_of_lt_of_le (by decide) (mem_majority.mp hx))
  obtain ⟨hp, _, hc, hi⟩ := mem_lifts.mp hz
  exact two_good hw hy hs hp (by omega) (by change y + column z = _; rw [hc]) hi

/-- All lifts of signed differences, including the three positive multiples
of 182 as differences of a residue with itself. -/
def Palette (w : ℕ → Fin 6) (X : Finset (Fin 182)) (K : Finset (Fin 6)) : Prop :=
  ∀ r ∈ X, ∀ d : ℕ, 0 < d → d ≤ 546 → r + residue d ∈ X → w d ∈ K

/-- Five-residue test on arbitrary subsets of the cycle. -/
def FiveTest (w : ℕ → Fin 6) : Prop :=
  ∀ (X : Finset (Fin 182)) (K : Finset (Fin 6)), Palette w X K → K.card ≤ 3 → X.card ≤ 4

private theorem avoids (hw : MixedPairCore.Proper 546 w)
    {u : Fin 182} (hr : r ∈ shift (majority w i) u)
    {d : ℕ} (hd : 0 < d) (hd' : d ≤ 546) (hs : r + residue d ∈ shift (majority w i) u) :
    w d ≠ i :=
  two_good hw (mem_shift.mp hr) (mem_shift.mp hs) hd hd' (by abel)

/-- Taking three lifts per residue gives 66 vertices already at 22 residues.
The elementary four-colour recursion therefore suffices without an extra endpoint. -/
theorem four_palette (hw : MixedPairCore.Proper 546 w)
    {X : Finset (Fin 182)} {K : Finset (Fin 6)} (hp : Palette w X K) (hk : K.card ≤ 4) :
    X.card ≤ 21 := by
  let f (p : Fin 182 × ℕ) := p.1.val + 182 * p.2
  let V := (X ×ˢ range 3).image f
  have hf : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ he
    change x.val + 182 * a = y.val + 182 * b at he
    exact Prod.ext (Fin.ext (by dsimp; omega)) (by dsimp; omega)
  have hv : V.card = X.card * 3 := by
    simp [V, card_image_of_injective _ hf]
  have hl (x : ℕ) (hx : x ∈ V) : residue x ∈ X ∧ x < 546 := by
    obtain ⟨⟨r, a⟩, h, rfl⟩ := mem_image.mp hx
    obtain ⟨hr, ha⟩ := mem_product.mp h
    change a ∈ range 3 at ha
    rw [mem_range] at ha
    have he : residue (f (r, a)) = r := by
      apply Fin.ext
      change (r.val + 182 * a) % 182 = r.val
      omega
    rw [he]
    exact ⟨hr, by change r.val + 182 * a < 546; omega⟩
  by_contra! h
  have hR : TriangleRamsey 4 66 := triangleRamsey_ramseyBound 4
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h₁, h₂⟩ :=
    hR V (K.image Fin.val) (fun x y => (w (y-x)).val) (card_image_le.trans hk) (by omega) (by
      intro a ha b hb hab
      obtain ⟨ha', _⟩ := hl a ha
      obtain ⟨hb', hbl⟩ := hl b hb
      refine mem_image_of_mem _ (hp _ ha' (b-a) (by omega) (by omega) ?_)
      have he : residue a + residue (b-a) = residue b := by
        apply Fin.ext
        simp only [Fin.val_add, residue]
        omega
      rwa [he])
  have := (hl z hz).2
  apply hw (y-x) (z-y) (by omega) (by omega) (by omega)
  rw [show y - x + (z - y) = z - x by omega]
  exact ⟨Fin.ext h₁, Fin.ext (h₁.symm.trans h₂)⟩

theorem majority_pair (hw : MixedPairCore.Proper 546 w) (hij : i ≠ j) :
    PairBound (majority w i) (majority w j) := by
  intro u v
  apply four_palette hw (K := (univ.erase i).erase j)
  · intro r hr d hd hd' hs
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hr
    obtain ⟨h₃, h₄⟩ := mem_inter.mp hs
    exact mem_erase.mpr ⟨avoids hw h₂ hd hd' h₄,
      mem_erase.mpr ⟨avoids hw h₁ hd hd' h₃, mem_univ _⟩⟩
  · rw [card_erase_of_mem (by simp [hij.symm]), card_erase_of_mem (mem_univ i)]
    simp

theorem majority_classes (hw : MixedPairCore.Proper 546 w) (hf : FiveTest w)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Classes (majority w i) (majority w j) (majority w k) := by
  refine ⟨majority_free hw _, majority_free hw _, majority_free hw _,
    majority_disjoint hij, majority_disjoint hik, majority_disjoint hjk,
    majority_pair hw hij, majority_pair hw hik, majority_pair hw hjk, ?_⟩
  intro u v t
  apply hf _ (((univ.erase i).erase j).erase k)
  · intro r hr d hd hd' hs
    obtain ⟨h₁, h₂⟩ := mem_inter.mp hr
    obtain ⟨h₃, h₄⟩ := mem_inter.mp hs
    obtain ⟨ha, hb⟩ := mem_inter.mp h₁
    obtain ⟨hc, he⟩ := mem_inter.mp h₃
    exact mem_erase.mpr ⟨avoids hw h₂ hd hd' h₄, mem_erase.mpr
      ⟨avoids hw hb hd hd' he, mem_erase.mpr ⟨avoids hw ha hd hd' hc, mem_univ _⟩⟩⟩
  · rw [card_erase_of_mem (by simp [hjk.symm, hik.symm]),
      card_erase_of_mem (by simp [hij.symm]), card_erase_of_mem (mem_univ i)]
    simp

/-- Good steps have two lifts matched in a common colour. -/
def good (w : ℕ → Fin 6) : Finset (Fin 182) := univ.biUnion (majority w)

@[simp] theorem mem_good : r ∈ good w ↔ ∃ i, r ∈ majority w i := by
  simp only [good, mem_biUnion, mem_univ, true_and]

theorem good_neg (w : ℕ → Fin 6) : ∀ x ∈ good w, -x ∈ good w := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_good.mp hx
  exact mem_good.mpr ⟨i, majority_neg hi⟩

/-- When both special sites avoid the endpoint colour, all good steps
belong to the three remaining majority classes. -/
theorem good_classes (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      good w = majority w i ∪ majority w j ∪ majority w k := by
  have hab : w 182 ≠ w 364 := fun e => hw 182 182 (by decide) (by decide) (by decide) ⟨rfl, e⟩
  let K := ((univ.erase (w 182)).erase (w 364)).erase (w 546)
  have hk : K.card = 3 := by
    unfold K
    rw [card_erase_of_mem (by simp [hb.symm, ha.symm]),
      card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ _)]
    simp
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := card_eq_three.mp hk
  refine ⟨i, j, k, hij, hik, hjk, ?_⟩
  ext x
  rw [mem_good, mem_union, mem_union]
  constructor
  · rintro ⟨c, hc⟩
    have hn (d : ℕ) (hp : 0 < d) (hl : d ≤ 546) (hz : residue d = 0) : c ≠ w d :=
      (two_good hw hc hc hp hl (by rw [hz, add_zero])).symm
    have hmem : c ∈ K := mem_erase.mpr ⟨hn 546 (by decide) le_rfl rfl,
      mem_erase.mpr ⟨hn 364 (by decide) (by decide) rfl,
        mem_erase.mpr ⟨hn 182 (by decide) (by decide) rfl, mem_univ _⟩⟩⟩
    rw [he, mem_insert, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact Or.inl (Or.inl hc)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr hc
  · rintro ((hi | hj) | hk)
    · exact ⟨i, hi⟩
    · exact ⟨j, hj⟩
    · exact ⟨k, hk⟩

/-- Task 50 from the five-residue test. No external Ramsey bound is used. -/
theorem fifteen_of_five (hw : MixedPairCore.Proper 546 w) (hf : FiveTest w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    15 ≤ (deficientPairs (good w)).card := by
  obtain ⟨i, j, k, hij, hik, hjk, he⟩ := good_classes hw ha hb
  have hs := good_neg w
  rw [he] at hs ⊢
  exact (majority_classes hw hf hij hik hjk).fifteen hs

/-- For a proper word, the sliding-window theorem supplies the five-residue test. -/
theorem five_test (hw : MixedPairCore.Proper 546 w) : FiveTest w :=
  fun _ _ hp hk => FiveResidues.card_le_four hw hk hp

theorem fifteen_pairs (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    15 ≤ (deficientPairs (good w)).card :=
  fifteen_of_five hw (five_test hw) ha hb

/-- The label definition of `Projection182.lean` in the main repository.
No two of the three lifts are matched in the same colour. -/
def DeficientLabel (w : ℕ → Fin 6) (d : ℕ) : Prop :=
  ¬ ∃ i j : ℕ, i < j ∧ j < 3 ∧
    w (d + 182 * i) = w (546 - (d + 182 * i)) ∧
    w (d + 182 * j) = w (546 - (d + 182 * j)) ∧
    w (d + 182 * i) = w (d + 182 * j)

theorem deficient_of_missing (hr : r ∈ deficientPairs (good w)) : DeficientLabel w r.val := by
  obtain ⟨hp, hl, hn, _⟩ := (mem_filter.mp hr).2
  rintro ⟨a, b, hab, hb, ha', hb', he⟩
  let x : Fin 546 := ⟨r.val + 182 * a, by omega⟩
  let y : Fin 546 := ⟨r.val + 182 * b, by omega⟩
  have hx : x.val = r.val + 182 * a := rfl
  have hy : y.val = r.val + 182 * b := rfl
  apply hn
  refine mem_good.mpr ⟨w x.val, mem_majority.mpr (one_lt_card.mpr ⟨x, ?_, y, ?_, ?_⟩)⟩
  · refine mem_lifts.mpr ⟨by omega, ha', Fin.ext ?_, rfl⟩
    change x.val % 182 = r.val
    omega
  · refine mem_lifts.mpr ⟨by omega, hb', Fin.ext ?_, he.symm⟩
    change y.val % 182 = r.val
    omega
  · intro h
    have := congrArg Fin.val h
    omega

open scoped Classical in
/-- Task 50 for a proper six-colouring of [1,546], with the central label
91 omitted and the two signs of each pair counted only once. -/
theorem fifteen_le_deficient (hw : MixedPairCore.Proper 546 w)
    (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    15 ≤ ((Icc 1 90).filter (DeficientLabel w)).card := by
  have hs : (deficientPairs (good w)).image Fin.val ⊆ (Icc 1 90).filter (DeficientLabel w) := by
    intro d hd
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hd
    obtain ⟨hp, hl, _⟩ := (mem_filter.mp hr).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, by omega⟩, deficient_of_missing hr⟩
  have := card_le_card hs
  rw [card_image_of_injective _ Fin.val_injective] at this
  exact (fifteen_pairs hw ha hb).trans this

end ClassicalSchur.Translated182
