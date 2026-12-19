import ClassicalSchur.SparseTerminalRuns

/-!
# A two-site terminal colour forces sixteen splits

The two sets of signed neighbours at 0 and 6 admit complementary
alternating selections. Each of the first six distances contributes an
extra neighbour, strengthening the population bound for each colour.
-/

namespace ClassicalSchur.SparseTerminal

open MixedPairCore

/-- Alternate at step x, placing the last six positive offsets on one side
and the six new negative offsets on the other. -/
private theorem offset_partition {x : ℤ} (hpos : 0 < x) (hx : 6 ∣ x) :
    ∃ p : ℤ → Prop, (∀ z, p (z + x) ↔ ¬ p z) ∧
      (∀ z, 540 ≤ z → z ≤ 545 → p z) ∧ (∀ z, -6 ≤ z → z < 0 → ¬ p z) := by
  by_cases h : x % 12 = 6
  · exact ⟨fun z ↦ z % 12 < 6, by intro z; dsimp; omega,
      by intro z h₁ h₂; omega, by intro z h₁ h₂; dsimp; omega⟩
  have hzero : x % 12 = 0 := by omega
  have hshift (z : ℤ) : (z + x) / x = z / x + 1 := by
    rw [Int.add_ediv_of_dvd_right (dvd_refl x), Int.ediv_self hpos.ne']
  refine ⟨fun z ↦ (z - (if z % 12 < 6 then 540 else 0)) / x % 2 = 0, ?_, ?_, ?_⟩
  · intro z
    dsimp only
    rw [show (z + x) % 12 = z % 12 by omega, add_sub_right_comm, hshift]
    omega
  · intro z h₁ h₂
    rw [ite_eq_left (show z % 12 < 6 by omega),
      Int.ediv_eq_zero_of_lt (by omega : 0 ≤ z - 540) (by omega : z - 540 < x)]
    decide
  · intro z h₁ h₂
    dsimp only
    rw [ite_eq_right (show ¬ z % 12 < 6 by omega), sub_zero,
      Int.ediv_eq_neg_one_of_neg_of_le h₂ (by omega : -z ≤ x)]
    decide

/-- Count each site once and each of the first six sites a second time,
using independent subsets of the neighbours at vertices 0 and 6. -/
theorem sites_card_add_prefix_le_118 {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60)
    (ht : TerminalTwice c x) (hx : 6 ∣ x) (hd : d ≠ c 546) :
    (sites c d).card + ((sites c d).filter fun i ↦ i ≤ 6).card ≤ 118 := by
  classical
  have hpos := ht.positive
  obtain ⟨p, hflip, hhigh, hlow⟩ := offset_partition (x := x) (by omega) (by exact_mod_cast hx)
  let A := (sites c d).filter p
  let B := (sites c d).filter fun z ↦ ¬ p z
  let C := ((sites c d).filter fun z ↦ z ≤ 6).image fun z ↦ -z
  have hA : A.card ≤ 59 := by
    apply independent_neighbours_card_le hc hR ht hd 0 A (by omega)
    · intro z hz
      have hsite := (Finset.mem_filter.mp hz).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hsite, by simpa using (mem_sites.mp hsite).1.2⟩)
    · intro z hz hzx
      exact (hflip z).mp (Finset.mem_filter.mp hzx).2 (Finset.mem_filter.mp hz).2
  have hside (z : ℤ) (hz : z ∈ B ∪ C) : ¬ p z := by
    rcases Finset.mem_union.mp hz with h | h
    · exact (Finset.mem_filter.mp h).2
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
      have := (mem_sites.mp hi).1
      exact hlow _ (by omega) (by omega)
  have hBC : (B ∪ C).card ≤ 59 := by
    apply independent_neighbours_card_le hc hR ht hd 6 (B ∪ C) (by omega)
    · intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨hs, hp⟩ := Finset.mem_filter.mp h
        have hh := (mem_sites.mp hs).1.2
        have hn : ¬ 540 ≤ z := fun he ↦ hp (hhigh z he hh)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, by omega⟩)
      · exact Finset.mem_union_right _ h
    · intro z hz hzx
      exact hside _ hzx ((hflip z).mpr (hside z hz))
  have hdis : Disjoint B C := by
    refine Finset.disjoint_left.mpr fun z hz h ↦ ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have h₁ := (mem_sites.mp (Finset.mem_filter.mp hi).1).1
    have h₂ := (mem_sites.mp (Finset.mem_filter.mp hz).1).1
    omega
  rw [Finset.card_union_of_disjoint hdis, show C.card =
    ((sites c d).filter fun z ↦ z ≤ 6).card from Finset.card_image_of_injective _ neg_injective] at hBC
  have hab : A.card + B.card = (sites c d).card :=
    Finset.card_filter_add_card_filter_not p
  omega

open scoped BigOperators in
/-- All four residual colours attain their individual caps whenever the
partner population attains the prefix lower bound. -/
private theorem partner_prefix_bounds {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    let d₀ := c (546 - x)
    let K := (Finset.univ.erase (c 546)).erase d₀
    let I := fun d ↦ ((sites c d).filter fun i ↦ i ≤ 6).card
    let B := ((Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ d₀).card
    72 + B ≤ (sites c d₀).card ∧
      (72 + B = (sites c d₀).card → K.card = 4 ∧ (∑ d ∈ K, I d) = B ∧
        ∀ d ∈ K, (sites c d).card + I d = 118) := by
  intro d₀ K I B
  have hm : d₀ ∈ Finset.univ.erase (c 546) := by simp [d₀, terminal_partner_ne hc ht]
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hsum : (∑ d ∈ K, (sites c d).card) + (sites c d₀).card = 544 :=
    (Finset.sum_erase_add _ _ hm).trans (nonterminal_site_sum ht)
  have hle : ∀ d ∈ K, (sites c d).card + I d ≤ 118 := fun d hd ↦
    sites_card_add_prefix_le_118 hc hR ht hx (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
  have cut (d : Fin 6) : ((sites c d).filter fun i ↦ i ≤ 6) =
      (Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat = d := by
    ext i
    simp only [Finset.mem_filter, mem_sites, Finset.mem_Icc]
    omega
  have hprefix : ((Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ∈ K) =
      ((Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ d₀) := by
    ext i
    simp [K, and_comm]
  have hcount : (∑ d ∈ K, I d) = B := by
    simp only [I, cut, Finset.sum_card_fiberwise_eq_card_filter, hprefix, B]
  have hcap := Finset.sum_le_sum hle
  have htotal : (∑ _d ∈ K, 118 : ℕ) = 472 := by simp [hK]
  rw [Finset.sum_add_distrib, hcount, htotal] at hcap
  refine ⟨by omega, fun heq ↦ ⟨hK, hcount, ?_⟩⟩
  apply (Finset.sum_eq_sum_iff_of_le hle).mp
  rw [Finset.sum_add_distrib, hcount, htotal]
  omega

open scoped BigOperators in
/-- Each prefix site outside the terminal and partner colours raises
the lower bound on the partner population by one. -/
theorem partner_card_ge_prefix {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    72 + ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card ≤ (sites c (c (546 - x))).card := by
  exact (partner_prefix_bounds hc hR ht hx).1

open scoped BigOperators in
/-- Equality in the partner bound forces equality for each remaining colour. -/
theorem saturation_of_prefix {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x)
    (budget : 72 + ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card = (sites c (c (546 - x))).card) :
    let K := (Finset.univ.erase (c 546)).erase (c (546 - x))
    let I := fun d ↦ ((sites c d).filter fun i ↦ i ≤ 6).card
    K.card = 4 ∧ (∑ d ∈ K, I d) = ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card ∧
      ∀ d ∈ K, (sites c d).card + I d = 118 := by
  exact (partner_prefix_bounds hc hR ht hx).2 budget

/-- Among 1, 2, 4 and 5 at least two sites avoid a fixed colour. -/
private theorem two_avoid {c : ℕ → Fin 6} (hc : Proper 546 c) (d : Fin 6) :
    ∃ i j : ℕ, i ≠ j ∧ (0 < i ∧ i < 6 ∧ i ≠ 3) ∧ (0 < j ∧ j < 6 ∧ j ≠ 3) ∧
      c i ≠ d ∧ c j ≠ d := by
  by_cases h2 : c 2 = d
  · refine ⟨1, 4, by decide, by decide, by decide, ?_, ?_⟩
    · exact fun h1 ↦ hc 1 1 (by decide) (by decide) (by decide) ⟨rfl, h1.trans h2.symm⟩
    · exact fun h4 ↦ hc 2 2 (by decide) (by decide) (by decide) ⟨rfl, h2.trans h4.symm⟩
  by_cases h1 : c 1 = d
  · by_cases h4 : c 4 = d
    · refine ⟨2, 5, by decide, by decide, by decide, h2, ?_⟩
      exact fun h5 ↦ hc 1 4 (by decide) (by decide) (by decide)
        ⟨h1.trans h4.symm, h4.trans h5.symm⟩
    exact ⟨2, 4, by decide, by decide, by decide, h2, h4⟩
  exact ⟨1, 2, by decide, by decide, by decide, h1, h2⟩

/-- At the lower bound, every split is reserved by an upper partner site,
apart from a possible split at label 3 when the step is six. -/
structure TightSplits (c : ℕ → Fin 6) (x : ℕ) (U : Finset ℤ) : Prop where
  budget : 72 + ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card = (sites c (c (546 - x))).card
  small : ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card ≤ 3
  extra : x = 6 → c 3 = c (546 - x) → ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card ≤ 2
  upper : ∀ u ∈ U, (x : ℤ) < u ∧ u ∈ sites c (c (546 - x))
  predecessor : ∀ u ∈ U, u - (x : ℤ) ∈ sites c (c (546 - x)) ∧ u - (x : ℤ) ∉ U
  reflect : ∀ z : ℤ, 1 ≤ z → z ≤ 545 → c z.toNat ≠ c (546 - x) →
      546 - z ∉ U → (x = 6 → 546 - z ≠ 3) → c (546 - z).toNat = c z.toNat

/-- Counting the two required sites outside the partner colour among
1, 2, 4, 5 and one of 3 or 6 gives a third site or a separate split. -/
theorem sixteen_le_and_tight {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    16 ≤ (MixedPair546.mixedLabels c).length ∧
      ((MixedPair546.mixedLabels c).length ≤ 16 → ∃ U, TightSplits c x U) := by
  classical
  let d := c (546 - x)
  let A := (Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ d
  have budget : 72 + A.card ≤ (sites c d).card := partner_card_ge_prefix hc hR ht hx
  obtain ⟨U, hUc, hU, hUr, hsub, hpred⟩ := exists_reserved_splits_with_predecessors hc hR ht
  change (sites c d).card ≤ 59 + U.card at hUc
  have hxmin : 6 ≤ x := Nat.le_of_dvd ht.positive hx
  have hmem (k : ℕ) (hk : 0 < k) (hk' : k ≤ 6) (hkx : k ≠ x) (hd : c k ≠ d) :
      (k : ℤ) ∈ A := by
    have hL := mt (ht.only k hk (by omega)).mp hkx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by simpa only [Int.toNat_natCast] using And.intro hL hd⟩
  obtain ⟨i, j, hij, ⟨hi, hi', hi3⟩, ⟨hj, hj', hj3⟩, hdi, hdj⟩ := two_avoid hc d
  have hpair : ({(i : ℤ), (j : ℤ)} : Finset ℤ) ⊆ A :=
    Finset.insert_subset (hmem i hi (by omega) (by omega) hdi)
      (Finset.singleton_subset_iff.mpr (hmem j hj (by omega) (by omega) hdj))
  have htwo : ({(i : ℤ), (j : ℤ)} : Finset ℤ).card = 2 := by simp [hij]
  have hAlow := Finset.card_le_card hpair
  let exception := x = 6 ∧ c 3 = d
  have hthird : A.card ≤ 2 → exception := by
    intro ha
    have heq := Finset.eq_of_subset_of_card_le hpair (by omega)
    have h3 : c 3 = d := by
      by_contra hn
      have hm := hmem 3 (by decide) (by decide) (by omega) hn
      rw [← heq] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    refine ⟨?_, h3⟩
    by_contra hn
    have h6d : c 6 ≠ d := fun he ↦ hc 3 3 (by decide) (by decide) (by decide)
      ⟨rfl, h3.trans he.symm⟩
    have hm := hmem 6 (by decide) (by decide) (by omega) h6d
    rw [← heq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  let R := U.image (fun u ↦ rep 546 u.toNat)
  let B := if exception then insert 3 R else R
  have hB : B ⊆ (MixedPair546.mixedLabels c).toFinset ∧
      B.card = U.card + (if exception then 1 else 0) := by
    by_cases he : exception
    · have h6 := he.1
      have h3 := he.2
      have h540 : c 540 = d := by unfold d; rw [h6]
      have hmixed : Mixed 546 c 3 := fun he ↦ hc 540 3 (by decide) (by decide) (by decide)
        ⟨h540.trans h3.symm, he⟩
      have hm : 3 ∈ (MixedPair546.mixedLabels c).toFinset :=
        mem_split_of_mixed (by decide : 0 < 3) (by decide) hmixed
      have hn : 3 ∉ R := by
        intro h
        obtain ⟨u, hu, hur⟩ := Finset.mem_image.mp h
        have ⟨hu₁, hu₂⟩ := hU u hu
        obtain ⟨hub, huc⟩ := mem_sites.mp hu₂
        have hu543 : u.toNat = 546 - 3 := by unfold rep at hur; omega
        exact hmixed (h3.trans (hu543 ▸ huc : c (546 - 3) = d).symm)
      rw [show B = insert 3 R from ite_eq_left he, Finset.card_insert_of_notMem hn, ite_eq_left he]
      exact ⟨Finset.insert_subset hm hsub, by rw [show R.card = U.card from hUr]⟩
    · simpa only [B, ite_eq_right he, Nat.add_zero] using And.intro hsub hUr
  have hcard := Finset.card_le_card hB.1
  have hBc := hB.2
  have hlist := List.toFinset_card_le (MixedPair546.mixedLabels c)
  have hmin : 16 ≤ B.card := by
    by_cases he : exception
    · rw [ite_eq_left he] at hBc
      omega
    · rw [ite_eq_right he] at hBc
      have := mt hthird he
      omega
  refine ⟨by omega, fun hsmall ↦ ?_⟩
  have hfull := Finset.eq_of_subset_of_card_le hB.1 (by omega)
  have hbudget : 72 + A.card = (sites c d).card := by
    by_cases he : exception
    · rw [ite_eq_left he] at hBc
      omega
    · rw [ite_eq_right he] at hBc
      have := mt hthird he
      omega
  refine ⟨U, hbudget, ?_, ?_, hU, hpred, ?_⟩
  · change A.card ≤ 3
    omega
  · intro h6 h3
    change A.card ≤ 2
    rw [ite_eq_left (show exception from ⟨h6, h3⟩)] at hBc
    omega
  · intro z hz hz' hne hnot hex
    by_contra h
    have hm : Mixed 546 c z.toNat := by
      unfold Mixed
      rw [show 546 - z.toNat = (546 - z).toNat by omega]
      exact Ne.symm h
    have hr := mem_split_of_mixed (by omega : 0 < z.toNat) (by omega) hm
    rw [← hfull] at hr
    have hr' : rep 546 z.toNat ∈ R := by
      by_cases he : exception
      · rw [show B = insert 3 R from ite_eq_left he, Finset.mem_insert] at hr
        rcases hr with h3 | hR'
        · have := hex he.1
          unfold rep at h3
          exact False.elim (hne ((congrArg c (show z.toNat = 3 by omega)).trans he.2))
        · exact hR'
      · rwa [show B = R from ite_eq_right he] at hr
    obtain ⟨u, hu, hur⟩ := Finset.mem_image.mp hr'
    obtain ⟨hub, huc⟩ := mem_sites.mp (hU u hu).2
    unfold rep at hur
    rcases (show z = u ∨ 546 - z = u by omega) with rfl | he
    · exact hne huc
    · exact hnot (he.symm ▸ hu)

/-- Divisibility of the earlier terminal site by six suffices for the bound. -/
theorem sixteen_le_splits_of_six_dvd {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    16 ≤ (MixedPair546.mixedLabels c).length :=
  (sixteen_le_and_tight hc hR ht hx).1

/-- If the terminal colour occurs exactly twice, at least sixteen pairs split. -/
theorem sixteen_le_splits {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (hfive : NoFive) (ht : TerminalTwice c x) :
    16 ≤ (MixedPair546.mixedLabels c).length :=
  sixteen_le_splits_of_six_dvd hc hR ht (terminal_step_dvd_and_bound hc hfive ht).1

end ClassicalSchur.SparseTerminal
