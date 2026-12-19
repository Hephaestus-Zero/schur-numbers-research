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
/-- Each prefix site outside the terminal and partner colours raises
the lower bound on the partner population by one. -/
theorem partner_card_ge_prefix {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    72 + ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card ≤ (sites c (c (546 - x))).card := by
  let d₀ := c (546 - x)
  let K := (Finset.univ.erase (c 546)).erase d₀
  have hm : d₀ ∈ Finset.univ.erase (c 546) := by simp [d₀, terminal_partner_ne hc ht]
  have hK : K.card = 4 := by
    dsimp [K]
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ _)]
    decide
  have hsum : (∑ d ∈ K, (sites c d).card) + (sites c d₀).card = 544 :=
    (Finset.sum_erase_add _ _ hm).trans (nonterminal_site_sum ht)
  have hcap : ∑ d ∈ K, ((sites c d).card + ((sites c d).filter fun i ↦ i ≤ 6).card) ≤ 472 :=
    calc
      _ ≤ ∑ _d ∈ K, 118 := Finset.sum_le_sum fun d hd ↦
        sites_card_add_prefix_le_118 hc hR ht hx (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
      _ = 472 := by simp [hK]
  have cut (d : Fin 6) : ((sites c d).filter fun i ↦ i ≤ 6) =
      (Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat = d := by
    ext i
    simp only [Finset.mem_filter, mem_sites, Finset.mem_Icc]
    omega
  rw [Finset.sum_add_distrib] at hcap
  simp only [cut, Finset.sum_card_fiberwise_eq_card_filter] at hcap
  have hprefix : ((Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ∈ K) =
      ((Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ d₀) := by
    ext i
    simp [K, and_comm]
  rw [hprefix] at hcap
  change 72 + ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
    c i.toNat ≠ c 546 ∧ c i.toNat ≠ d₀).card ≤ (sites c d₀).card
  omega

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

/-- If there were at most fifteen splits, every one would be reserved.
Only x = 6 could attain this count. In that case 3 is an extra split. -/
private theorem sixteen_of_partner_budget {c : ℕ → Fin 6} {x : ℕ}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x)
    (budget : 72 + ((Finset.Icc (1 : ℤ) 6).filter fun i ↦
      c i.toNat ≠ c 546 ∧ c i.toNat ≠ c (546 - x)).card ≤ (sites c (c (546 - x))).card) :
    16 ≤ (MixedPair546.mixedLabels c).length := by
  classical
  by_contra hsmall
  let d := c (546 - x)
  let A := (Finset.Icc (1 : ℤ) 6).filter fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ d
  change 72 + A.card ≤ (sites c d).card at budget
  obtain ⟨U, hUc, hU, hUr, hsub⟩ := exists_reserved_splits hc hR ht
  change (sites c d).card ≤ 59 + U.card at hUc
  have hcard := Finset.card_le_card hsub
  have hlist := List.toFinset_card_le (MixedPair546.mixedLabels c)
  have hxmin : 6 ≤ x := Nat.le_of_dvd ht.positive hx
  have hmem (k : ℕ) (hk : 0 < k) (hk' : k ≤ 6) (hkx : k ≠ x) (hd : c k ≠ d) :
      (k : ℤ) ∈ A := by
    have hL := mt (ht.only k hk (by omega)).mp hkx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by simpa only [Int.toNat_natCast] using And.intro hL hd⟩
  obtain ⟨i, j, hij, ⟨hi, hi', hi3⟩, ⟨hj, hj', hj3⟩, hdi, hdj⟩ := two_avoid hc d
  have hpair : ({(i : ℤ), (j : ℤ)} : Finset ℤ) ⊆ A := by
    exact Finset.insert_subset (hmem i hi (by omega) (by omega) hdi)
      (Finset.singleton_subset_iff.mpr (hmem j hj (by omega) (by omega) hdj))
  have htwo : ({(i : ℤ), (j : ℤ)} : Finset ℤ).card = 2 := by simp [hij]
  have heq := Finset.eq_of_subset_of_card_le hpair (by omega)
  have h3 : c 3 = d := by
    by_contra hn
    have hm := hmem 3 (by decide) (by decide) (by omega) hn
    rw [← heq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have h6 : x = 6 := by
    by_contra hn
    have h6d : c 6 ≠ d := fun he ↦ hc 3 3 (by decide) (by decide) (by decide)
      ⟨rfl, h3.trans he.symm⟩
    have hm := hmem 6 (by decide) (by decide) (by omega) h6d
    rw [← heq] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have h540 : c 540 = d := by unfold d; rw [h6]
  have hmixed : Mixed 546 c 3 := fun he ↦ hc 540 3 (by decide) (by decide) (by decide)
    ⟨h540.trans h3.symm, he⟩
  have hm : 3 ∈ (MixedPair546.mixedLabels c).toFinset :=
    List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range'.mpr ⟨2, by decide, by decide⟩, decide_eq_true hmixed⟩)
  have hA : A.card = 2 := heq ▸ htwo
  have hfull := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← hfull] at hm
  obtain ⟨u, hu, hur⟩ := Finset.mem_image.mp hm
  have ⟨hu₁, hu₂⟩ := hU u hu
  obtain ⟨hub, huc⟩ := mem_sites.mp hu₂
  have hu543 : u.toNat = 546 - 3 := by unfold rep at hur; omega
  exact hmixed (h3.trans (hu543 ▸ huc : c (546 - 3) = d).symm)

/-- Divisibility of the earlier terminal site by six suffices for the bound. -/
theorem sixteen_le_splits_of_six_dvd {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    16 ≤ (MixedPair546.mixedLabels c).length :=
  sixteen_of_partner_budget hc hR ht hx (partner_card_ge_prefix hc hR ht hx)

/-- If the terminal colour occurs exactly twice, at least sixteen pairs split. -/
theorem sixteen_le_splits {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (hfive : NoFive) (ht : TerminalTwice c x) :
    16 ≤ (MixedPair546.mixedLabels c).length :=
  sixteen_le_splits_of_six_dvd hc hR ht (terminal_step_dvd_and_bound hc hfive ht).1

end ClassicalSchur.SparseTerminal
