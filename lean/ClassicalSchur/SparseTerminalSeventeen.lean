import ClassicalSchur.SparseTerminalSigned
import ClassicalSchur.SparseTerminalSixteen

/-!
# A two-site terminal colour forces seventeen splits

Equality in the sixteen-split estimate forces every ordinary colour to
attain its population bound. Find one such colour avoiding the midpoint
and all pairs that sum to the step. Its signed counts are incompatible.
-/

namespace ClassicalSchur.SparseTerminal

open MixedPairCore

/-- A split of a third colour must have a reserved partner-colour endpoint
or be the exceptional split at label 3. -/
private theorem TightSplits.reflect_site {c : ℕ → Fin 6} {x : ℕ} {U : Finset ℤ}
    {d : Fin 6} (hs : TightSplits c x U) (hd : d ≠ c (546 - x))
    {z : ℤ} (hz : z ∈ sites c d) (hfree : 546 - z ∉ U)
    (h3 : x = 6 → 546 - z ≠ 3) : 546 - z ∈ sites c d := by
  obtain ⟨⟨hlo, hhi⟩, he⟩ := mem_sites.mp hz
  exact mem_sites.mpr ⟨⟨by omega, by omega⟩,
    (hs.reflect z hlo hhi (he ▸ hd) hfree h3).trans he⟩

private theorem TightSplits.reflect_high {c : ℕ → Fin 6} {x : ℕ} {U : Finset ℤ}
    {d : Fin 6} (hs : TightSplits c x U) (hd : d ≠ c (546 - x))
    (he : x = 6 → d ≠ c 543) (z : ℤ) (hz : z ∈ sites c d) (hi : 546 - (x : ℤ) < z) :
    546 - z ∈ sites c d := by
  apply hs.reflect_site hd hz
  · intro hu
    have := (hs.upper _ hu).1
    omega
  · intro h6 h3
    exact he h6 ((mem_sites.mp hz).2.symm.trans (congrArg c (show z.toNat = 543 by omega)))

/-- If a lower site were split, the predecessor of its reserved reflection
would reflect back to the upper site of the same step pair. -/
private theorem TightSplits.reflect_pair {c : ℕ → Fin 6} {x : ℕ} {U : Finset ℤ}
    {d : Fin 6} (hs : TightSplits c x U) (hd : d ≠ c (546 - x))
    (he : x = 6 → d ≠ c 543 ∧ d ≠ c 537)
    (z : ℤ) (hz : z ∈ sites c d) (hnext : z + (x : ℤ) ∈ sites c d) :
    546 - z ∈ sites c d := by
  have h3 (h6 : x = 6) : 546 - z ≠ 3 := by
    intro hm
    exact (he h6).1 ((mem_sites.mp hz).2.symm.trans (congrArg c (show z.toNat = 543 by omega)))
  apply hs.reflect_site hd hz _ h3
  intro hu
  obtain ⟨hu', hn⟩ := hs.predecessor _ hu
  rw [sub_sub] at hu' hn
  have h3' (h6 : x = 6) : 546 - (z + (x : ℤ)) ≠ 3 := by
    intro hm
    exact (he h6).2 ((mem_sites.mp hz).2.symm.trans (congrArg c (show z.toNat = 537 by omega)))
  have hb := hs.reflect_site hd hnext hn h3'
  exact hd ((mem_sites.mp hb).2.symm.trans (mem_sites.mp hu').2)

/-- A prefix colour distinct from the partner and midpoint colours cannot
appear on a pair of sites summing to six under the prefix count bound. -/
private theorem no_six_pair {c : ℕ → Fin 6} {d : Fin 6} (hc : Proper 546 c)
    (ht : TerminalTwice c 6) (hd : d ≠ c 540) (hd3 : d ≠ c 3)
    (hcount : ((Finset.Icc (1 : ℤ) 6).filter
      (fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ c 540)).card ≤
      2 + (if c 3 = c 540 then 0 else 1)) :
    ∀ a ∈ sites c d, ∀ b ∈ sites c d, a + b ≠ (6 : ℤ) := by
  have h24 : c 2 = d → c 4 = d → False := fun h2 h4 =>
    hc 2 2 (by decide) (by decide) (by decide) ⟨rfl, h2.trans h4.symm⟩
  have h15 (h1 : c 1 = d) (h5 : c 5 = d) : False := by
    let S := (Finset.Icc (1 : ℤ) 6).filter
      (fun i ↦ c i.toNat ≠ c 546 ∧ c i.toNat ≠ c 540)
    change S.card ≤ _ at hcount
    have hmem (i : ℤ) (hi : 1 ≤ i) (hi' : i ≤ 5) (hC : c i.toNat ≠ c 540) :
        i ∈ S := by
      have hL : c i.toNat ≠ c 546 := fun h =>
        have he := (ht.only i.toNat (by omega) (by omega)).mp h
        by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, by omega⟩, hL, hC⟩
    have h1S : (1 : ℤ) ∈ S := hmem 1 (by decide) (by decide) (h1 ▸ hd)
    have h5S : (5 : ℤ) ∈ S := hmem 5 (by decide) (by decide) (h5 ▸ hd)
    have hother : ∃ i : ℤ, (i = 2 ∨ i = 4) ∧ i ∈ S := by
      by_cases h2 : c 2 = c 540
      · have h4 : c 4 ≠ c 540 := fun h4 =>
          hc 2 2 (by decide) (by decide) (by decide) ⟨rfl, h2.trans h4.symm⟩
        exact ⟨4, Or.inr rfl, hmem 4 (by decide) (by decide) h4⟩
      · exact ⟨2, Or.inl rfl, hmem 2 (by decide) (by decide) h2⟩
    obtain ⟨i, hi, hiS⟩ := hother
    let T : Finset ℤ := {1, 5, i}
    have hTS : T ⊆ S := by
      intro j hj
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact h1S
      · exact h5S
      · exact hiS
    by_cases h3 : c 3 = c 540
    · have hcard : T.card = 3 := by
        rcases hi with rfl | rfl <;> decide
      have hle := Finset.card_le_card hTS
      simp [h3] at hcount
      omega
    · have h3S : (3 : ℤ) ∈ S := hmem 3 (by decide) (by decide) h3
      have hcard : (insert 3 T).card = 4 := by
        rcases hi with rfl | rfl <;> decide
      have hle := Finset.card_le_card (Finset.insert_subset h3S hTS)
      simp [h3] at hcount
      omega
  intro a ha b hb hab
  obtain ⟨⟨ha, _⟩, hda⟩ := mem_sites.mp ha
  obtain ⟨⟨hb, _⟩, hdb⟩ := mem_sites.mp hb
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have : b = 5 := by omega
    subst b
    exact h15 hda hdb
  · have : b = 4 := by omega
    subst b
    exact h24 hda hdb
  · exact hd3 hda.symm
  · have : b = 2 := by omega
    subst b
    exact h24 hdb hda
  · have : b = 1 := by omega
    subst b
    exact h15 hdb hda

/-- A low pair in a single residue class forces the prefix colour at 3 or 6. -/
private theorem no_low_pair_of_residue_bound {c : ℕ → Fin 6} {d : Fin 6} {x : ℕ}
    (hx : 6 ∣ x) (hx' : 6 < x)
    (hb : (((sites c d).filter fun i ↦ i < (x : ℤ)).image (fun i ↦ i % 6)).card ≤
      ((sites c d).filter fun i ↦ i ≤ 6).card)
    (hcase : ((sites c d).filter fun i ↦ i ≤ 6).card = 0 ∨
      (((sites c d).filter fun i ↦ i ≤ 6).card = 1 ∧ d ≠ c 3 ∧ d ≠ c 6)) :
    ∀ a ∈ sites c d, ∀ b ∈ sites c d, a + b ≠ (x : ℤ) := by
  intro a ha b hb' hab
  let R := ((sites c d).filter fun i ↦ i < (x : ℤ)).image (fun i ↦ i % 6)
  have mem (i : ℤ) (hi : i ∈ sites c d) (hlt : i < x) : i % 6 ∈ R :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi, hlt⟩)
  have ha₁ := (mem_sites.mp ha).1.1
  have hb₁ := (mem_sites.mp hb').1.1
  have ra := mem a ha (by omega)
  have rb := mem b hb' (by omega)
  rcases hcase with h0 | ⟨h1, h3, h6⟩
  · exact (Nat.not_lt_of_ge (hb.trans_eq h0)) (Finset.card_pos.mpr ⟨_, ra⟩)
  obtain ⟨i, hi, _⟩ := Finset.card_eq_one_iff_existsUnique.mp h1
  obtain ⟨hsite, hi₆⟩ := Finset.mem_filter.mp hi
  obtain ⟨⟨hi₁, _⟩, hcol⟩ := mem_sites.mp hsite
  have ri := mem i hsite (by omega)
  have ea := Finset.card_le_one_iff.mp (hb.trans_eq h1) ra ri
  have eb := Finset.card_le_one_iff.mp (hb.trans_eq h1) rb ri
  have choice : i.toNat = 3 ∨ i.toNat = 6 := by omega
  rcases choice with h | h
  · exact h3 (hcol.symm.trans (congrArg c h))
  · exact h6 (hcol.symm.trans (congrArg c h))

private theorem avoid_three (K : Finset (Fin 6)) (hK : K.card = 4) (a b m : Fin 6) :
    ∃ d ∈ K, d ≠ a ∧ d ≠ b ∧ d ≠ m := by
  have hlt : ({a, b, m} : Finset (Fin 6)).card < K.card :=
    Finset.card_le_three.trans_lt (by omega)
  obtain ⟨d, hd, h⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact ⟨d, hd, h⟩

/-- If every colour outside the midpoint occurs in the prefix, they each
occur exactly once. Choose one avoiding the two exceptional residues. -/
private theorem choose_low_hue (K : Finset (Fin 6)) (I : Fin 6 → ℕ) (a b m : Fin 6)
    (hK : K.card = 4) (hI : ∑ d ∈ K, I d ≤ 3) :
    ∃ d ∈ K, d ≠ m ∧ (I d = 0 ∨ (I d = 1 ∧ d ≠ a ∧ d ≠ b)) := by
  by_cases hz : ∃ d ∈ K.erase m, I d = 0
  · obtain ⟨d, hd, hi⟩ := hz
    exact ⟨d, (Finset.mem_erase.mp hd).2, (Finset.mem_erase.mp hd).1, Or.inl hi⟩
  have hpos (d) (hd : d ∈ K.erase m) : 1 ≤ I d :=
    Nat.one_le_iff_ne_zero.mpr fun h ↦ hz ⟨d, hd, h⟩
  have hcap := (Finset.sum_le_sum_of_subset (Finset.erase_subset m K) (f := I)).trans hI
  have hlow : 3 ≤ (K.erase m).card :=
    le_trans (by rw [hK]) Finset.pred_card_le_card_erase
  have heq := (Finset.sum_eq_sum_iff_of_le hpos).mp (by
    apply le_antisymm (Finset.sum_le_sum hpos)
    simpa using hcap.trans hlow)
  obtain ⟨d, hd, ha, hb, hm⟩ := avoid_three K hK a b m
  exact ⟨d, hd, hm, Or.inr ⟨(heq d (Finset.mem_erase.mpr ⟨hm, hd⟩)).symm, ha, hb⟩⟩

/-- The two sites of label 3 use at most one of the four ordinary colours.
The other exclusions remove at most two more. -/
private theorem TightSplits.choose_six {c : ℕ → Fin 6} {U : Finset ℤ}
    (hc : Proper 546 c) (ht : TerminalTwice c 6) (hs : TightSplits c 6 U)
    (hK : ((Finset.univ.erase (c 546)).erase (c 540)).card = 4) :
    ∃ d ∈ (Finset.univ.erase (c 546)).erase (c 540),
      d ≠ c 273 ∧ (d ≠ c 543 ∧ d ≠ c 537) ∧
      ∀ a ∈ sites c d, ∀ b ∈ sites c d, a + b ≠ (6 : ℤ) := by
  let b := if c 3 = c 540 then c 543 else c 3
  obtain ⟨d, hd, hb, h537, h273⟩ := avoid_three _ hK b (c 537) (c 273)
  have hC := (Finset.mem_erase.mp hd).1
  have h3 : d ≠ c 3 ∧ d ≠ c 543 := by
    by_cases h : c 3 = c 540
    · rw [show b = c 543 from ite_eq_left h] at hb
      exact ⟨by rwa [h], hb⟩
    · rw [show b = c 3 from ite_eq_right h] at hb
      refine ⟨hb, fun he ↦ ?_⟩
      have hfree : (546 : ℤ) - 3 ∉ U := by
        intro hu
        exact hC (he.trans (mem_sites.mp (hs.upper _ hu).2).2)
      exact hb (he.trans (hs.reflect 3 (by decide) (by decide) h hfree (by decide)))
  refine ⟨d, hd, h273, ⟨h3.2, h537⟩, no_six_pair hc ht hC h3.1 ?_⟩
  split
  · rename_i h
    exact hs.extra rfl h
  · exact hs.small

/-- Assuming R₄(3) ≤ 60 and 6 ∣ x, a terminal colour occurring only at x
and 546 forces seventeen splits. Equality at sixteen would saturate all
four ordinary colours and contradict the signed count at 272. -/
theorem seventeen_le_splits_of_six_dvd {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x) (hx : 6 ∣ x) :
    17 ≤ (MixedPair546.mixedLabels c).length := by
  by_contra hsmall
  obtain ⟨U, hs⟩ := (sixteen_le_and_tight hc hR ht hx).2 (by omega)
  let K := (Finset.univ.erase (c 546)).erase (c (546 - x))
  let I := fun d ↦ ((sites c d).filter fun i ↦ i ≤ 6).card
  obtain ⟨hK, hsum, hsat⟩ := saturation_of_prefix hc hR ht hx hs.budget
  have hmin := Nat.le_of_dvd ht.positive hx
  obtain ⟨d, hd, hmid, hex, hno⟩ : ∃ d ∈ K, d ≠ c 273 ∧
      (x = 6 → d ≠ c 543 ∧ d ≠ c 537) ∧
      ∀ a ∈ sites c d, ∀ b ∈ sites c d, a + b ≠ (x : ℤ) := by
    by_cases h6 : x = 6
    · subst x
      obtain ⟨d, hd, hmid, he, hno⟩ := hs.choose_six hc ht hK
      exact ⟨d, hd, hmid, fun _ ↦ he, hno⟩
    · have hI : ∑ d ∈ K, I d ≤ 3 := hsum.le.trans hs.small
      obtain ⟨d, hd, hm, hi⟩ := choose_low_hue K I (c 3) (c 6) (c 273) hK hI
      obtain ⟨hC, hd'⟩ := Finset.mem_erase.mp hd
      have hL := (Finset.mem_erase.mp hd').1
      have hbound := sites_card_add_low_residues_le_118 hc hR ht hx hL
        (hs.reflect_high hC (fun he ↦ (h6 he).elim))
      have hcap := hsat d hd
      refine ⟨d, hd, hm, fun he ↦ (h6 he).elim,
        no_low_pair_of_residue_bound hx (by omega) ?_ hi⟩
      exact Nat.le_of_add_le_add_left (hbound.trans_eq hcap.symm)
  obtain ⟨hC, hd'⟩ := Finset.mem_erase.mp hd
  have hL := (Finset.mem_erase.mp hd').1
  let t : ℤ := if x = 6 then 5 else 6
  have htc : 0 ≤ t ∧ t < (x : ℤ) := by unfold t; split <;> omega
  have hcut : ((sites c d).filter fun z ↦ z ≤ t) = (sites c d).filter fun z ↦ z ≤ 6 := by
    ext z
    simp only [Finset.mem_filter]
    refine and_congr_right fun hz ↦ ?_
    have hn : z ≠ (x : ℤ) := by
      intro he
      have he' := (mem_sites.mp hz).2
      rw [he, Int.toNat_natCast] at he'
      exact hL (he'.symm.trans ((ht.only x ht.positive ht.below).mpr rfl))
    unfold t
    split <;> omega
  apply midpoint_obstruction hc hR ht hL t htc _ hno _
    _ (hs.reflect_pair hC hex)
  · rw [hcut]
    exact hsat d hd
  · exact fun hz ↦ hmid (mem_sites.mp hz).2.symm
  · intro z hz hhi
    exact hs.reflect_high hC (fun he ↦ (hex he).1) z hz (by omega)

/-- Under S(5) ≤ 160 and R₄(3) ≤ 60, a terminal colour occurring exactly
twice forces at least seventeen splits. -/
theorem seventeen_le_splits {c : ℕ → Fin 6} {x : ℕ} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (hfive : NoFive) (ht : TerminalTwice c x) :
    17 ≤ (MixedPair546.mixedLabels c).length :=
  seventeen_le_splits_of_six_dvd hc hR ht (terminal_step_dvd_and_bound hc hfive ht).1

/-- With at most sixteen split labels, two distinct labels already carry
the terminal colour below 546, one at a site through 161. -/
theorem two_terminal_sites_of_le_sixteen {c : ℕ → Fin 6} (hc : Proper 546 c)
    (hR : TriangleRamsey 4 60) (hfive : NoFive)
    (hsmall : (MixedPair546.mixedLabels c).length ≤ 16) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ 161 ∧ 0 < y ∧ y < 546 ∧ c x = c 546 ∧ c y = c 546 ∧
      rep 546 x ≠ rep 546 y := by
  obtain ⟨x, hx⟩ := ColourPresence.colour_occurs (n := 161) (c := c) (i := c 546)
    le_rfl (fun a b ha hb hab ↦ hc a b ha hb (by omega)) (by
      intro f
      by_contra! h
      exact hfive f fun a b ha hb hab he ↦ h a b ha hb hab he.1 he.2)
  simp only [TwoColourCore.colour, decide_eq_true_eq] at hx
  obtain ⟨hx, hbound, hcol⟩ := hx
  refine ⟨x, ?_⟩
  by_contra h
  have ht : TerminalTwice c x := by
    refine ⟨hx, by omega, ?_⟩
    intro y hy hy'
    refine ⟨fun he ↦ ?_, fun e ↦ e.symm ▸ hcol⟩
    by_contra hne
    apply h
    refine ⟨y, hx, hbound, hy, hy', hcol, he, ?_⟩
    intro hr
    have hsum : x + y = 546 := by unfold rep at hr; omega
    exact hc x y hx hy hsum.le ⟨hcol.trans he.symm, by rw [hsum, he]⟩
  exact (by decide : ¬ 17 ≤ 16) ((seventeen_le_splits hc hR hfive ht).trans hsmall)

end ClassicalSchur.SparseTerminal
