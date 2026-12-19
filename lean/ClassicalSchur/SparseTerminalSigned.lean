import ClassicalSchur.SparseTerminalRuns

/-!
# Signed cuts for a sparse terminal colour

A cut at x−1 bounds the number of low residues modulo six. For a colour
with no two sites summing to x, a cut at 272 detects the missing midpoint.
-/

namespace ClassicalSchur.SparseTerminal

open MixedPairCore

/-- Count the sites of A as positive distances and those of B as negative
distances from the same cut. -/
theorem signed_sites_card_le {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hd : d ≠ c 546) (t : ℤ) (A B : Finset ℤ) (ht' : 0 ≤ t ∧ t ≤ 545)
    (hA : ∀ z ∈ A, z ∈ sites c d ∧ z ≤ 545 - t)
    (hB : ∀ z ∈ B, z ∈ sites c d ∧ z ≤ t)
    (ha : ∀ z ∈ A, z + (x : ℤ) ∉ A) (hb : ∀ z ∈ B, z + (x : ℤ) ∉ B)
    (hab : ∀ a ∈ A, ∀ b ∈ B, a + b ≠ (x : ℤ)) : A.card + B.card ≤ 59 := by
  let C := B.image fun z => -z
  have hdis : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzC
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hzC
    have hposA := (mem_sites.mp (hA _ hzA).1).1.1
    have hposB := (mem_sites.mp (hB _ hbB).1).1.1
    omega
  have hcard : (A ∪ C).card ≤ 59 := by
    apply independent_neighbours_card_le hc hR ht hd t (A ∪ C) ht'
    · intro z hz
      rcases Finset.mem_union.mp hz with hzA | hzC
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr (hA z hzA))
      · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hzC
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr (hB b hbB), rfl⟩)
    · intro z hz hstep
      rcases Finset.mem_union.mp hz with hzA | hzC
      · rcases Finset.mem_union.mp hstep with hstepA | hstepC
        · exact ha z hzA hstepA
        · obtain ⟨b, hbB, he⟩ := Finset.mem_image.mp hstepC
          have hposA := (mem_sites.mp (hA _ hzA).1).1.1
          have hposB := (mem_sites.mp (hB _ hbB).1).1.1
          omega
      · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hzC
        rcases Finset.mem_union.mp hstep with hstepA | hstepC
        · exact hab _ hstepA b hbB (by omega)
        · obtain ⟨b', hb'B, he⟩ := Finset.mem_image.mp hstepC
          exact hb b' hb'B (by rwa [show b' + (x : ℤ) = b by omega])
  rwa [Finset.card_union_of_disjoint hdis, show C.card = B.card from
    Finset.card_image_of_injective _ neg_injective] at hcard

/-- Select the high or low extremum in each occupied residue modulo six,
according to the parity of the number of full steps. -/
private theorem choose_residue_extrema (L : Finset ℤ) (x : ℤ) :
    ∃ J : Finset ℤ, J ⊆ L ∧ (L.image (fun z => z % 6)).card ≤ J.card ∧
      ∀ j ∈ J, ∀ k ∈ L, k % 6 = j % 6 → if 546 / x % 2 = 0 then k ≤ j else j ≤ k := by
  classical
  let IsExtremum (j : ℤ) : Prop :=
    ∀ k ∈ L, k % 6 = j % 6 → if 546 / x % 2 = 0 then k ≤ j else j ≤ k
  let J := L.filter IsExtremum
  have hImage : L.image (fun z => z % 6) ⊆ J.image (fun z => z % 6) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    let fibre := L.filter (fun j => j % 6 = i % 6)
    have hNonempty : fibre.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    have hFibre (j : ℤ) (hj : j ∈ fibre) (k : ℤ) (hk : k ∈ L)
        (heq : k % 6 = j % 6) : k ∈ fibre :=
      Finset.mem_filter.mpr ⟨hk, heq.trans (Finset.mem_filter.mp hj).2⟩
    have hExtremum : ∃ j ∈ fibre, IsExtremum j := by
      by_cases hEven : 546 / x % 2 = 0
      · have hj := fibre.max'_mem hNonempty
        refine ⟨fibre.max' hNonempty, hj, ?_⟩
        intro k hk heq
        rw [ite_eq_left hEven]
        exact fibre.le_max' k (hFibre _ hj k hk heq)
      · have hj := fibre.min'_mem hNonempty
        refine ⟨fibre.min' hNonempty, hj, ?_⟩
        intro k hk heq
        rw [ite_eq_right hEven]
        exact fibre.min'_le k (hFibre _ hj k hk heq)
    obtain ⟨j, hj, hExtremal⟩ := hExtremum
    obtain ⟨hjL, hjRes⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hjL, hExtremal⟩, hjRes⟩
  refine ⟨J, Finset.filter_subset _ _, (Finset.card_le_card hImage).trans Finset.card_image_le, ?_⟩
  intro j hj
  exact (Finset.mem_filter.mp hj).2

/-- The extremal ordering selects an even quotient for the high site. -/
private theorem extremal_phase {x h j : ℤ} (hx : 0 < x) (hd : 6 ∣ x)
    (hj : 0 < j ∧ j < x) (hh : 546 - x < h ∧ h < 546)
    (hsame : (h + j) % x = 0)
    (hext : (546 - h) % 6 = j % 6 →
      if 546 / x % 2 = 0 then 546 - h ≤ j else j ≤ 546 - h) :
    h / x % 2 = 0 := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hsame
  rw [mul_comm] at hq
  have hdiv : h / x = q - 1 := by
    rw [Int.ediv_eq_iff_of_pos hx, sub_mul, one_mul]
    omega
  by_contra hodd
  have h12 : (12 : ℤ) ∣ h + j := by
    rw [hq]
    exact mul_dvd_mul (by omega : (2 : ℤ) ∣ q) hd
  specialize hext (by omega)
  split at hext
  · have : 546 / x = q - 1 := by
      rw [Int.ediv_eq_iff_of_pos hx, sub_mul, one_mul]
      omega
    omega
  · have : 546 / x = q := by
      rw [Int.ediv_eq_iff_of_pos hx]
      omega
    omega

/-- Cut at x−1. Choose one negative neighbour in every occupied residue
modulo six. Align its step-x progression with the opposite positive phase.
The choice of extremum prevents conflicts at the high end. -/
theorem sites_card_add_low_residues_le_118 {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hx : 6 ∣ x) (hd : d ≠ c 546)
    (hreflect : ∀ h ∈ sites c d, 546 - (x : ℤ) < h → 546 - h ∈ sites c d) :
    (sites c d).card + (((sites c d).filter fun i ↦ i < (x : ℤ)).image
      (fun i ↦ i % 6)).card ≤ 118 := by
  classical
  let X : ℤ := x
  have hpos : 0 < X := by unfold X; exact_mod_cast ht.positive
  have hmax : X ≤ 545 := by unfold X; exact_mod_cast Nat.le_of_lt_succ ht.below
  have hdvd : 6 ∣ X := by unfold X; exact_mod_cast hx
  let L := (sites c d).filter fun z ↦ z < X
  obtain ⟨J, hJ, hcard, hext⟩ := choose_residue_extrema L X
  let aligned (z : ℤ) := ∃ j ∈ J, (z + j) % X = 0
  let p (z : ℤ) := (z - (if aligned z then 0 else 546 - X)) / X % 2 = 0
  have hflip (z : ℤ) : p (z + X) ↔ ¬ p z := by
    have hal : aligned (z + X) = aligned z := by
      simp only [aligned, add_right_comm z X, Int.add_emod_right]
    unfold p
    simp only [hal]
    rw [add_sub_right_comm, Int.add_ediv_of_dvd_right (dvd_refl X), Int.ediv_self hpos.ne']
    omega
  have hhigh (h : ℤ) (hh : h ∈ sites c d) (hh' : 546 - X < h) : p h := by
    have hbound := (mem_sites.mp hh).1
    unfold p
    by_cases ha : aligned h
    · rw [ite_eq_left ha, sub_zero]
      obtain ⟨j, hj, hj'⟩ := ha
      have ⟨hs, hjX⟩ := Finset.mem_filter.mp (hJ hj)
      have hjpos := (mem_sites.mp hs).1
      exact extremal_phase hpos hdvd ⟨by omega, hjX⟩ ⟨hh', by omega⟩ hj'
        (hext j hj (546 - h) (Finset.mem_filter.mpr ⟨hreflect h hh hh', by omega⟩))
    · rw [ite_eq_right ha, Int.ediv_eq_zero_of_lt
        (by omega : 0 ≤ h - (546 - X)) (by omega : h - (546 - X) < X)]
      decide
  have hlow (j : ℤ) (hj : j ∈ J) : p (X - j) := by
    have ⟨hs, hjX⟩ := Finset.mem_filter.mp (hJ hj)
    have hjpos := (mem_sites.mp hs).1
    have ha : aligned (X - j) := ⟨j, hj, by rw [sub_add_cancel, Int.emod_self]⟩
    unfold p
    rw [ite_eq_left ha, sub_zero, Int.ediv_eq_zero_of_lt
      (by omega : 0 ≤ X - j) (by omega : X - j < X)]
    decide
  let A := (sites c d).filter p
  let B := (sites c d).filter fun z ↦ ¬ p z
  have hA : A.card ≤ 59 := by
    apply independent_neighbours_card_le hc hR ht hd 0 A (by omega)
    · intro z hz
      have hs := (Finset.mem_filter.mp hz).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hs, by simpa using (mem_sites.mp hs).1.2⟩)
    · intro z hz hzx
      exact (hflip z).mp (Finset.mem_filter.mp hzx).2 (Finset.mem_filter.mp hz).2
  have hB : B.card + J.card ≤ 59 := by
    apply signed_sites_card_le hc hR ht hd (X - 1) B J (by omega)
    · intro z hz
      obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hz
      have := mt (hhigh z hs) hn
      exact ⟨hs, by omega⟩
    · intro z hz
      obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp (hJ hz)
      exact ⟨hs, by omega⟩
    · intro z hz hzx
      exact (Finset.mem_filter.mp hzx).2 ((hflip z).mpr (Finset.mem_filter.mp hz).2)
    · intro z hz hzx
      have hlo := (mem_sites.mp (Finset.mem_filter.mp (hJ hz)).1).1
      have hlt := (Finset.mem_filter.mp (hJ hzx)).2
      change z + X < X at hlt
      omega
    · intro a ha b hb he
      apply (Finset.mem_filter.mp ha).2
      rw [show a = X - b from eq_sub_of_add_eq he]
      exact hlow b hb
  have hab : A.card + B.card = (sites c d).card :=
    Finset.card_filter_add_card_filter_not p
  change (sites c d).card + (L.image (fun z ↦ z % 6)).card ≤ 118
  omega

/-- If every reflected mark is a mark or lies one step above a mark, each
mark above the midpoint maps injectively to one below it. -/
private theorem marks_above_le_below {M : Finset ℤ} {x : ℤ} (hx : 0 < x)
    (hind : ∀ z ∈ M, z + x ∉ M) (hmid : (273 : ℤ) ∉ M)
    (href : ∀ z ∈ M, 546 - z ∈ M ∨ 546 - z - x ∈ M) :
    M.card ≤ 2 * (M.filter fun z => z ≤ 272).card := by
  let L := M.filter fun z => z ≤ 272
  let H := M.filter fun z => ¬ z ≤ 272
  let f (z : ℤ) := if 546 - z ∈ M then 546 - z else 546 - z - x
  have him : H.image f ⊆ L := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hz
    have hne : z ≠ 273 := fun he => hmid (he ▸ hm)
    apply Finset.mem_filter.mpr
    unfold f
    split
    · exact ⟨by assumption, by omega⟩
    · exact ⟨(href z hm).resolve_left (by assumption), by omega⟩
  have hcard : (H.image f).card = H.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    have h₁ : a + x ≠ b := fun h => hind a ha' (h.symm ▸ hb')
    have h₂ : b + x ≠ a := fun h => hind b hb' (h.symm ▸ ha')
    unfold f at he
    split_ifs at he <;> omega
  have hs : L.card + H.card = M.card :=
    Finset.card_filter_add_card_filter_not (fun z => z ≤ 272)
  have hle := Finset.card_le_card him
  change M.card ≤ 2 * L.card
  omega

/-- Saturation at the cut t pairs every site up to 545 − t.  Mark each
lower endpoint and all remaining high sites.  If these 59 marks reflect
into the colour, the signed bound at 272 forces the midpoint. -/
theorem midpoint_obstruction {c : ℕ → Fin 6} {x : ℕ} {d : Fin 6}
    (hc : Proper 546 c) (hR : TriangleRamsey 4 60) (ht : TerminalTwice c x)
    (hd : d ≠ c 546) (t : ℤ) (htc : 0 ≤ t ∧ t < (x : ℤ))
    (hcard : (sites c d).card + ((sites c d).filter (fun z => z ≤ t)).card = 118)
    (hno : ∀ a ∈ sites c d, ∀ b ∈ sites c d, a + b ≠ (x : ℤ))
    (hmid : (273 : ℤ) ∉ sites c d)
    (hhi : ∀ z ∈ sites c d, 545 - t < z → 546 - z ∈ sites c d)
    (hpair : ∀ z ∈ sites c d, z + (x : ℤ) ∈ sites c d → 546 - z ∈ sites c d) : False := by
  have hx : x ≤ 545 := Nat.le_of_lt_succ ht.below
  let D := sites c d
  let L := D.filter fun z => z ≤ t
  let E := D.filter fun z => z ≤ 545 - t
  let H := D.filter fun z => ¬ z ≤ 545 - t
  change D.card + L.card = 118 at hcard
  have hsum : E.card + H.card = D.card :=
    Finset.card_filter_add_card_filter_not (fun z => z ≤ 545 - t)
  have hHL : H.card ≤ L.card := by
    have hsub : H.image (fun z => 546 - z) ⊆ L := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hhi z hm (by omega), by omega⟩
    have h := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ (show Function.Injective (fun z : ℤ => 546 - z)
      from fun a b he => by dsimp at he; omega)] at h
  obtain ⟨I, P, hs⟩ := exists_stepCover (x : ℤ) (by omega) E
  have hIE : I ⊆ E := by
    rw [hs.cover]
    exact Finset.subset_union_left
  have hI (z : ℤ) (hz : z ∈ I) : z ∈ D ∧ z ≤ 545 - t := Finset.mem_filter.mp (hIE hz)
  have hIL : I.card + L.card ≤ 59 := by
    apply signed_sites_card_le hc hR ht hd t I L (by omega) hI
      (fun _ hz => Finset.mem_filter.mp hz) hs.independent
    · intro z hz hz'
      have h₁ := (mem_sites.mp (Finset.mem_filter.mp hz).1).1.1
      have h₂ := (Finset.mem_filter.mp hz').2
      omega
    · exact fun a ha b hb => hno a (hI a ha).1 b (Finset.mem_filter.mp hb).1
  have hsize := hs.card
  have hle := Finset.card_le_card hs.pairs_subset
  have heq : P = I := Finset.eq_of_subset_of_card_le hs.pairs_subset (by omega)
  subst P
  have hnext (z : ℤ) (hz : z ∈ I) : z + (x : ℤ) ∈ D ∧ z + (x : ℤ) ≤ 545 - t := by
    have hem : z + (x : ℤ) ∈ E := by
      rw [hs.cover]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
    exact Finset.mem_filter.mp hem
  let M := I ∪ H
  have hdis : Disjoint I H := by
    exact Finset.disjoint_left.mpr fun z hz hm => (Finset.mem_filter.mp hm).2 (hI z hz).2
  have hM : M.card = 59 := by
    rw [show M = I ∪ H from rfl, Finset.card_union_of_disjoint hdis]
    omega
  have hMD : M ⊆ D := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (hI z h).1
    · exact (Finset.mem_filter.mp h).1
  have hind : ∀ z ∈ M, z + (x : ℤ) ∉ M := by
    intro z hz hm
    rcases Finset.mem_union.mp hz with h | h
    · rcases Finset.mem_union.mp hm with h' | h'
      · exact hs.independent z h h'
      · exact (Finset.mem_filter.mp h').2 (hnext z h).2
    · have := (Finset.mem_filter.mp h).2
      have := (mem_sites.mp (hMD hm)).1.2
      omega
  have href (z : ℤ) (hz : z ∈ M) : 546 - z ∈ M ∨ 546 - z - (x : ℤ) ∈ M := by
    have hD : 546 - z ∈ D := by
      rcases Finset.mem_union.mp hz with h | h
      · exact hpair z (hI z h).1 (hnext z h).1
      · exact hhi z (Finset.mem_filter.mp h).1 (lt_of_not_ge (Finset.mem_filter.mp h).2)
    by_cases hb : 546 - z ≤ 545 - t
    · have he : 546 - z ∈ E := Finset.mem_filter.mpr ⟨hD, hb⟩
      rw [hs.cover] at he
      rcases Finset.mem_union.mp he with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · obtain ⟨a, ha, he⟩ := Finset.mem_image.mp h
        rw [show 546 - z - (x : ℤ) = a by omega]
        exact Or.inr (Finset.mem_union_left _ ha)
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, hb⟩))
  let A := M.filter fun z => z ≤ 272
  have hlow : M.card ≤ 2 * A.card :=
    marks_above_le_below (by omega : 0 < (x : ℤ)) hind (fun hm => hmid (hMD hm)) href
  have hA (z : ℤ) (hz : z ∈ A) : z ∈ D ∧ z ≤ 272 :=
    ⟨hMD (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  have ha : ∀ z ∈ A, z + (x : ℤ) ∉ A :=
    fun z hz hm => hind z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hm).1
  have hcut := signed_sites_card_le hc hR ht hd 272 A A (by decide)
    (fun z hz => ⟨(hA z hz).1, by have := (hA z hz).2; omega⟩) hA ha ha
    (fun a ha b hb => hno a (hA a ha).1 b (hA b hb).1)
  omega

end ClassicalSchur.SparseTerminal
