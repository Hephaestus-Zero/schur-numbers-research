import ClassicalSchur.CoverWords545

/-!
# At least seven pairs are needed in a universal fixed test

One row of witness 8 forces the selection of an index x. For each such x,
one of seven other witnesses has no match there. Its six disjoint rows
still have to be hit after erasing x.
-/

namespace ClassicalSchur.CoverWords545

def separate : List (List ℕ) → Bool
  | [] => true
  | r :: rs => (r.all fun i => i ∉ rs.flatten) && separate rs

theorem length_le_hits {S : Finset ℕ} {rs : List (List ℕ)}
    (hd : separate rs = true) (hh : ∀ r ∈ rs, ∃ i ∈ S, i ∈ r) :
    rs.length ≤ S.card := by
  induction rs generalizing S with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨x, hx, hxr⟩ := hh r (by simp)
    simp only [separate, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hd
    have hn := hd.1 x hxr
    have tail : rs.length ≤ (S.erase x).card := by
      apply ih hd.2
      intro t ht
      obtain ⟨y, hy, hyt⟩ := hh t (List.mem_cons_of_mem _ ht)
      refine ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩, hyt⟩
      rintro rfl
      exact hn (List.mem_flatten.mpr ⟨t, ht, hyt⟩)
    rw [Finset.card_erase_of_mem hx] at tail
    have := Finset.card_pos.mpr ⟨x, hx⟩
    rw [List.length_cons]
    omega

private def groups : List (List (List ℕ)) :=
  [masks1, masks7, masks11, masks12, masks14, masks15, masks20]

private theorem groups_sub : ∀ g ∈ groups, ∀ r ∈ g, r ∈ constraints := by
  intro g hg r hr
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  simp only [constraints, List.mem_append]
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

set_option maxHeartbeats 4000000 in
private theorem groups_ok : ∀ g ∈ groups, separate g = true ∧ g.length = 6 := by
  decide +kernel

private def pivot := masks8.headD []

private theorem pivot_mem : pivot ∈ constraints := by
  have h : pivot ∈ masks8 := by decide +kernel
  simp only [constraints, List.mem_append, h, true_or, or_true]

private theorem pivot_missed : ∀ x ∈ pivot, ∃ g ∈ groups, x ∉ g.flatten := by
  decide +kernel

theorem seven_le_hits {S : Finset ℕ}
    (hh : ∀ r ∈ constraints, S ∩ r.toFinset ≠ ∅) : 7 ≤ S.card := by
  have hit : ∀ r ∈ constraints, ∃ x ∈ S, x ∈ r := by
    intro r hr
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (hh r hr)
    exact ⟨x, (Finset.mem_inter.mp hx).1, List.mem_toFinset.mp (Finset.mem_inter.mp hx).2⟩
  obtain ⟨x, hx, hxp⟩ := hit pivot pivot_mem
  obtain ⟨g, hg, hxg⟩ := pivot_missed x hxp
  obtain ⟨hd, hl⟩ := groups_ok g hg
  have h : g.length ≤ (S.erase x).card := by
    apply length_le_hits hd
    intro r hr
    obtain ⟨y, hy, hyr⟩ := hit r (groups_sub g hg r hr)
    refine ⟨y, Finset.mem_erase.mpr ⟨?_, hy⟩, hyr⟩
    rintro rfl
    exact hxg (List.mem_flatten.mpr ⟨r, hr, hyr⟩)
  rw [Finset.card_erase_of_mem hx] at h
  omega

/-- The sites of `S` in `[1, 545]`, folded into `[1, 273]` by `x ↦ min x (546 − x)`. -/
def foldedSites (S : Finset ℕ) : Finset ℕ :=
  (S.filter fun x => 1 ≤ x ∧ x ≤ 545).image fun x => min x (546 - x)

theorem foldedSites_range (S : Finset ℕ) : ∀ y ∈ foldedSites S, 1 ≤ y ∧ y ≤ 273 := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have := (Finset.mem_filter.mp hx).2
  omega

theorem foldedSites_card_le (S : Finset ℕ) : (foldedSites S).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

/-- Folding a universal set into `[1, 273]` keeps it universal: a site outside
`[1, 545]` never witnesses, because a Schur colouring of `[1, 545]` can be
recoloured there so that the site and its reflection differ. -/
theorem universal_fold {S : Finset ℕ} (hu : Universal S) : Universal (foldedSites S) := by
  intro c hc r
  classical
  let c' : ℕ → Fin 6 := fun i => if i = 0 then 0 else if 546 ≤ i then 1 else c i
  have hc' : SchurColoring 545 c' := by
    intro x y hx hy hxy he
    have ex : c' x = c x := by simp [c', show x ≠ 0 by omega, show ¬ 546 ≤ x by omega]
    have ey : c' y = c y := by simp [c', show y ≠ 0 by omega, show ¬ 546 ≤ y by omega]
    have exy : c' (x + y) = c (x + y) := by
      simp only [c']; rw [ite_eq_right (show ¬ x + y = 0 by omega),
        ite_eq_right (show ¬ 546 ≤ x + y by omega)]
    rw [ex, ey] at he
    rw [exy, ex]
    exact hc x y hx hy hxy he
  obtain ⟨x, hx, h1, h2⟩ := hu c' hc' r
  have hlo : x ≠ 0 := by
    rintro rfl
    simp [c'] at h1 h2
    rw [← h1] at h2
    exact absurd h2 (by decide)
  have hhi : x < 546 := by
    by_contra hge
    simp [c', show x ≠ 0 by omega, show 546 ≤ x by omega,
      show 546 - x = 0 by omega] at h1 h2
    rw [← h1] at h2
    exact absurd h2 (by decide)
  have g1 : c x = r := by
    simpa [c', hlo, show ¬ 546 ≤ x by omega] using h1
  have g2 : c (546 - x) = r := by
    simpa [c', show 546 - x ≠ 0 by omega, show ¬ 546 ≤ 546 - x by omega] using h2
  refine ⟨min x (546 - x), Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
    ⟨hx, by omega, by omega⟩, rfl⟩, ?_⟩
  rcases le_total x (546 - x) with hle | hle
  · rw [min_eq_left hle]; exact ⟨g1, g2⟩
  · rw [min_eq_right hle, show 546 - (546 - x) = x by omega]; exact ⟨g2, g1⟩

/-- Every universal set has at least seven sites. -/
theorem seven_le_universal {S : Finset ℕ} (hu : Universal S) : 7 ≤ S.card :=
  (seven_le_hits (hits_constraints _ (foldedSites_range S) (universal_fold hu))).trans
    (foldedSites_card_le S)

end ClassicalSchur.CoverWords545
