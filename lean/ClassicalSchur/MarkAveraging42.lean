import ClassicalSchur.SevenColumnCounting

/-! Indexed averaging for an 18-mark family on 42 shifts. The coverage
and clean-overlap assumptions are supplied by the caller. -/
namespace ClassicalSchur.MarkAveraging42

/-- A maximum overlap of an indexed family bounds the total incidence count.
Repeated marks at different indices are counted separately. -/
theorem maximum_overlap_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (r : ℕ) (hne : translations.Nonempty)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = r) :
    ∃ t ∈ translations, (∀ u ∈ translations,
      (sites ∩ marks u).card ≤ (sites ∩ marks t).card) ∧
      r * sites.card ≤ translations.card * (sites ∩ marks t).card := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image translations
    (fun t => (sites ∩ marks t).card) hne
  exact ⟨t, ht, hmax, SevenColumnCounting.indexed_incidence_bound
    translations sites marks r _ hcover hmax⟩

/-- An 18-mark maximum overlap on 42 shifts is at least
`ceil (3 * (2*j + 1) / 7)` when the site set has more than `2*j`
elements, and at most `j` under the supplied clean-overlap cap. The lower
bound is expressed without division as `3 * (2*j + 1) ≤ 7*h`. -/
theorem eighteen_marks_maximum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (translations : Finset α) (sites : Finset β) (marks : α → Finset β)
    (j : ℕ) (hcount : translations.card = 42)
    (hcover : ∀ x ∈ sites, (translations.filter fun t => x ∈ marks t).card = 18)
    (hlarge : 2 * j < sites.card)
    (hoverlap : ∀ t ∈ translations, (sites ∩ marks t).card ≤ j) :
    ∃ t ∈ translations, (∀ u ∈ translations,
      (sites ∩ marks u).card ≤ (sites ∩ marks t).card) ∧
      3 * (2 * j + 1) ≤ 7 * (sites ∩ marks t).card ∧
      (sites ∩ marks t).card ≤ j := by
  have hne : translations.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨t, ht, hmax, hsum⟩ := maximum_overlap_bound translations sites marks 18 hne hcover
  refine ⟨t, ht, hmax, ?_, hoverlap t ht⟩
  rw [hcount] at hsum
  omega

end ClassicalSchur.MarkAveraging42
