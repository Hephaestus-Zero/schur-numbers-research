/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.FrozenPins545
import ClassicalSchur.Release

/-! # Identifying a tracked pattern from release counts

All conclusions about a pattern assume membership in the tracked family.
Class populations and a change at site 395 determine the pattern. A further
bound on possible additions to colour 1 determines the relabelling.
-/

namespace ClassicalSchur.Locked545

open scoped Classical

def reportPop (d : Fin 6) : ℕ := [81, 89, 124, 63, 116, 72][d.val]!

def population (w : ℕ → Fin 6) (d : Fin 6) : ℕ :=
  ((Finset.Icc 1 545).filter fun i => w i = d).card

def remaining (w : ℕ → Fin 6) (d e : Fin 6) : ℕ :=
  ((Finset.Icc 1 545).filter fun i => w i ≠ d ∧ w i ≠ e).card

/-- The five four-colour masks omitting label 0, in order of the other omitted label. -/
def FiveCounts (w : ℕ → Fin 6) : Prop :=
  remaining w 0 1 = 375 ∧ remaining w 0 2 = 340 ∧ remaining w 0 3 = 401 ∧
    remaining w 0 4 = 348 ∧ remaining w 0 5 = 392

private theorem population_add_remaining {w : ℕ → Fin 6} {d e : Fin 6} (hne : d ≠ e) :
    population w d + population w e + remaining w d e = 545 := by
  let S := Finset.Icc (1 : ℕ) 545
  have hfirst := Finset.card_filter_add_card_filter_not (s := S) (fun i => w i = d)
  have hsecond := Finset.card_filter_add_card_filter_not
    (s := S.filter fun i => w i ≠ d) (fun i => w i = e)
  have he : (S.filter fun i => w i ≠ d).filter (fun i => w i = e) =
      S.filter (fun i => w i = e) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro i _
    exact ⟨And.right, fun h => ⟨fun hd => hne (hd.symm.trans h), h⟩⟩
  rw [he, Finset.filter_filter] at hsecond
  change population w d + (S.filter fun i => w i ≠ d).card = S.card at hfirst
  change population w e + remaining w d e = (S.filter fun i => w i ≠ d).card at hsecond
  have hcard : S.card = 545 := by simp [S, Nat.card_Icc]
  omega

/-- Five complement counts and the interval cardinality determine the populations. -/
theorem population_of_five_counts {w : ℕ → Fin 6} (h : FiveCounts w) :
    ∀ d, population w d = reportPop d := by
  rcases h with ⟨h01, h02, h03, h04, h05⟩
  have htotal : ∑ d : Fin 6, population w d = 545 := by
    simpa [population, Nat.card_Icc] using
      (Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.Icc 1 545)
        (t := Finset.univ) (by intro i _; simp)).symm
  rw [Fin.sum_univ_six] at htotal
  have equation {d e : Fin 6} {k : ℕ} (hne : d ≠ e) (hk : remaining w d e = k) :
      population w d + population w e + k = 545 := by
    simpa only [hk] using population_add_remaining (w := w) hne
  have e01 := equation (by decide) h01
  have e02 := equation (by decide) h02
  have e03 := equation (by decide) h03
  have e04 := equation (by decide) h04
  have e05 := equation (by decide) h05
  intro d
  fin_cases d <;> simp [reportPop] <;> omega

/-- Old sites where a single change to d preserves properness. -/
noncomputable def newSites (w : ℕ → Fin 6) (d : Fin 6) : Finset ℕ :=
  (Finset.Icc 1 545).filter fun i =>
    w i ≠ d ∧ SchurColoring 545 (Function.update w i d)

theorem mem_newSites {w : ℕ → Fin 6} {i : ℕ} {d : Fin 6} :
    i ∈ newSites w d ↔ (i, d) ∈ Release.changes 545 w := by
  simp [newSites, Release.changes]

private theorem rename_update {w : ℕ → Fin 6} {d : Fin 6} {i : ℕ}
    (π : Equiv.Perm (Fin 6)) (hp : SchurColoring 545 (Function.update w i d)) :
    SchurColoring 545 (Function.update (π ∘ w) i (π d)) := by
  have he : Function.update (π ∘ w) i (π d) = π ∘ Function.update w i d := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he]
  exact hp.comp_perm π

/-- Counting all one-site options gives an upper bound even when the
corresponding changes cannot be performed together. -/
theorem population_add_newSites_le {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w))
    (hp : SchurColoring 545 w) (d : Fin 6) :
    population w d + (newSites w d).card ≤ (colourCapacity K (π d)).2 := by
  let s := (Finset.Icc 1 545).filter fun i => w i = d
  have hd : Disjoint s (newSites w d) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
  change s.card + _ ≤ _
  rw [← Finset.card_union_of_disjoint hd]
  refine le_trans (Finset.card_le_card ?_)
    (colourCapacity_update_upper hk hw (hp.comp_perm π) (π d))
  intro i hi
  rcases Finset.mem_union.mp hi with hs | ht
  · obtain ⟨h, he⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨h, Or.inl (congrArg π he)⟩
  · obtain ⟨h, hne, hu⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨h, Or.inr ⟨fun he => hne (π.injective he), rename_update π hu⟩⟩

/-- Every single change is confined to the unpinned positions. -/
theorem newSites_disjoint_fixedPins {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w)) (d : Fin 6) :
    Disjoint (newSites w d) (fixedPins K) := by
  apply Finset.disjoint_left.mpr
  intro i hi hpin
  obtain ⟨_, hne, hu⟩ := Finset.mem_filter.mp hi
  have hl : LockedCore.Locked 545 (fixedPins K) (π ∘ w) :=
    cores_locked hk hw (Equiv.refl _)
  have hb := hl i hpin (Function.update (π ∘ w) i (π d) i) (by
    rw [Function.update_self]
    exact fun h => hne (π.injective h.symm))
  obtain ⟨j, hj, hji, _⟩ := hb.other_edit (rename_update π hu)
  exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne hji _ _)

private def eligibleTwo : List ℕ :=
  (List.range' 1 545).filter fun i => !sourceBlocked cores[3]! 2 i

private theorem eligibleTwo_length : eligibleTwo.length = 96 := by decide +kernel

private theorem eligibleTwo_pairs :
    ∀ x ∈ ([98, 158, 205, 265] : List ℕ), x ∈ eligibleTwo ∧ x + 183 ∈ eligibleTwo := by
  decide +kernel

/-- If the eligible sites were exhausted, the pin at 183 would force both
ends of each of four disjoint pairs to be new sites. -/
theorem pattern4_hue_two {w : ℕ → Fin 6} (hw : Completes cores[3]! w)
    (hp : SchurColoring 545 w) (h89 : population w 2 = 89) :
    (newSites w 2).card ≤ 6 := by
  have hk : cores[3]! ∈ cores := by decide +kernel
  have hpin : w 183 = 2 :=
    Fin.ext (hw 183 2 (by decide) (by decide) (by decide +kernel) (by decide))
  let s := (Finset.Icc 1 545).filter fun i => w i = 2
  have hd : Disjoint s (newSites w 2) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hi).2
  have count : (s ∪ newSites w 2).card = 89 + (newSites w 2).card := by
    rw [Finset.card_union_of_disjoint hd, show s.card = 89 from h89]
  have changeAt {i : ℕ} (hi : i ∈ s ∪ newSites w 2) :
      i ∈ Finset.Icc 1 545 ∧ SchurColoring 545 (Function.update w i 2) := by
    rcases Finset.mem_union.mp hi with ho | hn
    · obtain ⟨hb, he⟩ := Finset.mem_filter.mp ho
      rw [Function.update_eq_self_iff.mpr he.symm]
      exact ⟨hb, hp⟩
    · obtain ⟨hb, _, hu⟩ := Finset.mem_filter.mp hn
      exact ⟨hb, hu⟩
  have sub : s ∪ newSites w 2 ⊆ eligibleTwo.toFinset := by
    intro i hi
    obtain ⟨hb, hu⟩ := changeAt hi
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hb
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨i-1, by omega, by omega⟩,
      by rw [unblocked_of_update hk hw hl hr hu]; rfl⟩
  have bound := eligibleTwo.toFinset_card_le.trans_eq eligibleTwo_length
  have max := (Finset.card_le_card sub).trans bound
  by_contra! h
  have full := Finset.eq_of_subset_of_card_le sub (by omega)
  have covered {i : ℕ} (hi : i ∈ eligibleTwo) :
      i ∈ Finset.Icc 1 545 ∧ SchurColoring 545 (Function.update w i 2) := by
    apply changeAt
    rw [full]
    exact List.mem_toFinset.mpr hi
  have pair {x : ℕ} (hx : x ∈ ([98, 158, 205, 265] : List ℕ)) :
      x ∈ newSites w 2 ∧ x + 183 ∈ newSites w 2 := by
    obtain ⟨h₁, h₂⟩ := eligibleTwo_pairs x hx
    obtain ⟨bx, px⟩ := covered h₁
    obtain ⟨by', py⟩ := covered h₂
    have hl := (Finset.mem_Icc.mp bx).1
    have hr := (Finset.mem_Icc.mp by').2
    have hn : 183 ≠ x := by simp at hx; omega
    refine ⟨Finset.mem_filter.mpr ⟨bx, ?_, px⟩, Finset.mem_filter.mpr ⟨by', ?_, py⟩⟩
    · intro he
      have hn' : 183 ≠ x + 183 := by omega
      exact py x 183 hl (by decide) hr
        (by rw [Function.update_of_ne hn', hpin]; simp [he]) (by simp [he])
    · intro he
      exact px x 183 hl (by decide) hr (by simp [hn, hpin]) (by simp [he])
  have h₁ := pair (x := 98) (by decide)
  have h₂ := pair (x := 158) (by decide)
  have h₃ := pair (x := 205) (by decide)
  have h₄ := pair (x := 265) (by decide)
  let t : Finset ℕ := {98, 281, 158, 341, 205, 388, 265, 448}
  have ht : t ⊆ newSites w 2 := by
    simp only [t, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2⟩
  have hcard : t.card = 8 := by decide
  have := Finset.card_le_card ht
  omega

private def capacityTable (K : List ℕ) : List (ℕ × ℕ) := List.ofFn (colourCapacity K)

private def allowed395 (K : List ℕ) : List (Fin 6) :=
  (List.finRange 6).filter fun d => !sourceBlocked K d 395

private theorem capacityTable_get (K : List ℕ) (d : Fin 6) :
    (capacityTable K).getD d.val (0, 0) = colourCapacity K d := by
  unfold capacityTable
  have hd : d.val < (List.ofFn (colourCapacity K)).length := by
    rw [List.length_ofFn]
    exact d.isLt
  rw [List.getD, List.getElem?_eq_getElem hd, Option.getD_some, List.getElem_ofFn]

section
set_option maxRecDepth 4096
private theorem capacity_4 : cores[3]! ∈ cores ∧
    capacityTable cores[3]! = [(65, 103), (82, 169), (70, 96), (54, 91), (86, 149), (66, 79)] ∧
    allowed395 cores[3]! = [4, 5] := by decide +kernel

private theorem capacity_9 : cores[8]! ∈ cores ∧
    capacityTable cores[8]! = [(70, 96), (94, 140), (57, 75), (68, 103), (89, 160), (66, 79)] ∧
    allowed395 cores[8]! = [1, 3] := by decide +kernel

private theorem capacity_22 : cores[21]! ∈ cores ∧
    capacityTable cores[21]! = [(72, 94), (66, 79), (68, 103), (90, 161), (91, 139), (59, 72)] ∧
    allowed395 cores[21]! = [2, 3] := by decide +kernel
end

/-- Row number, core population ranges, and the allowed colours at site 395. -/
private def alignmentOptions : List (ℕ × List (ℕ × ℕ) × List (Fin 6)) :=
  [(4, [(65,103), (82,169), (70,96), (54,91), (86,149), (66,79)], [4,5]),
   (9, [(70,96), (94,140), (57,75), (68,103), (89,160), (66,79)], [1,3]),
   (22, [(72,94), (66,79), (68,103), (90,161), (91,139), (59,72)], [2,3])]

set_option maxRecDepth 4096 in
private theorem free395 :
    cores.filter (fun K => decide (6 ≤ (K[394]?).getD 6)) =
      [cores[3]!, cores[8]!, cores[21]!] := by decide +kernel

private theorem options_of_change {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w))
    (h5 : 395 ∈ newSites w 5) :
    ∃ r, K = cores[r-1]! ∧ (r, capacityTable K, allowed395 K) ∈ alignmentOptions := by
  have h := Finset.disjoint_left.mp (newSites_disjoint_fixedPins π hk hw 5) h5
  have hf : K ∈ cores.filter (fun L => decide (6 ≤ (L[394]?).getD 6)) := by
    refine List.mem_filter.mpr ⟨hk, decide_eq_true (Nat.le_of_not_lt ?_)⟩
    exact fun hlt => h (Finset.mem_filter.mpr ⟨by decide, hlt⟩)
  rw [free395] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · refine ⟨4, rfl, ?_⟩
    rw [capacity_4.2.1, capacity_4.2.2]
    decide
  · refine ⟨9, rfl, ?_⟩
    rw [capacity_9.2.1, capacity_9.2.2]
    decide
  · refine ⟨22, rfl, ?_⟩
    rw [capacity_22.2.1, capacity_22.2.2]
    decide

private def fitsPop (table : List (ℕ × ℕ)) (d p : Fin 6) : Bool :=
  let bounds := table.getD p.val (0,0)
  decide (bounds.1 ≤ reportPop d ∧ reportPop d ≤ bounds.2)

set_option synthInstance.maxSize 512 in
/-- Test each population range as soon as its colour image is chosen. -/
private theorem check_alignment : ∀ t ∈ alignmentOptions,
    ∀ p₀, fitsPop t.2.1 0 p₀ = true →
    ∀ p₁, fitsPop t.2.1 1 p₁ = true →
    ∀ p₂, fitsPop t.2.1 2 p₂ = true →
    ∀ p₃, fitsPop t.2.1 3 p₃ = true →
    ∀ p₄, fitsPop t.2.1 4 p₄ = true →
    ∀ p₅, fitsPop t.2.1 5 p₅ = true →
      [p₀, p₁, p₂, p₃, p₄, p₅].Nodup → p₅ ∈ t.2.2 →
      t.1 = 4 ∧
      (p₁ ≠ 2 →
        ∀ a : Fin 6, a ≠ 2 → a ≠ 5 → ![p₀,p₁,p₂,p₃,p₄,p₅] a ∈ t.2.2 →
          a = 4 ∧ ∀ d : Fin 6, ![p₀,p₁,p₂,p₃,p₄,p₅] d = ![2,0,1,3,4,5] d) := by
  decide +kernel

private theorem check_pattern {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w))
    (hp : SchurColoring 545 w) (hc : FiveCounts w) (h5 : 395 ∈ newSites w 5) :
    K = cores[3]! ∧
      (7 ≤ (newSites w 1).card → w 395 ≠ 2 →
        w 395 = 4 ∧ ∀ d : Fin 6, π d = ![2,0,1,3,4,5] d) := by
  obtain ⟨r, hr, ht⟩ := options_of_change π hk hw h5
  have hpop := population_of_five_counts hc
  have h (d : Fin 6) : fitsPop (capacityTable K) d (π d) = true := by
    unfold fitsPop
    rw [capacityTable_get, ← hpop d]
    apply decide_eq_true
    constructor
    · simpa [Function.comp_apply, population] using colourCapacity_lower hk hw (π d)
    · exact le_trans (Nat.le_add_right _ _) (population_add_newSites_le π hk hw hp d)
  have hallowed : π 5 ∈ allowed395 K := by
    have hu := rename_update π (Finset.mem_filter.mp h5).2.2
    simp [allowed395, unblocked_of_update hk hw (by decide) (by decide) hu]
  have hn : [π 0, π 1, π 2, π 3, π 4, π 5].Nodup :=
    List.Nodup.map π.injective (by decide : ([0,1,2,3,4,5] : List (Fin 6)).Nodup)
  obtain ⟨hr', halign⟩ := check_alignment _ ht _ (h 0) _ (h 1) _ (h 2)
    _ (h 3) _ (h 4) _ (h 5) hn hallowed
  change r = 4 at hr'
  subst r
  refine ⟨hr, ?_⟩
  intro h7 ha
  have hp₁ : π 1 ≠ 2 := by
    intro he
    have h89 : population (π ∘ w) 2 = 89 := by
      rw [← he]
      simpa [population, reportPop] using hpop 1
    have hs : newSites w 1 ⊆ newSites (π ∘ w) 2 := by
      rw [← he]
      intro i hi
      obtain ⟨hi, hne, hu⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨hi, fun eq => hne (π.injective eq), rename_update π hu⟩
    rw [hr] at hw
    have hle := (Finset.card_le_card hs).trans (pattern4_hue_two hw (hp.comp_perm π) h89)
    omega
  have he (d : Fin 6) : ![π 0,π 1,π 2,π 3,π 4,π 5] d = π d := by
    fin_cases d <;> rfl
  have ha' : π (w 395) ∈ allowed395 K := by
    have hu : sourceBlocked K (π (w 395)) 395 = false :=
      unblocked_of_colour hk hw (hp.comp_perm π) (by decide) (by decide) rfl
    simp [allowed395, hu]
  obtain ⟨h4, hπ⟩ := halign hp₁ _ ha (Finset.mem_filter.mp h5).2.1
    (by rw [he]; exact ha')
  exact ⟨h4, fun d => (he d).symm.trans (hπ d)⟩

/-- The five mask counts and a legal single change to colour 5 at 395
select pattern 4 within the tracked family. -/
theorem pattern_of_five_counts {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w))
    (hp : SchurColoring 545 w) (hc : FiveCounts w) (h5 : 395 ∈ newSites w 5) :
    K = cores[3]! :=
  (check_pattern π hk hw hp hc h5).1

/-- If the old colour at 395 is different from 2, seven distinct possible
additions to colour 1 fix the whole map from source to pattern labels. -/
theorem alignment_of_five_counts {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w))
    (hp : SchurColoring 545 w) (hc : FiveCounts w) (h5 : 395 ∈ newSites w 5)
    (ha : w 395 ≠ 2) (h7 : 7 ≤ (newSites w 1).card) :
    K = cores[3]! ∧ w 395 = 4 ∧ ∀ d : Fin 6, π d = ![2,0,1,3,4,5] d := by
  obtain ⟨hr, h⟩ := check_pattern π hk hw hp hc h5
  exact ⟨hr, h h7 ha⟩

/-- No simultaneous transfer to frozen colours can contain a fixed pin.
Even an arbitrary completion has this property. -/
theorem transfer_disjoint_fixedPins {K : List ℕ} {w : ℕ → Fin 6}
    {R : Finset (Fin 6)} {D : Finset ℕ} (π : Equiv.Perm (Fin 6))
    (hk : K ∈ cores) (hw : Completes K (π ∘ w)) (hd : Release.Feasible 545 w R D) :
    Disjoint D (fixedPins K) := by
  obtain ⟨hs, f, hp, hf, keep⟩ := hd
  have hl : LockedCore.Locked 545 (fixedPins K) w := by
    simpa [Function.comp_def] using cores_locked hk hw π.symm
  apply Finset.disjoint_left.mpr
  intro i hi hpin
  have old : w i ∈ R := (Finset.mem_filter.mp (hs hi)).2
  have ne : f i ≠ w i := fun e => hf i hi (e.symm ▸ old)
  obtain ⟨x, hx, _, he⟩ := (hl i hpin (f i) ne).other_edit hp
  obtain ⟨hfixed, hchange⟩ := Finset.mem_filter.mp hx
  apply hchange
  apply keep x (Finset.mem_filter.mp hfixed).1
  intro hxd
  exact hf i hi (he ▸ (Finset.mem_filter.mp (hs hxd)).2)

/-- A feasible transfer has a proper witness completing the same tracked pattern. -/
theorem completes_of_feasible {K : List ℕ} {w : ℕ → Fin 6} {R : Finset (Fin 6)}
    {D : Finset ℕ} (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores)
    (hw : Completes K (π ∘ w)) (hd : Release.Feasible 545 w R D) :
    ∃ f, SchurColoring 545 f ∧ Completes K (π ∘ f) ∧ (∀ i ∈ D, f i ∉ R) ∧
      ∀ i ∈ Finset.Icc 1 545, i ∉ D → f i = w i := by
  have hdisjoint := transfer_disjoint_fixedPins π hk hw hd
  obtain ⟨_, f, hf, hmove, hkeep⟩ := hd
  refine ⟨f, hf, ?_, hmove, hkeep⟩
  intro i c hi hlo hentry hc
  have hinterval := Finset.mem_Icc.mpr ⟨hi, hlo⟩
  have hpin : i ∈ fixedPins K :=
    Finset.mem_filter.mpr ⟨hinterval, by simpa only [hentry, Option.getD_some] using hc⟩
  have hnot : i ∉ D := fun hm => Finset.disjoint_left.mp hdisjoint hm hpin
  simpa only [Function.comp_apply, hkeep i hinterval hnot] using hw i c hi hlo hentry hc

/-- For a proper tracked word, one released endpoint suffices. Every
maximal transfer leaves all fixed pins out of the transfer. -/
theorem tracked_repair_iff_maximal {K : List ℕ} {w : ℕ → Fin 6}
    {R : Finset (Fin 6)} {j : Fin 6} (π : Equiv.Perm (Fin 6))
    (hk : K ∈ cores) (hw : Completes K (π ∘ w)) (hp : SchurColoring 545 w) (hj : j ∈ R) :
    (∃ d, Release.Repair 545 w R d) ↔
      ∃ D, Release.MaximalTransfer 545 w R D ∧ Disjoint D (fixedPins K) ∧
        Release.Residual 545 w R D j := by
  have blocked (d : Fin 6) (_ : d ∉ R) :
      ¬ SchurColoring 546 (Function.update w 546 d) := by
    intro hc
    have hf := frozen_complement hk hw hc π.symm (R := ∅) (by
      intro i hi _
      have hu := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      simp [Function.update_of_ne (show i ≠ 546 by omega)])
    exact Finset.notMem_empty _ hf.1
  rw [Release.exists_repair_iff_representative hp hj blocked, Release.repair_iff_maximal hp hj]
  constructor
  · rintro ⟨D, hm, hr⟩
    exact ⟨D, hm, transfer_disjoint_fixedPins π hk hw hm.1, hr⟩
  · rintro ⟨D, hm, _, hr⟩
    exact ⟨D, hm, hr⟩

section Crossings

-- Keep elaboration from expanding the full product of sites and colours.
attribute [local irreducible] Release.changes newSites

/-- A unique crossing to a fixed destination can be required together
with any chosen released endpoint. In particular, the mask 0134 needs
only the branch with colour 5 at 395 if this is its unique crossing to 5. -/
theorem tracked_repair_iff_forced {K : List ℕ} {w : ℕ → Fin 6}
    {R : Finset (Fin 6)} {j d : Fin 6} {x : ℕ} (π : Equiv.Perm (Fin 6))
    (hk : K ∈ cores) (hw : Completes K (π ∘ w)) (hp : SchurColoring 545 w) (hj : j ∈ R)
    (hx : (x, d) ∈ Release.crossing 545 w R)
    (hu : ∀ i, (i, d) ∈ Release.crossing 545 w R → i = x) :
    (∃ e, Release.Repair 545 w R e) ↔
      ∃ v, SchurColoring 546 v ∧ Release.Freezes 545 w v R ∧ v 546 = j ∧ v x = d := by
  constructor
  · intro h
    obtain ⟨D, hm, _, hr⟩ := (tracked_repair_iff_maximal π hk hw hp hj).mp h
    obtain ⟨v, hv, hf, he⟩ := hm.1.repair hr
    obtain ⟨hp', hf', he'⟩ := Release.update_of_unique_crossing hp hv hf he hj hx hu
    exact ⟨_, hp', hf', he', Function.update_self _ _ _⟩
  · rintro ⟨v, hv, hf, he, _⟩
    exact ⟨j, v, hv, hf, he⟩

/-- The two crossing counts give the old-colour restriction and the
distinct additions needed by the alignment theorem. -/
theorem alignment_of_five_counts_and_crossings {K : List ℕ} {w : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6)) (hk : K ∈ cores) (hw : Completes K (π ∘ w))
    (hp : SchurColoring 545 w) (hc : FiveCounts w)
    (h5 : (395, 5) ∈ Release.crossing 545 w {0, 1, 3, 4})
    (h7 : 7 ≤ ((Release.crossing 545 w {2, 3, 4, 5}).filter fun p => p.2 = 1).card) :
    K = cores[3]! ∧ w 395 = 4 ∧ ∀ d : Fin 6, π d = ![2, 0, 1, 3, 4, 5] d := by
  classical
  rw [Release.crossing, Finset.mem_filter] at h5
  obtain ⟨hchange, hsource, _⟩ := h5
  have hn2 : w 395 ≠ 2 := by
    intro he
    change w 395 ∈ ({0, 1, 3, 4} : Finset (Fin 6)) at hsource
    rw [he] at hsource
    exact (by decide : (2 : Fin 6) ∉ ({0, 1, 3, 4} : Finset (Fin 6))) hsource
  refine alignment_of_five_counts π hk hw hp hc (mem_newSites.mpr hchange) hn2 (h7.trans ?_)
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro p hmem
    obtain ⟨hcross, hdest⟩ := Finset.mem_filter.mp hmem
    apply mem_newSites.mpr
    rw [show (p.1, 1) = p from Prod.ext rfl hdest.symm]
    rw [Release.crossing, Finset.mem_filter] at hcross
    exact hcross.1
  · intro a ha b hb he
    exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

end Crossings

end ClassicalSchur.Locked545
