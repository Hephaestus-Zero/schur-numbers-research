/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitImages545
import ClassicalSchur.UnitFeasibleCert545

/-!
# Which units can give a proper 545-site image?

The first count tests only the image. The second also requires properness
of its source. A positive witness is an explicit word in the fixed source
labelling. Negative proofs either reuse a membership tree with no targets
or find a monochromatic ordinary sum in the source or its image. Every
case is checked for the same source pattern and unit in both tables.
-/

namespace ClassicalSchur.Locked545.ImageCheck

/-- A *single* completion must work for both properness tests when
`both` is true. The source may be arbitrary when it is false. -/
def Feasible (K : List Nat) (u : Nat) (both : Bool) : Prop :=
  ∃ w : Nat → Fin 6, Completes K w ∧ SchurColoring 545 (unitImage u w) ∧
    (both = true → SchurColoring 545 w)

/-- Each unit residue appears at most once. Different units may use
different witness words. -/
noncomputable def feasibleUnits (K : List Nat) (both : Bool) : List Nat := by
  classical
  exact units.filter fun u => decide (Feasible K u both)

theorem feasible_iff_exists_perm {K : List Nat} {u : Nat} {both : Bool} :
    Feasible K u both ↔
      ∃ w : Nat → Fin 6, ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ w) ∧
        SchurColoring 545 (unitImage u w) ∧ (both = true → SchurColoring 545 w) := by
  constructor
  · rintro ⟨w, hw, hp, hb⟩
    exact ⟨w, Equiv.refl _, hw, hp, hb⟩
  · rintro ⟨w, π, hw, hp, hb⟩
    exact ⟨π ∘ w, hw, hp.comp_perm π, fun h => (hb h).comp_perm π⟩

private theorem colourBlocks_mark {w : Nat → Fin 6} {i n : Nat}
    (hi : 0 < i) (hin : i ≤ n) :
    (colourBlocks w n).testBit (546 * (w i).val + i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [colourBlocks, Nat.testBit_or, Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le hin with rfl | hlt
    · right
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · exact Or.inl (ih (by omega))

private theorem lowBits (n i : Nat) :
    ((1 <<< n) - 1 : Nat).testBit i = decide (i < n) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

private theorem colourSites_mark {w : Nat → Fin 6} {i : Nat}
    (hi : 0 < i) (hin : i ≤ 545) :
    (colourSites (colourBlocks w 545) (w i)).testBit i = true := by
  rw [colourSites, Nat.testBit_and, Nat.testBit_shiftRight, lowBits,
    colourBlocks_mark hi hin, Bool.true_and, decide_eq_true_eq]
  omega

theorem checkProper_sound {w : Nat → Fin 6} (h : checkProper w = true) :
    SchurColoring 545 w := by
  intro x y hx hy hxy h₁ h₂
  have hx' := List.all_eq_true.mp h (x - 1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel hx, beq_iff_eq] at hx'
  have hit := colourSites_mark (w := w) (i := x + y) (by omega) hxy
  have shifted := colourSites_mark (w := w) (i := y) hy (by omega)
  rw [h₂] at hit
  rw [← h₁] at shifted
  have bad := congrArg (fun n : Nat => n.testBit (x + y)) hx'
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
    hit, shifted, Nat.zero_testBit, show x + y ≥ x by omega, decide_true,
    Bool.true_and] at bad
  cases bad

private theorem checkFixed_pin {w : Nat → Fin 6} {i k c : Nat} {K : List Nat}
    (h : checkFixed w i K = true) (hk : K[k]? = some c) (hc : c < 6) :
    (w (i + k)).val = c := by
  induction K generalizing i k with
  | nil => simp at hk
  | cons d ds ih =>
      simp only [checkFixed, Bool.and_eq_true] at h
      cases k with
      | zero =>
          have hd : d = c := by simpa using hk
          simpa [hd, show c ≠ 6 by omega] using h.1
      | succ k =>
          rw [show i + (k + 1) = (i + 1) + k by omega]
          exact ih h.2 (by simpa using hk)

theorem checkFixed_sound {K : List Nat} {w : Nat → Fin 6}
    (h : checkFixed w 1 K = true) : Completes K w := by
  intro i c hn _ hk hd
  have hpin := checkFixed_pin h hk hd
  rwa [show 1 + (i - 1) = i by omega] at hpin

theorem checkWord_sound {K : List Nat} {u p : Nat} {both : Bool}
    (h : checkWord K u p both = true) : Feasible K u both := by
  simp only [checkWord, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hi⟩, hb⟩ := h
  refine ⟨readWord p, checkFixed_sound hc, checkProper_sound hi, ?_⟩
  intro he
  apply checkProper_sound
  simpa [he] using hb

theorem hasTarget_of_check {u m : Nat} {w : Nat → Fin 6} {t : Tree}
    (hm : Known m w) (hp : SchurColoring 545 (unitImage u w))
    (ht : check u m t = true) : hasTarget t = true := by
  induction t generalizing m with
  | clash a b d => exact (clash_false hm hp ht).elim
  | target j ρ => rfl
  | branch i t0 t1 t2 t3 t4 t5 ih0 ih1 ih2 ih3 ih4 ih5 =>
    simp only [check, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ht
    rw [hasTarget]
    rcases hm.cases_addPin (u * i % 546) with h|h|h|h|h|h
    · simp only [ih0 h h0, Bool.true_or]
    · simp only [ih1 h h1, Bool.true_or, Bool.or_true]
    · simp only [ih2 h h2, Bool.true_or, Bool.or_true]
    · simp only [ih3 h h3, Bool.true_or, Bool.or_true]
    · simp only [ih4 h h4, Bool.true_or, Bool.or_true]
    · simp only [ih5 h h5, Bool.or_true]

private theorem proper_one {w : Nat → Fin 6} (hs : SchurColoring 545 w) :
    SchurColoring 545 (unitImage 1 w) := by
  intro a b ha hb hab
  simp only [unitImage, one_mul, Nat.mod_eq_of_lt (by omega : a < 546),
    Nat.mod_eq_of_lt (by omega : b < 546), Nat.mod_eq_of_lt (by omega : a + b < 546)]
  exact hs a b ha hb hab

theorem checkDual_sound {u m : Nat} {w : Nat → Fin 6} {t : Dual}
    (hm : Known m w) (hs : SchurColoring 545 w)
    (hp : SchurColoring 545 (unitImage u w)) (ht : checkDual u m t = true) : False := by
  induction t generalizing m with
  | sourceClash a b d => exact clash_false hm (proper_one hs) ht
  | imageClash a b d => exact clash_false hm hp ht
  | branch i t0 t1 t2 t3 t4 t5 ih0 ih1 ih2 ih3 ih4 ih5 =>
    simp only [checkDual, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ht
    rcases hm.cases_addPin i with h|h|h|h|h|h
    · exact ih0 h h0
    · exact ih1 h h1
    · exact ih2 h h2
    · exact ih3 h h3
    · exact ih4 h h4
    · exact ih5 h h5

theorem checkVerdict_sound {K : List Nat} {u : Nat} {t : Tree} {e : Verdict} (both : Bool)
    (ht : check u (pinMask K) t = true) (he : checkVerdict K u t e = true) :
    Feasible K u both ↔ permitted both e = true := by
  cases e with
  | absent =>
    simp only [checkVerdict, Bool.not_eq_true'] at he
    simp only [permitted, Bool.false_eq_true, iff_false]
    rintro ⟨w, hw, hp, _⟩
    have := hasTarget_of_check (known_pinMask hw) hp ht
    simp [he] at this
  | image p refutation =>
    simp only [checkVerdict, Bool.and_eq_true] at he
    cases both with
    | false => exact ⟨fun _ => rfl, fun _ => checkWord_sound he.1⟩
    | true =>
      simp only [permitted, Bool.not_true, Bool.false_eq_true, iff_false]
      rintro ⟨w, hw, hp, hs⟩
      exact checkDual_sound (known_pinMask hw) (hs rfl) hp he.2
  | pair p =>
    obtain ⟨w, hw, hp, hs⟩ := checkWord_sound (K := K) (u := u) (p := p) (both := true) he
    exact ⟨fun _ => rfl, fun _ => ⟨w, hw, hp, fun _ => hs rfl⟩⟩

open scoped Classical in
private theorem count_matching {K : List Nat} {us : List Nat} {ts : List Tree}
    {es : List Verdict} (both : Bool)
    (ht : checkTrees (pinMask K) us ts = true)
    (he : checkVerdicts K us ts es = true) :
    (us.filter (fun u => decide (Feasible K u both))).length =
      (es.filter (permitted both)).length := by
  induction us generalizing ts es with
  | nil =>
      cases ts <;> cases es <;> simp_all [checkTrees, checkVerdicts]
  | cons u us ih =>
      cases ts with
      | nil => simp [checkTrees] at ht
      | cons t ts =>
          cases es with
          | nil => simp [checkVerdicts] at he
          | cons e es =>
              simp only [checkTrees, Bool.and_eq_true] at ht
              simp only [checkVerdicts, Bool.and_eq_true] at he
              have hb : decide (Feasible K u both) = permitted both e := by
                apply Bool.eq_iff_iff.mpr
                simpa only [decide_eq_true_eq] using checkVerdict_sound both ht.1 he.1
              have htail := ih ht.2 he.2
              simp only [List.filter_cons, hb]
              cases permitted both e <;> simp [htail]

theorem counts_of_counted {K : List Nat} (h : Counted K) :
    (feasibleUnits K false).length = (if K = cores[3]! then 32 else 12) ∧
      (feasibleUnits K true).length = (if K = cores[3]! then 20 else 12) := by
  obtain ⟨ts, es, ht, he, hfalse, htrue⟩ := h
  unfold checkRow at ht
  have h₁ := count_matching (K := K) (us := units)
    (ts := ts) (es := es) false ht he
  have h₂ := count_matching (K := K) (us := units)
    (ts := ts) (es := es) true ht he
  exact ⟨h₁.trans hfalse, h₂.trans htrue⟩

private theorem totals_of_row_counts
    (hrows : ∀ K ∈ cores,
      (feasibleUnits K false).length = (if K = cores[3]! then 32 else 12) ∧
      (feasibleUnits K true).length = (if K = cores[3]! then 20 else 12)) :
    (cores.map (fun K => (feasibleUnits K false).length)).sum = 296 ∧
      (cores.map (fun K => (feasibleUnits K true).length)).sum = 284 := by
  constructor
  · calc
      _ = (cores.map (fun K => if K = cores[3]! then 32 else 12)).sum :=
        congrArg List.sum (List.map_congr_left fun K hK => (hrows K hK).1)
      _ = 296 := by decide +kernel
  · calc
      _ = (cores.map (fun K => if K = cores[3]! then 20 else 12)).sum :=
        congrArg List.sum (List.map_congr_left fun K hK => (hrows K hK).2)
      _ = 284 := by decide +kernel

/-- The finite domain is a product of 23 distinct patterns and 144 distinct units. -/
theorem unit_domain :
    cores.length = 23 ∧ cores.Nodup ∧ units.length = 144 ∧ units.Nodup := by
  decide +kernel

theorem mem_units {u : Nat} : u ∈ units ↔ u < 546 ∧ u.Coprime 546 := by
  simp only [units, List.mem_filter, List.mem_range, beq_iff_eq, Nat.Coprime]

/-- Each nonexceptional pattern admits exactly twelve multipliers for
both questions. Pattern four admits 32 for a proper image and 20 when
the same word must also be proper before multiplication. -/
theorem feasible_units_per_pattern {K : List Nat} (hK : K ∈ cores) :
    (feasibleUnits K false).length = (if K = cores[3]! then 32 else 12) ∧
    (feasibleUnits K true).length = (if K = cores[3]! then 20 else 12) :=
  counts_of_counted (allCounts K hK)

/-- Count pairs of a source pattern and a unit, once per pair regardless
of the number of witnessing words or destination patterns. -/
theorem feasible_unit_totals :
    (cores.map (fun K => (feasibleUnits K false).length)).sum = 296 ∧
    (cores.map (fun K => (feasibleUnits K true).length)).sum = 284 :=
  totals_of_row_counts fun _ hk => feasible_units_per_pattern hk

end ClassicalSchur.Locked545.ImageCheck
