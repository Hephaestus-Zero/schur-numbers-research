/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ExclusivePalette182
import ClassicalSchur.SevenGapCertificates

/-!
# Seven restricted multiples in the projection modulo 182

The finite checks concern six actual sites per multiple and three special
sites. Every clause used by a refutation is checked against the step in
the original word. Rows may coincide. Only the two required majorities,
the seven palettes and ordinary Schur sums (including doubles) are used.

The variables for a site encode the terminal colour, the other special
colour and the named majority colour. The assignment below comes from
the word itself, so an at-most-one constraint is unnecessary.
-/

namespace ClassicalSchur.SevenGap

open Translated182 SevenColumnGeometry

/-- A special site or a lift of either sign of one of the seven multiples. -/
def Selected (d x : ℕ) : Prop :=
  residue x = 0 ∨ ∃ i ∈ [1, 2, 3, 4, 5, 8, 9],
    residue x = residue (i*d) ∨ residue x = -residue (i*d)

/-- Properness restricted to ordinary sums of selected sites. Values of the
word outside these sites play no role in the finite argument. -/
def ProperOnRows (w : ℕ → Fin 6) (d : ℕ) : Prop :=
  ∀ x y, 0 < x → 0 < y → x + y ≤ 546 →
    Selected d x → Selected d y → Selected d (x+y) →
    ¬ (w x = w y ∧ w y = w (x+y))

private theorem selected_change {d k x : ℕ}
    (hr : ∀ i, residue (i*k) = residue (i*d) ∨ residue (i*k) = -residue (i*d))
    (hx : Selected k x) : Selected d x := by
  rcases hx with hx | ⟨i, hi, hx⟩
  · exact Or.inl hx
  refine Or.inr ⟨i, hi, ?_⟩
  rcases hr i with he | he
  · rw [he] at hx
    exact hx
  · rw [he, neg_neg] at hx
    exact hx.symm

/-- The order flag is true when 182 has the terminal colour. -/
structure Configuration (w : ℕ → Fin 6) (d : ℕ) (e C D : Fin 6) (first : Bool) : Prop where
  proper : ProperOnRows w d
  lo : w 182 = if first then w 546 else e
  hi : w 364 = if first then e else w 546
  small : ∀ i ∈ [1, 2, 3], LiftPalette w (residue (i*d)) {w 546, e, D}
  large : ∀ i ∈ [4, 5, 8, 9], LiftPalette w (residue (i*d)) {w 546, e, C}
  two : residue (2*d) ∈ majority w D
  nine : residue (9*d) ∈ majority w C

variable {w : ℕ → Fin 6} {d : ℕ} {e C D : Fin 6} {first : Bool}

private def row (a : ℕ) : ℕ :=
  if a / 18 < 5 then a / 18 + 1 else if a / 18 = 5 then 8 else 9

private def base (d a : ℕ) : ℕ := row a * d % 182 + (a / 3 % 3) * 182

private def site (d a : ℕ) : ℕ :=
  if a / 9 % 2 = 0 then base d a else 546 - base d a

private def tag (a : ℕ) : ℕ :=
  if a % 3 < 2 then a % 3 else if row a ≤ 3 then 2 else 3

private def colour (w : ℕ → Fin 6) (e C D : Fin 6) (t : ℕ) : Fin 6 :=
  if t = 0 then w 546 else if t = 1 then e else if t = 2 then D else C

private def atom (w : ℕ → Fin 6) (d : ℕ) (e C D : Fin 6) (a : ℕ) : Prop :=
  w (site d a) = colour w e C D (tag a)

private def inRows (d x : ℕ) (rows : List ℕ) : Bool :=
  rows.any fun i => decide (residue x = residue (i*d) ∨ residue x = -residue (i*d))

private def palette (d a b c : ℕ) : Bool :=
  let x := site d a
  decide (0 < x ∧ x ≤ 546 ∧ site d b = x ∧ site d c = x ∧ tag a = 0 ∧ tag b = 1) &&
    ((tag c == 2 && inRows d x [1, 2, 3]) || (tag c == 3 && inRows d x [4, 5, 8, 9]))

private def matched (d a b : ℕ) : Bool :=
  let x := base d a
  let y := base d b
  decide (x < 546 ∧ y < 546 ∧ x ≠ y ∧ residue x = residue y ∧ tag a = tag b ∧
    (tag a = 2 ∧ residue x = residue (2*d) ∨ tag a = 3 ∧ residue x = residue (9*d)))

private def sum (x y z : ℕ) : Bool :=
  decide (0 < x ∧ x ≤ 546 ∧ 0 < y ∧ y ≤ 546 ∧ 0 < z ∧ z ≤ 546 ∧
    (x + y = z ∨ x + z = y ∨ y + z = x))

private def special (first : Bool) (t : ℕ) : ℕ :=
  if first = (t == 0) then 182 else 364

private def binary (d : ℕ) (first : Bool) (a b : ℕ) : Bool :=
  let x := site d a
  let y := site d b
  (tag a == tag b) &&
    (sum x x y || sum y y x ||
     (tag a == 0 && sum x y 546) ||
     (decide (tag a ≤ 1) && sum x y (special first (tag a))))

/-- Each accepted clause has a direct interpretation in the original word. -/
def accepts (d : ℕ) (first : Bool) : List Lit → Bool
  | [(a, true), (b, true), (c, true)] => palette d a b c
  | [(a, true), (b, true)] => matched d a b
  | [(a, false), (b, false)] => binary d first a b
  | [(a, false), (b, false), (c, false)] =>
    tag a == tag b && tag a == tag c && sum (site d a) (site d b) (site d c)
  | _ => false

private theorem site_selected (d a : ℕ) : Selected d (site d a) := by
  have hr : row a ∈ [1, 2, 3, 4, 5, 8, 9] := by
    simp only [row, List.mem_cons, List.not_mem_nil]
    split_ifs <;> omega
  refine Or.inr ⟨row a, hr, ?_⟩
  have hb : residue (base d a) = residue (row a * d) := by
    apply Fin.ext
    change (row a * d % 182 + a / 3 % 3 * 182) % 182 = row a * d % 182
    omega
  unfold site
  split
  · exact Or.inl hb
  · right
    rw [← hb]
    apply eq_neg_of_add_eq_zero_left
    apply Fin.ext
    change ((546 - base d a) % 182 + base d a % 182) % 182 = 0
    unfold base
    omega

private theorem special_selected (d : ℕ) (first : Bool) (t : ℕ) :
    Selected d (special first t) := by
  left
  unfold special
  split <;> rfl

private theorem inRows_mem {x : ℕ} {rows : List ℕ} {K : Finset (Fin 6)}
    (h : ∀ i ∈ rows, LiftPalette w (residue (i*d)) K) (hx : 0 < x) (hx' : x ≤ 546)
    (hr : inRows d x rows = true) : w x ∈ K := by
  obtain ⟨i, hi, he⟩ := List.any_eq_true.mp hr
  exact h i hi x hx hx' (of_decide_eq_true he)

private theorem palette_sound {a b c : ℕ} (h : Configuration w d e C D first)
    (hc : palette d a b c = true) :
    atom w d e C D a ∨ atom w d e C D b ∨ atom w d e C D c := by
  simp only [palette, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨hx, hx', hb, hc, ha', hb'⟩, hr⟩
  unfold atom
  rw [hb, hc, ha', hb']
  rcases hr with ⟨hc', hr⟩ | ⟨hc', hr⟩
  · rw [hc']
    simpa [colour] using inRows_mem h.small hx hx' hr
  · rw [hc']
    simpa [colour] using inRows_mem h.large hx hx' hr

private theorem hit_one {r : Fin 182} {i : Fin 6} {x y : ℕ} (hm : r ∈ majority w i)
    (hx : x < 546) (hy : y < 546) (hne : x ≠ y)
    (hxr : residue x = r) (hyr : residue y = r) :
    (w x = i ∧ w (546-x) = i) ∨ (w y = i ∧ w (546-y) = i) := by
  have h2 : 1 < (lifts w i r).card := mem_majority.mp hm
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h2
  have colx := column_members ⟨x, hx⟩ r hxr
  have coly := column_members ⟨y, hy⟩ r hyr
  change x = r.val ∨ x = r.val + 182 ∨ x = r.val + 364 at colx
  change y = r.val ∨ y = r.val + 182 ∨ y = r.val + 364 at coly
  have colu := column_members u r (mem_lifts.mp hu).2.2.1
  have colv := column_members v r (mem_lifts.mp hv).2.2.1
  have hne' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hit : ∃ z ∈ lifts w i r, z.val = x ∨ z.val = y := by
    by_contra! h
    obtain ⟨hux, huy⟩ := h u hu
    obtain ⟨hvx, hvy⟩ := h v hv
    omega
  obtain ⟨z, hz, he⟩ := hit
  obtain ⟨_, hmz, _, hzi⟩ := mem_lifts.mp hz
  rcases he with rfl | rfl
  · exact Or.inl ⟨hzi, hmz.symm.trans hzi⟩
  · exact Or.inr ⟨hzi, hmz.symm.trans hzi⟩

private theorem matched_sound {a b : ℕ} (h : Configuration w d e C D first)
    (hc : matched d a b = true) : atom w d e C D a ∨ atom w d e C D b := by
  simp only [matched, decide_eq_true_eq] at hc
  obtain ⟨ha, hb, hne, hr, ht, hm⟩ := hc
  have hm' : residue (base d a) ∈ majority w (colour w e C D (tag a)) := by
    rcases hm with ⟨ht, hc⟩ | ⟨ht, hc⟩
    · rw [ht, hc]
      exact h.two
    · rw [ht, hc]
      exact h.nine
  unfold atom
  rw [← ht]
  rcases hit_one hm' ha hb hne rfl hr.symm with ⟨hx, hx'⟩ | ⟨hy, hy'⟩
  · left
    unfold site
    split <;> assumption
  · right
    unfold site
    split <;> assumption

private theorem sum_sound {x y z : ℕ} {i : Fin 6} (hw : ProperOnRows w d)
    (sx : Selected d x) (sy : Selected d y) (sz : Selected d z)
    (hs : sum x y z = true) (hx : w x = i) (hy : w y = i) (hz : w z = i) : False := by
  simp only [sum, decide_eq_true_eq] at hs
  rcases hs with ⟨xp, xu, yp, yu, zp, zu, h | h | h⟩
  · exact hw x y xp yp (h ▸ zu) sx sy (h ▸ sz) ⟨hx.trans hy.symm, by rw [h, hy, hz]⟩
  · exact hw x z xp zp (h ▸ yu) sx sz (h ▸ sy) ⟨hx.trans hz.symm, by rw [h, hz, hy]⟩
  · exact hw y z yp zp (h ▸ xu) sy sz (h ▸ sx) ⟨hy.trans hz.symm, by rw [h, hz, hx]⟩

private theorem special_colour (h : Configuration w d e C D first) {t : ℕ} (ht : t ≤ 1) :
    w (special first t) = colour w e C D t := by
  have h0 := h.lo
  have h1 := h.hi
  interval_cases t <;> cases first <;> simp_all [special, colour]

private theorem binary_sound {a b : ℕ} (h : Configuration w d e C D first)
    (hc : binary d first a b = true) (ha : atom w d e C D a)
    (hb : atom w d e C D b) : False := by
  simp only [binary, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨ht, hs⟩ := hc
  unfold atom at ha hb
  rw [← ht] at hb
  have sa := site_selected d a
  have sb := site_selected d b
  rcases hs with ((hs | hs) | ⟨h0, hs⟩) | ⟨h1, hs⟩
  · exact sum_sound h.proper sa sa sb hs ha ha hb
  · exact sum_sound h.proper sb sb sa hs hb hb ha
  · exact sum_sound (z := 546) h.proper sa sb (.inl rfl) hs ha hb (by rw [h0]; rfl)
  · exact sum_sound h.proper sa sb (special_selected d first _) hs ha hb (special_colour h h1)

private theorem accepts_sound (h : Configuration w d e C D first) {c : List Lit}
    (hc : accepts d first c = true) : ∃ l ∈ c, TrueLit (atom w d e C D) l := by
  unfold accepts at hc
  split at hc
  · simpa [TrueLit] using palette_sound h hc
  · simpa [TrueLit] using matched_sound h hc
  · simp [TrueLit]
    exact or_iff_not_imp_left.mpr fun ha hb => binary_sound h hc (not_not.mp ha) hb
  · rename_i a b c
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hab, hac⟩, hs⟩ := hc
    simp [TrueLit]
    by_contra! hn
    obtain ⟨ha, hb, hc⟩ := hn
    unfold atom at ha hb hc
    rw [← hab] at hb
    rw [← hac] at hc
    exact sum_sound h.proper (site_selected d a) (site_selected d b) (site_selected d c)
      hs ha hb hc
  · contradiction

/-- A refutation applies to every original word whose step validates its clauses. -/
theorem exclude (h : Configuration w d e C D first) {f : List (List Lit)}
    (refute : ∀ p, Refute p f) (checked : f.all (accepts d first) = true) : False := by
  refine noModel (atom w d e C D) f (refute _) ?_
  intro c hc
  exact accepts_sound h (List.all_eq_true.mp checked c hc)

/-- Both orders are checked at every actual step in an interval. A single
refutation can serve several steps when its clauses are valid throughout. -/
private theorem exclude_range (lo hi : ℕ) {left right : List (List Lit)}
    (rl : ∀ p, Refute p left) (rr : ∀ p, Refute p right)
    (ok : (List.range' lo (hi + 1 - lo)).all
        (fun a => left.all (accepts a true) && right.all (accepts a false)) = true)
    (hl : lo ≤ d) (hr : d ≤ hi) (h : Configuration w d e C D first) : False := by
  have hd : d ∈ List.range' lo (hi + 1 - lo) := by
    exact List.mem_range'.mpr ⟨d - lo, by omega, by omega⟩
  have checks := List.all_eq_true.mp ok d hd
  simp only [Bool.and_eq_true] at checks
  cases first
  · exact exclude h rr checks.2
  · exact exclude h rl checks.1

set_option maxHeartbeats 6000000 in
theorem Configuration.impossible (h : Configuration w d e C D first)
    (hd : 1 ≤ d) (hd' : d ≤ 90) : False := by
  by_cases h20 : d ≤ 20
  · exact exclude_range 1 20 refute1L refute1E (by decide +kernel) hd h20 h
  by_cases h22 : d ≤ 22
  · exact exclude_range 21 22 refute11L refute11E (by decide +kernel) (by omega) h22 h
  by_cases h36 : d ≤ 36
  · exact exclude_range 23 36 refute12L refute12E (by decide +kernel) (by omega) h36 h
  by_cases h40 : d ≤ 40
  · exact exclude_range 37 40 refute19L refute19E (by decide +kernel) (by omega) h40 h
  by_cases h45 : d ≤ 45
  · exact exclude_range 41 45 refute22L refute22E (by decide +kernel) (by omega) h45 h
  by_cases h60 : d ≤ 60
  · exact exclude_range 46 60 refute23L refute23E (by decide +kernel) (by omega) h60 h
  by_cases h68 : d ≤ 68
  · exact exclude_range 61 68 refute32L refute32E (by decide +kernel) (by omega) h68 h
  by_cases h72 : d ≤ 72
  · exact exclude_range 69 72 refute36L refute36E (by decide +kernel) (by omega) h72 h
  by_cases h80 : d ≤ 80
  · exact exclude_range 73 80 refute37L refute37E (by decide +kernel) (by omega) h80 h
  exact exclude_range 81 90 refute41L refute41E (by decide +kernel) (by omega) hd' h

private theorem negate_step (i d : ℕ) :
    residue (i * (182 - d % 182)) = -residue (i*d) := by
  apply eq_neg_of_add_eq_zero_left
  apply Fin.ext
  change (i * (182 - d % 182) % 182 + i*d % 182) % 182 = 0
  rw [← Nat.mul_mod_mod i d 182, Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.mul_add,
      Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt d (by decide)))]
  simp

private theorem Configuration.change_step (h : Configuration w d e C D first) (k : ℕ)
    (hr : ∀ i, residue (i*k) = residue (i*d) ∨ residue (i*k) = -residue (i*d)) :
    Configuration w k e C D first := by
  refine ⟨?_, h.lo, h.hi, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy sx sy sxy
    exact h.proper x y hx hy hxy (selected_change hr sx) (selected_change hr sy)
      (selected_change hr sxy)
  · intro i hi
    rcases hr i with he | he <;> rw [he]
    · exact h.small i hi
    · exact (h.small i hi).neg
  · intro i hi
    rcases hr i with he | he <;> rw [he]
    · exact h.large i hi
    · exact (h.large i hi).neg
  · rcases hr 2 with he | he <;> rw [he]
    · exact h.two
    · exact majority_neg h.two
  · rcases hr 9 with he | he <;> rw [he]
    · exact h.nine
    · exact majority_neg h.nine

/-- Reduce to the 90 unsigned noncentral steps. At the two other residues
the required majority at the second multiple would be in column zero. -/
theorem Configuration.false_of_any_step (h : Configuration w d e C D first) : False := by
  by_cases hc : d % 182 = 0 ∨ d % 182 = 91
  · have he : residue (2*d) = residue 182 := by
      apply Fin.ext
      change 2 * d % 182 = 182 % 182
      omega
    have hm := h.two
    rw [he] at hm
    have hpair := hit_one (x := 182) (y := 364) hm (by decide) (by decide) (by decide) rfl rfl
    apply h.proper 182 182 (by decide) (by decide) (by decide)
      (.inl rfl) (.inl rfl) (.inl rfl)
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨rfl, ha.trans hb.symm⟩
    · exact ⟨rfl, hb.trans ha.symm⟩
  by_cases hs : d % 182 < 91
  · exact (h.change_step (d % 182) fun i =>
      Or.inl (Fin.ext (Nat.mul_mod_mod i d 182))).impossible (by omega) (by omega)
  · exact (h.change_step (182 - d % 182) fun i =>
      Or.inr (negate_step i d)).impossible (by omega) (by omega)

end ClassicalSchur.SevenGap

namespace ClassicalSchur.Translated182

/-- Properness on just the selected sites suffices to rule out the seven palettes
and two majorities. The step is arbitrary and the colours may coincide. -/
theorem no_seven_restricted_multiples_on_sites {w : ℕ → Fin 6} {d : ℕ}
    (hw : SevenGap.ProperOnRows w d) {e C D : Fin 6}
    (hs : (w 182 = w 546 ∧ w 364 = e) ∨ (w 182 = e ∧ w 364 = w 546))
    (hd : ∀ i ∈ [1, 2, 3], LiftPalette w (residue (i*d)) {w 546, e, D})
    (hc : ∀ i ∈ [4, 5, 8, 9], LiftPalette w (residue (i*d)) {w 546, e, C})
    (h2 : residue (2*d) ∈ majority w D) (h9 : residue (9*d) ∈ majority w C) : False := by
  rcases hs with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact (show SevenGap.Configuration w d e C D true from
      ⟨hw, hlo, hhi, hd, hc, h2, h9⟩).false_of_any_step
  · exact (show SevenGap.Configuration w d e C D false from
      ⟨hw, hlo, hhi, hd, hc, h2, h9⟩).false_of_any_step

/-- No proper word has these seven lift palettes and majorities at
multiples 2 and 9. The step is arbitrary and the colours may coincide. -/
theorem no_seven_restricted_multiples {w : ℕ → Fin 6} (hw : MixedPairCore.Proper 546 w)
    {d : ℕ} {e C D : Fin 6}
    (hs : (w 182 = w 546 ∧ w 364 = e) ∨ (w 182 = e ∧ w 364 = w 546))
    (hd : ∀ i ∈ [1, 2, 3], LiftPalette w (residue (i*d)) {w 546, e, D})
    (hc : ∀ i ∈ [4, 5, 8, 9], LiftPalette w (residue (i*d)) {w 546, e, C})
    (h2 : residue (2*d) ∈ majority w D) (h9 : residue (9*d) ∈ majority w C) : False := by
  apply no_seven_restricted_multiples_on_sites _ hs hd hc h2 h9
  intro x y hx hy hxy _ _ _
  exact hw x y hx hy hxy

end ClassicalSchur.Translated182
