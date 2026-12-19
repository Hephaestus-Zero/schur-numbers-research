import ClassicalSchur.MatchedParity545

/-!
# Translation by a doubled matched residue

The parity argument in `research/edit-bound-545/README.md`
only requires a reflection for the first summand. Thus a doubled matched
residue constrains the projection of the entire colour class.
-/

namespace ClassicalSchur

open Finset

variable {k : ℕ} {w : ℕ → Fin k} {i : Fin k} {a x : ℕ}

/-- Project every site of colour `i`, including those with unmatched reflections. -/
def colourSupport545 (w : ℕ → Fin k) (i : Fin k) : Finset (ZMod 273) :=
  ((Icc 1 545).filter fun b => w b = i).image fun b : ℕ => (b : ZMod 273)

/-- Project every site of `[1, 2h − 1]` of colour `i` to `ℤ/h`. -/
def colourSupportAt (h : ℕ) (w : ℕ → Fin k) (i : Fin k) : Finset (ZMod h) :=
  ((Icc 1 (2 * h - 1)).filter fun b => w b = i).image fun b : ℕ => (b : ZMod h)

private theorem two_lifts {h x a : ℕ} (hpos : 0 < h) (hx : x ≤ 2 * h - 1)
    (ha : a ≤ 2 * h - 1) (heq : x % h = a % h) : x = a ∨ x = a + h ∨ a = x + h := by
  have e1 := Nat.div_add_mod x h
  have e2 := Nat.div_add_mod a h
  rw [heq] at e1
  have q1 : x / h < 2 := by
    by_contra hq
    have := Nat.mul_le_mul_left h (show 2 ≤ x / h by omega)
    omega
  have q2 : a / h < 2 := by
    by_contra hq
    have := Nat.mul_le_mul_left h (show 2 ≤ a / h by omega)
    omega
  generalize x / h = s at e1 q1
  generalize a / h = t at e2 q2
  interval_cases s <;> interval_cases t <;> omega

/-- For odd `h`, if two distinct matched lifts have the same colour,
translating that colour's projected support by their residue misses the
support entirely. -/
theorem doubledMatchedDisjoint_odd {h : ℕ} (hh : h % 2 = 1)
    (hw : SchurColoring (2 * h - 1) w)
    (ha : MatchedAt h w i a) (hx : MatchedAt h w i x)
    (hne : x ≠ a) (heq : x % h = a % h) :
    Disjoint ((colourSupportAt h w i).image fun b => (a : ZMod h) + b)
      (colourSupportAt h w i) := by
  have hpos : 0 < h := by omega
  apply disjoint_left.mpr
  intro y hy hd
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  obtain ⟨d, hd, hsum⟩ := mem_image.mp hd
  obtain ⟨⟨hb, hb'⟩, hbi⟩ := (mem_filter.trans (and_congr_left' mem_Icc)).mp hb
  obtain ⟨⟨hd, hd'⟩, hdi⟩ := (mem_filter.trans (and_congr_left' mem_Icc)).mp hd
  have hs : (a + b) % h = d % h := by
    rw [← Nat.cast_add] at hsum
    exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mp hsum).symm
  have hs' : (x + b) % h = d % h := by rw [Nat.add_mod, heq, ← Nat.add_mod, hs]
  have p := matchedParity_odd hh hw ha hb hb' hbi hd hd' hdi hs
  have q := matchedParity_odd hh hw hx hb hb' hbi hd hd' hdi hs'
  rcases two_lifts hpos hx.2.1 ha.2.1 heq with e | e | e
  · exact hne e
  · subst e; omega
  · subst e; omega

/-- For odd `h`, a doubled matched residue limits the projected colour to
`(h − 1)/2` residues: `2|S| + 1 ≤ h`. -/
theorem doubledMatchedCard_odd {h : ℕ} [NeZero h] (hh : h % 2 = 1)
    (hw : SchurColoring (2 * h - 1) w)
    (ha : MatchedAt h w i a) (hx : MatchedAt h w i x)
    (hne : x ≠ a) (heq : x % h = a % h) :
    2 * (colourSupportAt h w i).card + 1 ≤ h := by
  have hd := doubledMatchedDisjoint_odd hh hw ha hx hne heq
  have bound := card_le_univ (((colourSupportAt h w i).image fun b => (a : ZMod h) + b) ∪
    colourSupportAt h w i)
  rw [card_union_of_disjoint hd, card_image_of_injective _ (add_right_injective _),
    ZMod.card] at bound
  omega

/-- If two distinct matched lifts have the same colour, translating that
colour's projected support by their residue misses the support entirely. -/
theorem doubledMatchedDisjoint545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273) :
    Disjoint ((colourSupport545 w i).image fun b => (a : ZMod 273) + b)
      (colourSupport545 w i) :=
  doubledMatchedDisjoint_odd (h := 273) (by decide) hw ha hx hne heq

/-- A doubled matched residue limits the full projected colour to 136 residues. -/
theorem doubledMatchedCard545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273) :
    (colourSupport545 w i).card ≤ 136 := by
  have := doubledMatchedCard_odd (h := 273) (by decide) hw ha hx hne heq
  rw [show colourSupportAt 273 w i = colourSupport545 w i from rfl] at this
  omega


private theorem cycleVisits (f : ℕ → ℕ) (m : ℕ) (hw : f m = f 0)
    (h : ∀ j, f j + f (j + 1) ≤ 1) : ∑ j ∈ range m, f j ≤ m / 2 := by
  have shift := (sum_range_succ f m).symm.trans (sum_range_succ' f m)
  rw [hw] at shift
  have total := sum_le_sum (s := range m) (fun j _ => h j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at total
  omega

/-- Each walk of length `m` closes up, so at most `⌊m/2⌋` of its visits
lie in the projected colour. Summing over starts counts each residue `m`
times. Odd periods give the stronger bound. -/
theorem doubledMatchedCycle_odd {h : ℕ} [NeZero h] (hh : h % 2 = 1)
    (hw : SchurColoring (2 * h - 1) w)
    (ha : MatchedAt h w i a) (hx : MatchedAt h w i x)
    (hne : x ≠ a) (heq : x % h = a % h)
    (m : ℕ) (hm : m • (a : ZMod h) = 0) :
    m * (colourSupportAt h w i).card ≤ h * (m / 2) := by
  have disj := disjoint_left.mp (doubledMatchedDisjoint_odd hh hw ha hx hne heq)
  let S := colourSupportAt h w i
  let f : ZMod h → ℕ := fun y => if y ∈ S then 1 else 0
  have localBound (z : ZMod h) :
      ∑ j ∈ range m, f (z + j • (a : ZMod h)) ≤ m / 2 := by
    apply cycleVisits (fun j => f (z + j • (a : ZMod h))) m (by simp [hm])
    intro j
    rw [succ_nsmul, ← add_assoc, add_comm (z + _)]
    by_cases hz : z + j • (a : ZMod h) ∈ S
    · have hm' := disj (mem_image_of_mem (fun y => (a : ZMod h) + y) hz)
      simp only [f, ite_eq_left hz, ite_eq_right
        (show (a : ZMod h) + (z + j • (a : ZMod h)) ∉ S from hm'), add_zero, le_refl]
    · simp only [f, ite_eq_right hz, zero_add]
      split <;> decide
  have col (j : ℕ) : ∑ z : ZMod h, f (z + j • (a : ZMod h)) = S.card := by
    refine (Equiv.sum_comp (Equiv.addRight (j • (a : ZMod h))) f).trans ?_
    simp [f]
  have total := sum_le_sum (s := univ) (fun z _ => localBound z)
  rw [sum_comm] at total
  simpa only [col, sum_const, card_range, card_univ, ZMod.card, smul_eq_mul] using total

/-- For odd `h`, each of the `gcd h a` odd orbits costs at least one unused
place when we pack the support and its translate. -/
theorem doubledMatchedGcd_odd {h : ℕ} [NeZero h] (hh : h % 2 = 1)
    (hw : SchurColoring (2 * h - 1) w)
    (ha : MatchedAt h w i a) (hx : MatchedAt h w i x)
    (hne : x ≠ a) (heq : x % h = a % h) :
    2 * (colourSupportAt h w i).card + Nat.gcd h a ≤ h := by
  let g := Nat.gcd h a
  let m := h / g
  have hgm : g * m = h := Nat.mul_div_cancel' (Nat.gcd_dvd_left h a)
  have hm : m • (a : ZMod h) = 0 := by
    rw [show m = addOrderOf (a : ZMod h) from (ZMod.addOrderOf_coe a (NeZero.ne h)).symm]
    exact addOrderOf_nsmul_eq_zero _
  have bound := doubledMatchedCycle_odd hh hw ha hx hne heq m hm
  have odd : m % 2 = 1 := by
    have h2 : (g * m) % 2 = 1 := by rw [hgm]; exact hh
    rw [Nat.mul_mod] at h2
    by_contra! h'
    rw [show m % 2 = 0 by omega] at h2
    simp at h2
  change 2 * (colourSupportAt h w i).card + g ≤ h
  have hpos : 0 < m := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hgm; exact NeZero.ne h hgm.symm)
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hmh : m * h = 2 * (h * (m / 2)) + h := by
    have e := Nat.div_add_mod m 2
    rw [odd] at e
    calc m * h = (2 * (m / 2) + 1) * h := by rw [e]
      _ = 2 * (h * (m / 2)) + h := by ring
  rw [Nat.mul_add, Nat.mul_comm m g, hgm, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  omega

/-- Each walk of length `m` closes up, so at most `⌊m/2⌋` of its visits
lie in the projected colour. Summing over starts counts each residue `m`
times. Odd periods give the stronger bound. -/
theorem doubledMatchedCycle545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273)
    (m : ℕ) (hm : m • (a : ZMod 273) = 0) :
    m * (colourSupport545 w i).card ≤ 273 * (m / 2) :=
  doubledMatchedCycle_odd (h := 273) (by decide) hw ha hx hne heq m hm

/-- Each of the `gcd 273 a` odd orbits costs at least one unused place
when we pack the support and its translate. -/
theorem doubledMatchedGcd545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273) :
    2 * (colourSupport545 w i).card + Nat.gcd 273 a ≤ 273 :=
  doubledMatchedGcd_odd (h := 273) (by decide) hw ha hx hne heq

end ClassicalSchur
