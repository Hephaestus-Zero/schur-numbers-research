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

/-- If two distinct matched lifts have the same colour, translating that
colour's projected support by their residue misses the support entirely. -/
theorem doubledMatchedDisjoint545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273) :
    Disjoint ((colourSupport545 w i).image fun b => (a : ZMod 273) + b)
      (colourSupport545 w i) := by
  apply disjoint_left.mpr
  intro y hy hd
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
  obtain ⟨d, hd, hsum⟩ := mem_image.mp hd
  obtain ⟨⟨hb, hb'⟩, hbi⟩ := (mem_filter.trans (and_congr_left' mem_Icc)).mp hb
  obtain ⟨⟨hd, hd'⟩, hdi⟩ := (mem_filter.trans (and_congr_left' mem_Icc)).mp hd
  have hs : (a + b) % 273 = d % 273 := by
    rw [← Nat.cast_add] at hsum
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hsum.symm
  have hs' : (x + b) % 273 = d % 273 := by rw [Nat.add_mod, heq, ← Nat.add_mod, hs]
  have p := matchedParity545 hw ha hb hb' hbi hd hd' hdi hs
  have q := matchedParity545 hw hx hb hb' hbi hd hd' hdi hs'
  have ha' := ha.2.1
  have hx' := hx.2.1
  have cases : x = a ∨ x = a + 273 ∨ a = x + 273 := by
    clear * - hx' ha' heq
    omega
  clear * - cases hne p q
  omega

/-- A doubled matched residue limits the full projected colour to 136 residues. -/
theorem doubledMatchedCard545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273) :
    (colourSupport545 w i).card ≤ 136 := by
  have h := doubledMatchedDisjoint545 hw ha hx hne heq
  have bound := card_le_univ (((colourSupport545 w i).image fun b => (a : ZMod 273) + b) ∪
    colourSupport545 w i)
  rw [card_union_of_disjoint h, card_image_of_injective _ (add_right_injective _),
    ZMod.card] at bound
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
theorem doubledMatchedCycle545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273)
    (m : ℕ) (hm : m • (a : ZMod 273) = 0) :
    m * (colourSupport545 w i).card ≤ 273 * (m / 2) := by
  have disj := disjoint_left.mp (doubledMatchedDisjoint545 hw ha hx hne heq)
  let S := colourSupport545 w i
  let f : ZMod 273 → ℕ := fun y => if y ∈ S then 1 else 0
  have localBound (z : ZMod 273) :
      ∑ j ∈ range m, f (z + j • (a : ZMod 273)) ≤ m / 2 := by
    apply cycleVisits (fun j => f (z + j • (a : ZMod 273))) m (by simp [hm])
    intro j
    rw [succ_nsmul, ← add_assoc, add_comm (z + _)]
    by_cases h : z + j • (a : ZMod 273) ∈ S
    · have hm' := disj (mem_image_of_mem (fun y => (a : ZMod 273) + y) h)
      simp only [f, ite_eq_left h, ite_eq_right (show (a : ZMod 273) + (z + j • (a : ZMod 273)) ∉ S from hm'), add_zero, le_refl]
    · simp only [f, ite_eq_right h, zero_add]
      split <;> decide
  have col (j : ℕ) : ∑ z : ZMod 273, f (z + j • (a : ZMod 273)) = S.card := by
    refine (Equiv.sum_comp (Equiv.addRight (j • (a : ZMod 273))) f).trans ?_
    simp [f]
  have total := sum_le_sum (s := univ) (fun z _ => localBound z)
  rw [sum_comm] at total
  simpa only [col, sum_const, card_range, card_univ, ZMod.card, smul_eq_mul] using total


/-- Each of the `gcd 273 a` odd orbits costs at least one unused place
when we pack the support and its translate. -/
theorem doubledMatchedGcd545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hx : Matched545 w i x)
    (hne : x ≠ a) (heq : x % 273 = a % 273) :
    2 * (colourSupport545 w i).card + Nat.gcd 273 a ≤ 273 := by
  let g := Nat.gcd 273 a
  let m := 273 / g
  have hgm : g * m = 273 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 273 a)
  have hm : m • (a : ZMod 273) = 0 := by
    rw [show m = addOrderOf (a : ZMod 273) from (ZMod.addOrderOf_coe a (by decide)).symm]
    exact addOrderOf_nsmul_eq_zero _
  have bound := doubledMatchedCycle545 hw ha hx hne heq m hm
  have odd : m % 2 = 1 := by
    have h : (g * m) % 2 = 1 := by rw [hgm]
    rw [Nat.mul_mod] at h
    by_contra! h'
    rw [show m % 2 = 0 by omega] at h
    simp at h
  change 2 * (colourSupport545 w i).card + g ≤ 273
  have hpos : 0 < m := Nat.pos_of_ne_zero (fun h => by simp [h] at hgm)
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [Nat.mul_add, Nat.mul_comm m g, hgm, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  omega

end ClassicalSchur
