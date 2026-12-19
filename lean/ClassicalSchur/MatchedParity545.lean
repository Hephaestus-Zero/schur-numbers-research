import ClassicalSchur.Midpoint

/-!
# Matched sites and parity on [1,545]

From the parity argument in
`research/edit-bound-545/README.md`.
-/

namespace ClassicalSchur

variable {k : ℕ} {w : ℕ → Fin k} {i : Fin k} {a b d : ℕ}

/-- A site and its reflection both have colour `i`. -/
def Matched545 (w : ℕ → Fin k) (i : Fin k) (a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ 545 ∧ w a = i ∧ w (546 - a) = i

/-- A site `a ∈ [1, 2h − 1]` and its reflection `2h − a` both have colour `i`. -/
def MatchedAt (h : ℕ) (w : ℕ → Fin k) (i : Fin k) (a : ℕ) : Prop :=
  1 ≤ a ∧ a ≤ 2 * h - 1 ∧ w a = i ∧ w (2 * h - a) = i

/-- Parity on `[1, 2h − 1]` for odd `h`: if `a` is matched and `b`, `d` have
the same colour with `a + b ≡ d (mod h)`, then `a + b + d` is odd. Only the
first summand needs a matching reflection. -/
theorem matchedParity_odd {h : ℕ} (hh : h % 2 = 1) (hw : SchurColoring (2 * h - 1) w)
    (ha : MatchedAt h w i a)
    (hb : 1 ≤ b) (hb' : b ≤ 2 * h - 1) (hbi : w b = i)
    (hd : 1 ≤ d) (hd' : d ≤ 2 * h - 1) (hdi : w d = i)
    (hs : (a + b) % h = d % h) : (a + b + d) % 2 = 1 := by
  obtain ⟨ha, ha', hai, hr⟩ := ha
  by_contra he
  have hpos : 0 < h := by omega
  have e1 := Nat.div_add_mod (a + b) h
  have e2 := Nat.div_add_mod d h
  rw [hs] at e1
  have q1 : (a + b) / h < 4 := by
    by_contra hq
    have := Nat.mul_le_mul_left h (show 4 ≤ (a + b) / h by omega)
    omega
  have q2 : d / h < 2 := by
    by_contra hq
    have := Nat.mul_le_mul_left h (show 2 ≤ d / h by omega)
    omega
  have cases : a + b = d ∨ 2 * h - a + d = b := by
    generalize (a + b) / h = x at e1 q1
    generalize d / h = y at e2 q2
    interval_cases x <;> interval_cases y <;> omega
  rcases cases with h1 | h1
  · apply hw a b ha hb (by omega) (hai.trans hbi.symm)
    rw [h1, hdi, hai]
  · apply hw (2 * h - a) d (by omega) hd (by omega) (hr.trans hdi.symm)
    rw [h1, hbi, hr]

/-- Only the first summand needs a matching reflection. -/
theorem matchedParity545 (hw : SchurColoring 545 w) (ha : Matched545 w i a)
    (hb : 1 ≤ b) (hb' : b ≤ 545) (hbi : w b = i)
    (hd : 1 ≤ d) (hd' : d ≤ 545) (hdi : w d = i)
    (hs : (a + b) % 273 = d % 273) : (a + b + d) % 2 = 1 :=
  matchedParity_odd (h := 273) (by decide) hw ha hb hb' hbi hd hd' hdi hs

private theorem sameLift {x y s : ℕ} (hx : x ≤ 545) (hy : y ≤ 545)
    (h : x % 273 = y % 273) (hp : (x + s) % 2 = (y + s) % 2) : x = y := by
  have cases : x = y ∨ x = y + 273 ∨ y = x + 273 := by omega
  clear h
  omega

/-- Each occurrence of a residue in a projected additive triple has a unique
matched lift in the given colour, even when residues repeat. -/
theorem matchedUniqueLifts545 (hw : SchurColoring 545 w)
    (ha : Matched545 w i a) (hb : Matched545 w i b) (hd : Matched545 w i d)
    (hs : (a + b) % 273 = d % 273) :
    ∀ x, Matched545 w i x →
      (x % 273 = a % 273 → x = a) ∧
      (x % 273 = b % 273 → x = b) ∧
      (x % 273 = d % 273 → x = d) := by
  have parity {u v t : ℕ} (hu : Matched545 w i u) (hv : Matched545 w i v)
      (ht : Matched545 w i t) (h : (u + v) % 273 = t % 273) :=
    matchedParity545 hw hu hv.1 hv.2.1 hv.2.2.1 ht.1 ht.2.1 ht.2.2.1 h
  have hp := parity ha hb hd hs
  intro x hx
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hp' := parity hx hb hd (by rw [Nat.add_mod, h, ← Nat.add_mod, hs])
    exact sameLift hx.2.1 ha.2.1 h (s := b + d) (by clear hs h; omega)
  · have hp' := parity ha hx hd (by rw [Nat.add_mod, h, ← Nat.add_mod, hs])
    exact sameLift hx.2.1 hb.2.1 h (s := a + d) (by clear hs h; omega)
  · have hp' := parity ha hb hx (hs.trans h.symm)
    exact sameLift hx.2.1 hd.2.1 h (s := a + b) (by clear hs h; omega)

end ClassicalSchur
