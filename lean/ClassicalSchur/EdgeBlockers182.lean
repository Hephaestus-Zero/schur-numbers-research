/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.EdgeSwitch182
import ClassicalSchur.SevenDesignatedCap

/-!
# Cyclic blockers and translated intersections

The gap formulas implement the two ways an unordered edge of folded length
182 occurs in the cyclic lists of task 41 in
`docs/classical-schur-s6/universal-obstruction.md`.
-/

namespace ClassicalSchur.EdgeSwitch182

open MixedPairCore SevenColumnGeometry SevenDesignatedCap

/-- Translation on the 546-cycle. -/
def shift (x : Fin 546) (d : ℕ) : Fin 546 :=
  ⟨(x.val + d) % 546, Nat.mod_lt _ (by decide)⟩

@[simp] theorem shift_182 (x : Fin 546) : shift x 182 = next x := rfl

theorem shift_next (x : Fin 546) (d : ℕ) : shift (next x) d = next (shift x d) := by
  apply Fin.ext
  change ((x.val + 182) % 546 + d) % 546 = ((x.val + d) % 546 + 182) % 546
  omega

theorem shift_injective (d : ℕ) : Function.Injective (fun x => shift x d) := by
  intro x y h
  have hx := x.isLt
  have hy := y.isLt
  have he := congrArg Fin.val h
  change (x.val + d) % 546 = (y.val + d) % 546 at he
  exact Fin.ext (by omega)

/-- Offsets of third vertices in non-column patterns incident to the directed
edge from zero to 182. The first branch lists cyclic gaps `(182,p,q)`.
The second lists `(p,q,364)`, where the edge closes the cycle. -/
def BlockerOffset (d : ℕ) : Prop :=
  (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ 182 + p + q = 546 ∧ p ≠ 182 ∧ d = 182 + p) ∨
    (∃ p q : ℕ, 0 < p ∧ 0 < q ∧ p + q + 364 = 546 ∧ d = p)

theorem blockerOffset_bounds {d : ℕ} :
    BlockerOffset d ↔ 0 < d ∧ d < 546 ∧ d ≠ 182 ∧ d ≠ 364 := by
  constructor
  · rintro (⟨p, q, hp, hq, hs, hne, hd⟩ | ⟨p, q, hp, hq, hs, hd⟩) <;> omega
  · rintro ⟨hp, hb, h₁, h₂⟩
    by_cases h : d < 182
    · exact Or.inr ⟨d, 182 - d, hp, by omega, by omega, rfl⟩
    · exact Or.inl ⟨d - 182, 546 - d, by omega, by omega, by omega, by omega, by omega⟩

theorem column_shift_ne {x : Fin 546} {d : ℕ} (h : BlockerOffset d) :
    column (shift x d) ≠ column x := by
  obtain ⟨hp, hb, h₁, h₂⟩ := blockerOffset_bounds.mp h
  intro he
  have he' := congrArg Fin.val he
  change (x.val + d) % 546 % 182 = x.val % 182 at he'
  omega

theorem exists_blockerOffset_of_column_ne {x z : Fin 546} (h : column z ≠ column x) :
    ∃ d, BlockerOffset d ∧ shift x d = z := by
  let d := (z.val + 546 - x.val) % 546
  have hx := x.isLt
  have hz := z.isLt
  have he : shift x d = z := by
    apply Fin.ext
    change (x.val + d) % 546 = z.val
    dsimp [d]
    omega
  have hne : (x.val + d) % 546 % 182 ≠ x.val % 182 := by
    intro h'
    apply h
    rw [← he]
    exact Fin.ext h'
  have hd : d < 546 := Nat.mod_lt _ (by decide)
  exact ⟨d, blockerOffset_bounds.mpr (by omega), he⟩

/-- Computing the list by the two cyclic gap configurations gives precisely
the third-vertex test. Each offset is relative to the same directed start. -/
theorem allowed_of_blockerOffsets {κ : Type*} {V : Set (Fin 546)}
    {base : Fin 546 → Fin 546 → κ} {palette : Bool → κ} {x : Fin 546} {b : Bool} :
    Allowed V base palette x b ↔
      ∀ d, BlockerOffset d → shift x d ∈ V →
        ¬ (base x (shift x d) = palette b ∧ base (next x) (shift x d) = palette b) := by
  constructor
  · intro h d hd hz
    exact h _ hz (column_shift_ne hd)
  · intro h z hz hc
    obtain ⟨d, hd, rfl⟩ := exists_blockerOffset_of_column_ne hc
    exact h d hd hz

/-- In a family of one matched colour, either central difference colour
excludes a marked edge of folded length 182. -/
theorem no_next_in_family {c : ℕ → Fin 6} (hc : Proper 546 c) {a : Fin 6}
    (ha : a = c 182 ∨ a = c 364) {x : Fin 546}
    (hx : x ∈ family c a) (hy : next x ∈ family c a) : False := by
  obtain ⟨hxm, hxc⟩ := Finset.mem_filter.mp hx
  obtain ⟨hym, hyc⟩ := Finset.mem_filter.mp hy
  obtain ⟨hxp, hxi⟩ := (Finset.mem_filter.mp hxm).2
  obtain ⟨hyp, hyi⟩ := (Finset.mem_filter.mp hym).2
  have hforward : (x.val + 182) % 546 = (next x).val := rfl
  have hback : ((next x).val + 364) % 546 = x.val := by
    have hlt := x.isLt
    change ((x.val + 182) % 546 + 364) % 546 = x.val
    omega
  rcases ha with ha | ha
  · exact no_oriented hc ⟨hxp, x.isLt⟩ ⟨by decide, by decide⟩ ⟨hyp, (next x).isLt⟩
      hforward (hxc.trans ha) (ha.symm.trans hyc.symm) (Or.inl hxi)
  · exact no_oriented hc ⟨hyp, (next x).isLt⟩ ⟨by decide, by decide⟩ ⟨hxp, x.isLt⟩
      hback (hyc.trans ha) (ha.symm.trans hxc.symm) (Or.inl hyi)

/-- The intersection of one matched family with a cyclic translate of another. -/
def translatedIntersection (c : ℕ → Fin 6) (a b : Fin 6) (t : ℕ) : Set (Fin 546) :=
  {x | x ∈ family c a ∧ ∃ u ∈ family c b, shift u t = x}

theorem no_next_in_translatedIntersection {c : ℕ → Fin 6} (hc : Proper 546 c)
    {a b : Fin 6} {t : ℕ} {x : Fin 546}
    (hforbid : (a = c 182 ∨ a = c 364) ∨ (b = c 182 ∨ b = c 364))
    (hx : x ∈ translatedIntersection c a b t) (hy : next x ∈ translatedIntersection c a b t) :
    False := by
  rcases hx with ⟨hxa, u, hu, hux⟩
  rcases hy with ⟨hya, v, hv, hvx⟩
  rcases hforbid with ha | hb
  · exact no_next_in_family hc ha hxa hya
  · have h : shift (next u) t = shift v t := by rw [shift_next, hux, hvx]
    have huv := shift_injective t h
    exact no_next_in_family hc hb hu (huv ▸ hv)

/-- With a prohibited central colour, every edge in a marked translated
intersection joins distinct columns. Switching leaves every such edge at
its ordinary colour. -/
theorem switched_eq_base_of_forbidden {c : ℕ → Fin 6} (hc : Proper 546 c)
    {a b : Fin 6} {t : ℕ} {V : Set (Fin 546)} (hV : V ⊆ translatedIntersection c a b t)
    (hforbid : (a = c 182 ∨ a = c 364) ∨ (b = c 182 ∨ b = c 364))
    {κ : Type*} (base : Fin 546 → Fin 546 → κ) (palette : Bool → κ)
    (choose : Fin 546 → Bool) {x y : Fin 546} (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    switched base palette choose x y = base x y := by
  apply switched_of_diff
  intro hcol
  rcases same_column_next hcol hxy with he | he
  · exact no_next_in_translatedIntersection hc hforbid (hV hx) (he ▸ hV hy)
  · exact no_next_in_translatedIntersection hc hforbid (hV hy) (he ▸ hV hx)

end ClassicalSchur.EdgeSwitch182
