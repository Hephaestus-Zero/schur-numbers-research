/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# Witnesses at a complementary pair

A monochromatic triple of witness sites forbids its colour at both
endpoints of a gap, and supplies a blocker for that colour at the new
endpoint. When every colour except one has a witness at the same gap,
the gap itself supplies the final blocker.

Source: `docs/audits/s6-common-obstruction-2026-12-17/proof-route.md`.
-/

namespace ClassicalSchur.FiveWitness

variable {k M t : ℕ} {w v : ℕ → Fin k} {c d : Fin k}

/-- The sites `x`, `M - x` and `y` have colour `d`. Their difference
`x - y` is one endpoint of the gap. The predicate on `x` can restrict
where a certificate may use sites. -/
def Witness {k : ℕ} (M t : ℕ) (w : ℕ → Fin k) (d : Fin k)
    (admissible : ℕ → Prop := fun _ => True) : Prop :=
  ∃ x y, 0 < y ∧ y < x ∧ x < M ∧ (x - y = t ∨ x - y = M - t) ∧
    admissible x ∧ w x = d ∧ w (M - x) = d ∧ w y = d

variable {admissible : ℕ → Prop}

/-- In a proper prefix, a witness excludes its colour at both endpoints,
whichever endpoint is the difference of the two witness sites. -/
theorem Witness.excludes (h : Witness M t w d admissible)
    (hw : SchurColoring (M - 1) w) : w t ≠ d ∧ w (M - t) ≠ d := by
  obtain ⟨x, y, hy, hyx, hxM, hgap, _, hx, hmx, hwy⟩ := h
  have hleft : w (x - y) ≠ d := by
    intro he
    have hsum : y + (x - y) = x := by omega
    apply hw y (x - y) hy (by omega) (by omega) (hwy.trans he.symm)
    rw [hsum, hx, hwy]
  have hright : w (M - (x - y)) ≠ d := by
    intro he
    have hsum : (M - x) + y = M - (x - y) := by omega
    apply hw (M - x) y (by omega) hy (by omega) (hmx.trans hwy.symm)
    rw [hsum, he, hmx]
  rcases hgap with h | h
  · rw [h] at hleft hright
    exact ⟨hleft, hright⟩
  · have hmirror : M - (x - y) = t := by omega
    rw [h] at hleft
    rw [hmirror] at hright
    exact ⟨hright, hleft⟩

/-- The complementary witness sites themselves block the witness colour
at position `M`. -/
theorem Witness.excludes_endpoint (h : Witness M t w d admissible)
    (hw : SchurColoring M w) : w M ≠ d := by
  obtain ⟨x, y, hy, hyx, hxM, _, _, hx, hmx, _⟩ := h
  intro he
  have hsum : x + (M - x) = M := by omega
  apply hw x (M - x) (by omega) (by omega) hsum.le (hx.trans hmx.symm)
  rw [hsum, he, hx]

/-- All colours other than `c` have a witness at the same gap. -/
def ForcesGap {k : ℕ} (M t : ℕ) (w : ℕ → Fin k) (c : Fin k)
    (admissible : ℕ → Prop := fun _ => True) : Prop :=
  ∀ d ≠ c, Witness M t w d admissible

/-- The one remaining colour occupies both endpoints of the gap. -/
theorem ForcesGap.pair (h : ForcesGap M t w c admissible)
    (hw : SchurColoring (M - 1) w) : w t = c ∧ w (M - t) = c := by
  constructor
  · by_contra he
    exact ((h (w t) he).excludes hw).1 rfl
  · by_contra he
    exact ((h (w (M - t)) he).excludes hw).2 rfl

/-- The witness pairs block all but one colour at `M`, and the forced
gap blocks the remaining colour. -/
theorem ForcesGap.not_schurColoring (h : ForcesGap M t w c admissible)
    (ht : 0 < t) (htM : t < M) : ¬ SchurColoring M w := by
  intro hw
  by_cases he : w M = c
  · obtain ⟨hleft, hright⟩ := h.pair (hw.mono (Nat.sub_le M 1))
    have hsum : t + (M - t) = M := by omega
    apply hw t (M - t) ht (by omega) hsum.le (hleft.trans hright.symm)
    rw [hsum, he, hleft]
  · exact (h (w M) he).excludes_endpoint hw rfl

/-- The obstruction holds for any purported extension agreeing on the
positive prefix. -/
theorem ForcesGap.not_extension (h : ForcesGap M t w c admissible)
    (ht : 0 < t) (htM : t < M) (hagree : ∀ i, 0 < i → i < M → v i = w i) :
    ¬ SchurColoring M v := by
  have hv : ForcesGap M t v c admissible := by
    intro d hd
    obtain ⟨x, y, hy, hyx, hxM, hgap, hvalid, hx, hmx, hwy⟩ := h d hd
    refine ⟨x, y, hy, hyx, hxM, hgap, hvalid, ?_, ?_, ?_⟩
    · rw [hagree x (by omega) hxM, hx]
    · rw [hagree (M - x) (by omega) (by omega), hmx]
    · rw [hagree y hy (by omega), hwy]
  exact hv.not_schurColoring ht htM

/-- Five of the six colours have witnesses at gap 39 using nonmultiples
of 13. -/
def Gap39 (w : ℕ → Fin 6) : Prop :=
  ∃ c, ForcesGap 546 39 w c (fun x => ¬ 13 ∣ x)

/-- Five exterior witness colours at gap 39 forbid any same-prefix
extension through 546. -/
theorem Gap39.not_extension {w v : ℕ → Fin 6} (h : Gap39 w)
    (hagree : ∀ i, 0 < i → i ≤ 545 → v i = w i) : ¬ SchurColoring 546 v := by
  obtain ⟨_, hc⟩ := h
  exact hc.not_extension (by decide) (by decide) (fun i hi hlt => hagree i hi (by omega))

/-- At most fifteen exterior pins suffice. All other sites may be
recoloured while testing for a proper colouring through 546. -/
theorem Gap39.exists_exterior_pins {w : ℕ → Fin 6} (h : Gap39 w) :
    ∃ P : Finset ℕ, P.card ≤ 15 ∧
      (∀ i ∈ P, 0 < i ∧ i ≤ 545 ∧ ¬ 13 ∣ i) ∧
      ∀ v : ℕ → Fin 6, (∀ i ∈ P, v i = w i) → ¬ SchurColoring 546 v := by
  classical
  obtain ⟨c, hc⟩ := h
  let D : Finset (Fin 6) := Finset.univ.erase c
  have hD (d : D) := hc d.val (Finset.ne_of_mem_erase d.property)
  choose x y hxy using hD
  let S (d : D) : Finset ℕ := {x d, 546 - x d, y d}
  let P := Finset.univ.biUnion S
  have hDcard : D.card = 5 := by simp [D]
  refine ⟨P, ?_, ?_, ?_⟩
  · calc
      P.card ≤ ∑ d : D, (S d).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : D, 3 := Finset.sum_le_sum fun _ _ => Finset.card_le_three
      _ = 15 := by simp [hDcard]
  · intro i hi
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨hy, hyx, hxM, hgap, hnx, _⟩ := hxy d
    have hdiv : 13 ∣ x d - y d := by
      rcases hgap with h | h <;> rw [h] <;> decide
    have hny : ¬ 13 ∣ y d := by
      intro hydiv
      have e : x d - y d + y d = x d := by omega
      exact hnx (e ▸ Nat.dvd_add hdiv hydiv)
    have hnmx : ¬ 13 ∣ 546 - x d := by
      intro hmxdiv
      have hxdiv := Nat.dvd_sub (by decide : 13 ∣ 546) hmxdiv
      have e : 546 - (546 - x d) = x d := by omega
      exact hnx (e ▸ hxdiv)
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by omega, by omega, hnx⟩
    · exact ⟨by omega, by omega, hnmx⟩
    · exact ⟨hy, by omega, hny⟩
  · intro v hv
    have ht : ForcesGap 546 39 v c (fun x => ¬ 13 ∣ x) := by
      intro d hd
      let j : D := ⟨d, Finset.mem_erase.mpr ⟨hd, Finset.mem_univ _⟩⟩
      obtain ⟨hy, hyx, hxM, hgap, hnx, hx, hmx, hwy⟩ := hxy j
      have hagree (i : ℕ) (hi : i ∈ S j) : v i = w i :=
        hv i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
      exact ⟨x j, y j, hy, hyx, hxM, hgap, hnx,
        (hagree _ (by simp [S])).trans hx,
        (hagree _ (by simp [S])).trans hmx,
        (hagree _ (by simp [S])).trans hwy⟩
    exact ht.not_schurColoring (by decide) (by decide)

/-- If every proper prefix through 545 has five exterior witness colours
at gap 39, no proper six-colouring reaches 546. -/
theorem not_schurColoring_546_of_universal_gap39
    (h : ∀ w : ℕ → Fin 6, SchurColoring 545 w → Gap39 w) (w : ℕ → Fin 6) :
    ¬ SchurColoring 546 w := by
  intro hw
  exact (h w (hw.mono (by decide))).not_extension (fun _ _ _ => rfl) hw

/-- The universal gap-39 assertion suffices for an upper bound on the
six-colour Schur number. -/
theorem schurNumber_le_545_of_universal_gap39
    (h : ∀ w : ℕ → Fin 6, SchurColoring 545 w → Gap39 w) : schurNumber 6 ≤ 545 := by
  apply csSup_le'
  rintro N ⟨w, hw⟩
  by_contra hN
  exact not_schurColoring_546_of_universal_gap39 h w (hw.mono (by omega))

end ClassicalSchur.FiveWitness
