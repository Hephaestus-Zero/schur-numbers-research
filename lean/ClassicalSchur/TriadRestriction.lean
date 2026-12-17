/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic

/-! A monochromatic modular triangle has at least two split occurrences.
Occurrences are counted with multiplicity. -/
namespace ClassicalSchur

def triadPalette {k : ℕ} (M : ℕ) (c : ℕ → Fin k) (x : ℕ) : Finset (Fin k) :=
  {c x, c (M - x)}

def TriadMatched {k : ℕ} (M : ℕ) (c : ℕ → Fin k) (x : ℕ) : Prop :=
  c x = c (M - x)

/-- A common reflection-palette colour in a modular triangle forces at least
 two split occurrences. No external bounds or finite grid tests are assumed. -/
theorem modular_triangle_two_splits {k M : ℕ} {c : ℕ → Fin k}
    (hc : SchurColoring (M - 1) c) {r s t : ℕ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hrM : r < M) (hsM : s < M) (htM : t < M)
    (hmod : r + s + t = M ∨ r + s + t = 2 * M)
    {a : Fin k} (har : a ∈ triadPalette M c r)
    (has : a ∈ triadPalette M c s) (hat : a ∈ triadPalette M c t) :
    (¬ TriadMatched M c r ∧ ¬ TriadMatched M c s) ∨
    (¬ TriadMatched M c r ∧ ¬ TriadMatched M c t) ∨
    (¬ TriadMatched M c s ∧ ¬ TriadMatched M c t) := by
  classical
  have core (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (hsum : x + y + z = M) (hxmem : a ∈ triadPalette M c x)
      (hymem : a ∈ triadPalette M c y) (hzmem : a ∈ triadPalette M c z) :
      (¬ TriadMatched M c x ∧ ¬ TriadMatched M c y) ∨
      (¬ TriadMatched M c x ∧ ¬ TriadMatched M c z) ∨
      (¬ TriadMatched M c y ∧ ¬ TriadMatched M c z) := by
    have avoid (u v w : ℕ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
        (hsum : u + v + w = M) : ¬ (c u = a ∧ c v = a ∧ c (M - w) = a) := by
      rintro ⟨hcu, hcv, hcw⟩
      apply hc u v hu hv (by omega) (hcu.trans hcv.symm)
      rwa [show u + v = M - w by omega, hcu]
    have h₁ := avoid x y z hx hy hz hsum
    have h₂ := avoid x z y hx hz hy (by omega)
    have h₃ := avoid y z x hy hz hx (by omega)
    simp only [triadPalette, Finset.mem_insert, Finset.mem_singleton] at hxmem hymem hzmem
    simp only [TriadMatched]
    grind
  rcases hmod with hsum | hsum
  · exact core r s t hr hs ht hsum har has hat
  · have rr : M - (M - r) = r := by omega
    have ss : M - (M - s) = s := by omega
    have tt : M - (M - t) = t := by omega
    have palr : a ∈ triadPalette M c (M - r) := by simpa [triadPalette, rr, Finset.pair_comm] using har
    have pals : a ∈ triadPalette M c (M - s) := by simpa [triadPalette, ss, Finset.pair_comm] using has
    have palt : a ∈ triadPalette M c (M - t) := by simpa [triadPalette, tt, Finset.pair_comm] using hat
    have h := core (M-r) (M-s) (M-t) (by omega) (by omega) (by omega) (by omega) palr pals palt
    simpa [TriadMatched, rr, ss, tt, eq_comm] using h

end ClassicalSchur
