/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules
import ClassicalSchur.ObstructionClosureProducers546
import ClassicalSchur.Reflection546Force
import ClassicalSchur.SevenFullExclusions
import ClassicalSchur.SchurBound
import ClassicalSchur.Stronger545

/-!
# Closing the nine cases at 546

The five-colour bound reduces the coverage proof to seven row exclusions.
A four-colour Ramsey bound supplies one more exclusion, leaving six.
The open instances live in `ClassicalSchur.BlueprintS6`.
-/

namespace ClassicalSchur

namespace BlueprintS6

open ObstructionClosure546

/-- R₄(3) ≤ 60, as claimed in [Tatarević's repository](https://github.com/milostatarevic/r3333-upper-bound).
This is an open formalization input here. This development has not checked the certificate. -/
def RamseyFour60 : Prop := TriangleRamsey 4 60

/-- The bound at 60 also applies on at least 62 vertices. -/
theorem ramseyFour62 (h : RamseyFour60) : TriangleRamsey 4 62 := by
  intro V K c hK hV hc
  exact h V K c hK (by omega) hc

/-- Apply the Ramsey recurrence at 62 and transfer to `Fin 307`.
Adapted from `Global546.lean` in schur-numbers at bd2c6056f02bf693a102a4a75bbd118e1b405701. -/
theorem ramseyFive307 (h : TriangleRamsey 4 62) : IntervalExtension.RamseyFive307 := by
  have h307 : TriangleRamsey 5 307 := triangleRamsey_succ h
  intro E
  let f (x : ℕ) : Fin 307 := ⟨x % 307, Nat.mod_lt _ (by decide)⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    h307 (Finset.range 307) (Finset.range 5) (fun a b => (E (f a) (f b)).val)
      (by simp) (by simp) (fun a _ b _ _ => Finset.mem_range.mpr (E (f a) (f b)).isLt)
  have hx' : (f x).val = x := Nat.mod_eq_of_lt (Finset.mem_range.mp hx)
  have hy' : (f y).val = y := Nat.mod_eq_of_lt (Finset.mem_range.mp hy)
  have hz' : (f z).val = z := Nat.mod_eq_of_lt (Finset.mem_range.mp hz)
  exact ⟨f x, f y, f z, by omega, by omega, Fin.ext h1, Fin.ext (h1.symm.trans h2)⟩

/-- All smaller endpoints of mixed pairs except 182 have the colour of 546. -/
def LowEndpoints (c : ℕ → Fin 6) : Prop :=
  ∀ x ∈ mixedLabels c, x ≠ 182 → c x = c 546

/-- The six exclusions left after the two bound inputs are supplied.
For a listed support the low endpoints are already forced. At higher split
counts we may still use the compulsory split at 182. -/
structure RemainingRows : Prop where
  initial13 : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .initial13)
  sevenLast : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .sevenLast)
  signature905 : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .signature905)
  otherSignatures : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .otherSignatures)
  exactlyFive : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive
  sixTo272 : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272

/-- The two supports in the `sevenPair` group need only the two bounds.
The supporting theorems derive the low-endpoint restriction internally. -/
theorem no_sevenPair_of_bounds : MixedPairCore.NoFive →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, Proper c →
    ¬ InRow c (.listed .sevenPair) := by
  intro hfive hfour c hc hrow
  simp [InRow, Matches, supports, extras, support] at hrow
  rcases hrow.2 with hform | hform
  · apply SevenFullExclusions.support0_excluded hc hfive hfour
    intro x hx
    change x ∈ mixedLabels c at hx
    rw [hform] at hx
    simp only [List.mem_cons] at hx ⊢
    tauto
  · apply SevenFullExclusions.support1_excluded hc hfive hfour
    intro x hx
    change x ∈ mixedLabels c at hx
    rw [hform] at hx
    simp only [List.mem_cons] at hx ⊢
    tauto

/-- The original row interface, including the extra data available at that point. -/
theorem no_sevenPair : MixedPairCore.NoFive → IntervalExtension.RamseyFive307 →
    TriangleRamsey 4 62 → ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c →
    ¬ InRow c (.listed .sevenPair) := by
  intro hfive _ hfour c hc _
  exact no_sevenPair_of_bounds hfive hfour hc

/-- To force at least five splits, it suffices to exclude the five listed groups
under the forced low-endpoint restriction. No Ramsey hypothesis is needed. -/
theorem five_le_mixedLabels_of_listed {c : ℕ → Fin 6} (hc : Proper c)
    (hfive : MixedPairCore.NoFive)
    (hexclude : LowEndpoints c → ∀ g, ¬ InRow c (.listed g)) :
    5 ≤ (mixedLabels c).length := by
  rcases remaining_rows_of_noFive hc hfive with ⟨g, hg⟩ | h5 | h6
  · exact (hexclude (Reflection546.listed_row_low_endpoint18 (c := c) hc hfive hg) g hg).elim
  · exact Nat.le_of_eq (show (mixedLabels c).length = 5 from h5).symm
  · exact (by decide : 5 ≤ 6).trans h6.1

/-- The five-colour bound alone eliminates the first two rows.
The other seven exclusions may use the forced endpoints or the split at 182. -/
theorem no_proper546_of_seven_rows (hfive : MixedPairCore.NoFive)
    (hseven : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .sevenPair))
    (hrows : RemainingRows) : ∀ c : ℕ → Fin 6, ¬ Proper c := by
  intro c hc
  have h182 : 182 ∈ mixedLabels c :=
    mem_mixedLabels.mpr ⟨by decide, by decide, MixedPair546.mixed182 (c := c) hc⟩
  have h5 := five_le_mixedLabels_of_listed hc hfive (by
    intro hforce g
    cases g with
    | initial13 => exact hrows.initial13 hc hforce
    | sevenPair => exact hseven hc hforce
    | sevenLast => exact hrows.sevenLast hc hforce
    | signature905 => exact hrows.signature905 hc hforce
    | otherSignatures => exact hrows.otherSignatures hc hforce)
  rcases eq_or_lt_of_le h5 with h | h
  · exact hrows.exactlyFive hc h182 h.symm
  · exact hrows.sixTo272 hc h182 ⟨h, mixedLabels_length_le c⟩

/-- The Ramsey bound at 62 supplies the seventh exclusion. -/
theorem no_proper546_of_rows (hfive : MixedPairCore.NoFive) (hfour62 : TriangleRamsey 4 62)
    (hrows : RemainingRows) : ∀ c : ℕ → Fin 6, ¬ Proper c :=
  no_proper546_of_seven_rows hfive (fun hc _ => no_sevenPair_of_bounds hfive hfour62 hc) hrows

/-- Specialize the upper bound to the Ramsey input of the blueprint. -/
theorem no_proper546_of_obligations (hfive : MixedPairCore.NoFive) (hfour60 : RamseyFour60)
    (hrows : RemainingRows) : ∀ c : ℕ → Fin 6, ¬ Proper c :=
  no_proper546_of_rows hfive (ramseyFour62 hfour60) hrows

/-- The certified family of partitions supplies a proper colouring of [1, 545]. -/
theorem exists_schurColoring545 : ∃ c : ℕ → Fin 6, SchurColoring 545 c := by
  obtain ⟨P, hcard, hpart⟩ := Stronger545.many_partitions
  have hnonempty : P.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨c, hc, _, _⟩ := hpart p hp
  exact ⟨c, hc⟩

end BlueprintS6

/-- An upper bound on the supremum can be tested at the next interval.
This includes doubled summands and works also for the empty palette. -/
theorem schurNumber_le_iff_noProper_succ (k n : ℕ) :
    schurNumber k ≤ n ↔ ∀ c : ℕ → Fin k, ¬ MixedPairCore.Proper (n + 1) c := by
  constructor
  · intro h c hc
    have hcol : SchurColoring (n + 1) c := by
      intro x y hx hy hxy h₁ h₂
      exact hc x y hx hy hxy ⟨h₁, h₁.symm.trans h₂.symm⟩
    have hle : n + 1 ≤ schurNumber k :=
      le_csSup (bddAbove_schurColoring k) ⟨c, hcol⟩
    exact Nat.not_succ_le_self n (hle.trans h)
  · intro h
    apply csSup_le'
    rintro m ⟨c, hc⟩
    by_contra hm
    have hnext := hc.mono (show n + 1 ≤ m by omega)
    apply h c
    intro x y hx hy hxy hmono
    exact hnext x y hx hy hxy hmono.1 (hmono.1.trans hmono.2).symm

/-- The first blueprint input expressed as a bound on the fifth Schur number. -/
theorem noFive_iff_schurNumber_le : MixedPairCore.NoFive ↔ schurNumber 5 ≤ 160 :=
  (schurNumber_le_iff_noProper_succ 5 160).symm

/-- The certified 545-colouring gives an unconditional numerical lower bound. -/
theorem schurNumber_six_lower : 545 ≤ schurNumber 6 :=
  le_csSup (bddAbove_schurColoring 6) BlueprintS6.exists_schurColoring545

/-- A closure with seven explicit row exclusions and no Ramsey hypothesis. -/
theorem schurNumber_six_of_seven_rows (hfive : schurNumber 5 ≤ 160)
    (hseven : ∀ {c : ℕ → Fin 6}, ObstructionClosure546.Proper c → BlueprintS6.LowEndpoints c →
      ¬ ObstructionClosure546.InRow c (.listed .sevenPair))
    (hrows : BlueprintS6.RemainingRows) : schurNumber 6 = 545 := by
  refine le_antisymm ((schurNumber_le_iff_noProper_succ 6 545).mpr ?_) schurNumber_six_lower
  exact BlueprintS6.no_proper546_of_seven_rows (noFive_iff_schurNumber_le.mpr hfive) hseven hrows

/-- The equality once the six rows are excluded, using the Ramsey bound at 62. -/
theorem schurNumber_six_of_rows (hfive : MixedPairCore.NoFive)
    (hfour62 : TriangleRamsey 4 62) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 := by
  refine le_antisymm ((schurNumber_le_iff_noProper_succ 6 545).mpr ?_) schurNumber_six_lower
  exact BlueprintS6.no_proper546_of_rows hfive hfour62 hrows

/-- The same six-row implication with the numerical five-colour bound. -/
theorem schurNumber_six_of_bounds (hfive : schurNumber 5 ≤ 160)
    (hfour62 : TriangleRamsey 4 62) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 :=
  schurNumber_six_of_rows (noFive_iff_schurNumber_le.mpr hfive) hfour62 hrows

/-- Assemble the S(6) proof from both bounds and the six-row interface. -/
theorem schurNumber_six_of_obligations (hfive : MixedPairCore.NoFive)
    (hfour60 : BlueprintS6.RamseyFour60) (hrows : BlueprintS6.RemainingRows) :
    schurNumber 6 = 545 :=
  schurNumber_six_of_rows hfive (BlueprintS6.ramseyFour62 hfour60) hrows

end ClassicalSchur
