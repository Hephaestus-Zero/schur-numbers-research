/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SevenLastCapacity
import ClassicalSchur.SevenLastEndpoints
import ClassicalSchur.CentreNormalization546
import ClassicalSchur.SevenIsolatedColumns

/-! The 23 and 29 pullbacks supply the colours needed by the
capacity certificate for the remaining multiples-of-seven support. -/

namespace ClassicalSchur.Reflection546.SevenLastEndpoints
open MixedPairCore

/-- No proper colouring has all its mixed labels in the displayed set,
assuming the five-colour bound. Containment suffices. -/
theorem excluded {c : Nat → Fin 6} (hc : Proper 546 c) (hf : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ [56,182,231,238]) : False := by
  have h := of_support hc hf hD
  refine SevenLastCapacity.capacity_false hc ?_ h.low56 h.low231 h.low238 h.high490 h.high308
  intro t ht hb hout
  apply Classical.byContradiction
  intro hm
  have ha : rep 546 t ∈ labels := mem_labels.mpr (by unfold rep; omega)
  have hs := hD _ ha ((mixed_rep hb).mpr hm)
  apply hout
  simp only [SevenLastCertificate.ends, List.mem_cons, List.not_mem_nil, or_false]
  simp only [rep, List.mem_cons, List.not_mem_nil, or_false] at hs
  omega

end ClassicalSchur.Reflection546.SevenLastEndpoints

namespace ClassicalSchur.BlueprintS6
open ObstructionClosure546

/-- The listed sevenLast support is excluded with the five-colour bound alone. -/
theorem no_sevenLast_of_noFive (hf : MixedPairCore.NoFive)
    {c : Nat → Fin 6} (hc : Proper c) : ¬ InRow c (.listed .sevenLast) :=
  fun hr => Reflection546.SevenLastEndpoints.excluded hc hf
    (Reflection546.SevenLastEndpoints.support_of_row hr)

end ClassicalSchur.BlueprintS6

namespace ClassicalSchur
namespace BlueprintS6
open ObstructionClosure546

/-- The three rows shared by the reductions at 364. -/
structure ResidualRows : Prop where
  initial13 : ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → ¬ InRow c (.listed .initial13)
  exactlyFive : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .exactlyFive
  sixTo272 : ∀ {c : ℕ → Fin 6}, Proper c → 182 ∈ mixedLabels c → ¬ InRow c .sixTo272

/-- Only representatives with 364 in the terminal class need be excluded. -/
def ExcludeAt364 (g : Group) : Prop :=
  ∀ {c : ℕ → Fin 6}, Proper c → LowEndpoints c → c 364 = c 546 → ¬ InRow c (.listed g)

/-- To rule out a noninitial group, it suffices to rule out its representatives. -/
theorem no_row_of_at364 (hf : MixedPairCore.NoFive) {g : Group} (hg : g ≠ .initial13)
    (he : ExcludeAt364 g) {c : ℕ → Fin 6} (hc : Proper c) : ¬ InRow c (.listed g) := by
  intro hr
  obtain ⟨d,hd,hrow,h364,_⟩ := Reflection546.Centre.at364 hc hf hg hr
  exact he hd (Reflection546.listed_row_low_endpoint18 hd hf hrow) h364 hrow

/-- Fill the six-row interface using one proved row and two normalized rows. -/
theorem rows_of_five (hf : MixedPairCore.NoFive)
    (h905 : ExcludeAt364 .signature905) (hother : ExcludeAt364 .otherSignatures)
    (hrows : ResidualRows) : RemainingRows where
  initial13 := hrows.initial13
  sevenLast := fun hc _ => no_sevenLast_of_noFive hf hc
  signature905 := fun hc _ => no_row_of_at364 hf (by decide) h905 hc
  otherSignatures := fun hc _ => no_row_of_at364 hf (by decide) hother hc
  exactlyFive := hrows.exactlyFive
  sixTo272 := hrows.sixTo272

end BlueprintS6

/-- Five row exclusions and the five-colour bound suffice. The single
supports on the 13-grid may assume 364 has the colour of 546. -/
theorem schurNumber_six_of_five_rows (hfive : schurNumber 5 ≤ 160)
    (h905 : BlueprintS6.ExcludeAt364 .signature905)
    (hother : BlueprintS6.ExcludeAt364 .otherSignatures)
    (hrows : BlueprintS6.ResidualRows) : schurNumber 6 = 545 :=
  schurNumber_six_of_rows_noFive hfive
    (BlueprintS6.rows_of_five (noFive_iff_schurNumber_le.mpr hfive) h905 hother hrows)

end ClassicalSchur
