/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitFeasibility545

/-!
# At most twelve proper images of one fixed completion

The count for a pattern allows a different completion at each multiplier.
For a fixed word the fourth pattern loses that advantage. A proper image
outside the fourth pattern reduces the bound to twelve by reindexing.
Fifteen pairs of pins and a checked reversal obstruction show that two
proper images from distinct residues have disjoint destination patterns.
Three more pairs split the catalogue into two lists of twelve sharing
only pattern four. One proper word attains twelve.
-/

namespace ClassicalSchur.Locked545

open ImageCheck

/-- Unit residues for which this fixed word has a proper image. -/
noncomputable def goodUnits (w : Nat → Fin 6) : Finset Nat := by
  classical
  exact units.toFinset.filter fun u => SchurColoring 545 (unitImage u w)

theorem mem_goodUnits {w : Nat → Fin 6} {u : Nat} :
    u ∈ goodUnits w ↔ u < 546 ∧ u.Coprime 546 ∧ SchurColoring 545 (unitImage u w) := by
  classical
  simp only [goodUnits, Finset.mem_filter, List.mem_toFinset, mem_units, and_assoc]

private theorem unitImage_comp {u v : Nat} {w : Nat → Fin 6} :
    unitImage v (unitImage u w) = unitImage (u * v % 546) w := by
  funext i
  unfold unitImage
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

theorem mul_mod_cancel {u v i : Nat} (huv : u * v % 546 = 1) (hi : i < 546) :
    u * (v * i % 546) % 546 = i := by
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, huv, one_mul, Nat.mod_eq_of_lt hi]

private theorem coprime_mul_mod {u v : Nat} (hu : u.Coprime 546) (hv : v.Coprime 546) :
    (u * v % 546).Coprime 546 :=
  (ZMod.coprime_mod_iff_coprime _ _).2 (Nat.coprime_mul_iff_left.2 ⟨hu, hv⟩)

/-- Multiplication by a unit reindexes the proper images of a fixed word. -/
theorem goodUnits_card_image {u : Nat} {w : Nat → Fin 6} (hu : u.Coprime 546) :
    (goodUnits w).card = (goodUnits (unitImage u w)).card := by
  obtain ⟨v, huv, hv⟩ := unit_inverse546 hu
  have hvu : v * u % 546 = 1 := by simpa only [Nat.mul_comm] using huv
  symm
  refine Finset.card_bij' (fun a _ => u * a % 546) (fun b _ => v * b % 546) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨_, haCoprime, haProper⟩ := mem_goodUnits.mp ha
    exact mem_goodUnits.mpr ⟨Nat.mod_lt _ (by decide), coprime_mul_mod hu haCoprime,
      by simpa only [unitImage_comp] using haProper⟩
  · intro b hb
    obtain ⟨hbBound, hbCoprime, hbProper⟩ := mem_goodUnits.mp hb
    refine mem_goodUnits.mpr ⟨Nat.mod_lt _ (by decide), coprime_mul_mod hv hbCoprime, ?_⟩
    rw [unitImage_comp, mul_mod_cancel huv hbBound]
    exact hbProper
  · intro a ha
    exact mul_mod_cancel hvu (mem_goodUnits.mp ha).1
  · intro b hb
    exact mul_mod_cancel huv (mem_goodUnits.mp hb).1

theorem goodUnits_le_twelve_of_other {w : Nat → Fin 6} {K : List Nat}
    (hK : K ∈ cores) (hneq : K ≠ cores[3]!)
    (h : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ w)) : (goodUnits w).card ≤ 12 := by
  classical
  obtain ⟨π, hπ⟩ := h
  have hsub : goodUnits w ⊆ (feasibleUnits K false).toFinset := by
    intro u hu
    obtain ⟨hlt, hcop, hp⟩ := mem_goodUnits.mp hu
    have hf : Feasible K u false :=
      feasible_iff_exists_perm.mpr ⟨w, π, hπ, hp, by simp⟩
    rw [List.mem_toFinset]
    exact List.mem_filter.mpr ⟨mem_units.mpr ⟨hlt, hcop⟩, decide_eq_true hf⟩
  calc
    (goodUnits w).card ≤ (feasibleUnits K false).toFinset.card := Finset.card_le_card hsub
    _ ≤ (feasibleUnits K false).length := List.toFinset_card_le _
    _ = 12 := by simpa only [ite_eq_right hneq] using (feasible_units_per_pattern hK).1

/-- Read the only marked colour of a pin, returning 6 when the site is free. -/
def corePin (m i : Nat) : Nat :=
  let s := (m >>> (6 * i)) &&& 63
  if s == 0 then 6 else s.log2

theorem corePin_eq {m : Nat} {w : Nat → Fin 6} (h : Known m w)
    {i : Nat} (hi : corePin m i < 6) : (w i).val = corePin m i := by
  apply h i _ hi
  unfold corePin at hi ⊢
  dsimp only at hi ⊢
  split
  · rename_i hz
    rw [ite_eq_left hz] at hi
    exact (Nat.lt_irrefl _ hi).elim
  · rename_i hn
    have ht := Nat.testBit_log2 (n := (m >>> (6 * i)) &&& 63) (by simpa using hn)
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ht
    exact ht.1

/-- Completion after an arbitrary global renaming of the six colours. -/
def Fits (K : List Nat) (w : Nat → Fin 6) : Prop :=
  ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ w)

private def separates (m n u i j : Nat) : Bool :=
  let a := corePin n i
  let b := corePin n j
  let x := corePin m (u * i % 546)
  let y := corePin m (u * j % 546)
  (a < 6 && b < 6 && a == b) && (x < 6 && y < 6 && x != y)

private theorem separated {K L : List Nat} {w : Nat → Fin 6} {u i j : Nat}
    (hw : Fits K w) (hv : Fits L (unitImage u w))
    (h : separates (pinMask K) (pinMask L) u i j = true) : False := by
  obtain ⟨π, hπ⟩ := hw
  obtain ⟨σ, hσ⟩ := hv
  have hπ' := known_pinMask hπ
  have hσ' := known_pinMask hσ
  simp only [separates, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hi, hj⟩, he⟩, ⟨hx, hy⟩, hn⟩ := h
  have heq : w (u * i % 546) = w (u * j % 546) :=
    σ.injective (Fin.ext ((corePin_eq hσ' hi).trans (he.trans (corePin_eq hσ' hj).symm)))
  apply hn
  rw [← corePin_eq hπ' hx, ← corePin_eq hπ' hy, Function.comp_apply, Function.comp_apply, heq]

private def overlapPairs : List (Nat × Nat) :=
  [(118, 182), (15, 254), (30, 182), (117, 327), (9, 164), (180, 221), (91, 195),
   (135, 307), (121, 182), (182, 228), (145, 228), (178, 182), (39, 46), (2, 88), (5, 12)]

private theorem all_pairs :
    (cores.all fun K => units.all fun u =>
      u == 1 || (u == 545 && decide (K = cores[3]!)) ||
      overlapPairs.any fun p => separates (pinMask K) (pinMask K) u p.1 p.2) = true := by
  decide +kernel

/-- If the word and the image complete the same pattern, possibly after
different colour permutations, the unit is 1 or is 545 with pattern four. -/
theorem same_core_unit {K : List Nat} (hK : K ∈ cores) {u : Nat} {w : Nat → Fin 6}
    (hu : u ∈ units) (hw : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ w))
    (hv : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ unitImage u w)) :
    u = 1 ∨ (K = cores[3]! ∧ u = 545) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp all_pairs K hK) u hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr h.symm
  · obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
    exact (separated hw hv hp).elim

private def fourthReversalProof : Dual :=
  match fourthVerdict 545 with
  | some (.image _ t) => t
  | _ => .sourceClash 0 0 0

private theorem fourth_reversal_checked :
    checkDual 545 (pinMask cores[3]!) fourthReversalProof = true := by
  decide +kernel

/-- A proper completion cannot return to its own pattern by any nonidentity
unit that also yields a proper image. The two renamings may differ. -/
theorem proper_same_core_unit {K : List Nat} (hK : K ∈ cores) {u : Nat} {w : Nat → Fin 6}
    (hu : u ∈ units) (hw : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ w))
    (hv : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ unitImage u w))
    (hs : SchurColoring 545 w) (hp : SchurColoring 545 (unitImage u w)) : u = 1 := by
  rcases same_core_unit hK hu hw hv with h | ⟨rfl, rfl⟩
  · exact h
  · obtain ⟨π, hπ⟩ := hw
    exact (checkDual_sound (known_pinMask hπ) (hs.comp_perm π) (hp.comp_perm π)
      fourth_reversal_checked).elim

/-- If two proper images complete the same tracked pattern after independent
renamings, they use the same unit. The source word is unrestricted. -/
theorem goodUnits_common_core {w : Nat → Fin 6} {u v : Nat} {K : List Nat}
    (hK : K ∈ cores) (hu : u ∈ goodUnits w) (hv : v ∈ goodUnits w)
    (hU : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ unitImage u w))
    (hV : ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ unitImage v w)) : u = v := by
  obtain ⟨huLt, huCop, huProper⟩ := mem_goodUnits.mp hu
  obtain ⟨hvLt, hvCop, hvProper⟩ := mem_goodUnits.mp hv
  obtain ⟨a, hau, haCop⟩ := unit_inverse546 huCop
  let r := a * v % 546
  have hrUnit : r ∈ units :=
    mem_units.mpr ⟨Nat.mod_lt _ (by decide), coprime_mul_mod haCop hvCop⟩
  have hur : u * r % 546 = v := mul_mod_cancel hau hvLt
  have hcomp : unitImage r (unitImage u w) = unitImage v w := by
    rw [unitImage_comp, hur]
  have hr : r = 1 :=
    proper_same_core_unit hK hrUnit hU (by rw [hcomp]; exact hV) huProper
      (by rw [hcomp]; exact hvProper)
  simpa only [hr, Nat.mul_one, Nat.mod_eq_of_lt huLt] using hur

/-- Distinct good residues of a tracked word yield distinct partitions on
the prefix, even when the original word is improper. -/
theorem goodUnits_distinct {u v : Nat} {w : Nat → Fin 6} (hw : InPatterns w)
    (hu : u ∈ goodUnits w) (hv : v ∈ goodUnits w) (π : Equiv.Perm (Fin 6))
    (he : ∀ i, 1 ≤ i → i ≤ 545 → π (unitImage u w i) = unitImage v w i) : u = v := by
  obtain ⟨_, huCop, huProper⟩ := mem_goodUnits.mp hu
  obtain ⟨K, hK, σ, hσ⟩ := inPatterns_unitImage hw huCop huProper
  refine goodUnits_common_core hK hu hv ⟨σ, hσ⟩ ⟨π.symm.trans σ, ?_⟩
  intro i d hi hi' hpin hd
  rw [Function.comp_apply, Equiv.trans_apply, ← he i hi hi', π.symm_apply_apply]
  exact hσ i d hi hi' hpin hd

/-- Among two or more proper images at least one lands in a pattern other
than the exceptional fourth row. -/
theorem exists_goodUnit_other {w : Nat → Fin 6} (hw : InPatterns w)
    (hn : 1 < (goodUnits w).card) :
    ∃ u ∈ goodUnits w, ∃ K ∈ cores, K ≠ cores[3]! ∧
      ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ unitImage u w) := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp hn
  obtain ⟨_, huc, hup⟩ := mem_goodUnits.mp hu
  obtain ⟨_, hvc, hvp⟩ := mem_goodUnits.mp hv
  obtain ⟨K, hK, hU⟩ := inPatterns_unitImage hw huc hup
  obtain ⟨L, hL, hV⟩ := inPatterns_unitImage hw hvc hvp
  by_cases hk : K = cores[3]!
  · refine ⟨v, hv, L, hL, ?_, hV⟩
    intro hl
    exact hne (goodUnits_common_core hK hu hv hU (by rw [hk, ← hl]; exact hV))
  · exact ⟨u, hu, K, hK, hk, hU⟩

/-- A fixed completion admits at most twelve proper images, even when the
completion itself is improper. -/
theorem goodUnits_le_twelve {w : Nat → Fin 6} (hw : InPatterns w) :
    (goodUnits w).card ≤ 12 := by
  by_cases hn : 1 < (goodUnits w).card
  · obtain ⟨u, hu, K, hK, hne, hk⟩ := exists_goodUnit_other hw hn
    rw [goodUnits_card_image (mem_goodUnits.mp hu).2.1]
    exact goodUnits_le_twelve_of_other hK hne hk
  · omega

/-- The same bound holds as soon as one image is tracked, without a
properness hypothesis on either the original or the tracked word. -/
theorem goodUnits_le_twelve_of_image {u : Nat} {w : Nat → Fin 6} (hu : u.Coprime 546)
    (hw : InPatterns (unitImage u w)) : (goodUnits w).card ≤ 12 := by
  rw [goodUnits_card_image hu]
  exact goodUnits_le_twelve hw

/-- The source witness for pattern four and residue 85 in the count table.
The checks below verify the word independently of its provenance. -/
private def exampleWord : Nat → Fin 6 :=
  readWord (match fourthVerdict 85 with
    | some (.pair p) => p
    | _ => 0)

private def exampleUnits : List Nat :=
  [1, 61, 73, 85, 205, 319, 331, 349, 355, 421, 445, 493]

private theorem example_checked :
    checkFixed exampleWord 1 cores[3]! = true ∧ checkProper exampleWord = true ∧
      exampleUnits.length = 12 ∧ exampleUnits.Nodup ∧
      (exampleUnits.all fun u => units.contains u && checkProper (unitImage u exampleWord)) =
        true := by
  decide +kernel

/-- Twelve is attained by a single proper completion of pattern four. -/
theorem goodUnits_twelve_attained :
    ∃ w : Nat → Fin 6, Completes cores[3]! w ∧ SchurColoring 545 w ∧
      (goodUnits w).card = 12 := by
  obtain ⟨hfix, hcheck, hlen, hnodup, htests⟩ := example_checked
  have hw := checkFixed_sound hfix
  have ht : InPatterns exampleWord :=
    ⟨cores[3]!, by decide +kernel, Equiv.refl _, hw⟩
  refine ⟨exampleWord, hw, checkProper_sound hcheck, le_antisymm (goodUnits_le_twelve ht) ?_⟩
  have hsub : exampleUnits.toFinset ⊆ goodUnits exampleWord := by
    intro u hu
    have h := List.all_eq_true.mp htests u (List.mem_toFinset.mp hu)
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, mem_units] at h
    exact mem_goodUnits.mpr ⟨h.1.1, h.1.2, checkProper_sound h.2⟩
  simpa [List.toFinset_card_of_nodup hnodup, hlen] using Finset.card_le_card hsub

/-- Each list uses the one-based positions in the public catalogue. -/
def firstEleven : List (List Nat) :=
  [1, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23].map fun i => cores[i - 1]!

def secondEleven : List (List Nat) :=
  [2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 20].map fun i => cores[i - 1]!

theorem classify_cores : ∀ K ∈ cores, K = cores[3]! ∨ K ∈ firstEleven ∨ K ∈ secondEleven := by
  decide +kernel

private def crossPairs : List (Nat × Nat) :=
  overlapPairs ++ [(34, 364), (61, 364), (11, 364)]

/-- Restricting attention to the positive prefix makes the identity unit
act trivially, regardless of the values assigned outside the prefix. -/
theorem Fits.one {K : List Nat} {w : Nat → Fin 6} (hw : Fits K w) : Fits K (unitImage 1 w) := by
  obtain ⟨π, hπ⟩ := hw
  refine ⟨π, ?_⟩
  intro i c hi hi' hpin hc
  simp only [Function.comp_apply, unitImage, one_mul, Nat.mod_eq_of_lt (by omega : i < 546)]
  exact hπ i c hi hi' hpin hc

private theorem distinct_checked :
    (cores.all fun K => cores.all fun L => decide (K = L) ||
      crossPairs.any fun p =>
        separates (pinMask K) (pinMask L) 1 p.1 p.2 ||
        separates (pinMask L) (pinMask K) 1 p.1 p.2) = true := by
  decide +kernel

/-- A word belongs to at most one of the 23 patterns, even allowing
independent colour renamings. Properness is unnecessary. -/
theorem Fits.unique {K L : List Nat} {w : Nat → Fin 6} (hK : K ∈ cores) (hL : L ∈ cores)
    (hw : Fits K w) (hv : Fits L w) : K = L := by
  have hs := List.all_eq_true.mp (List.all_eq_true.mp distinct_checked K hK) L hL
  rw [Bool.or_eq_true] at hs
  rcases hs with he | hp
  · exact of_decide_eq_true he
  · obtain ⟨p, _, hc⟩ := List.any_eq_true.mp hp
    rw [Bool.or_eq_true] at hc
    rcases hc with h | h
    · exact (separated hw hv.one h).elim
    · exact (separated hv hw.one h).elim

private theorem cross_checked :
    (secondEleven.all fun K => units.all fun u => firstEleven.all fun L =>
      crossPairs.any fun p => separates (pinMask K) (pinMask L) u p.1 p.2) = true := by
  decide +kernel

/-- No word in the second group can map to the first group, even if
the two colour permutations are unrelated and neither word is proper. -/
theorem no_second_to_first {K L : List Nat} {w : Nat → Fin 6} {u : Nat}
    (hK : K ∈ secondEleven) (hL : L ∈ firstEleven) (hu : u ∈ units)
    (hw : Fits K w) (hv : Fits L (unitImage u w)) : False := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp cross_checked K hK) u hu) L hL
  obtain ⟨⟨i, j⟩, _, hp⟩ := List.any_eq_true.mp h
  exact separated hw hv hp

/-- For arbitrary unit images, take their ratio modulo 546. -/
theorem no_opposite_images {K L : List Nat} {w : Nat → Fin 6} {u v : Nat}
    (hK : K ∈ secondEleven) (hL : L ∈ firstEleven) (hu : u ∈ units) (hv : v ∈ units)
    (hw : Fits K (unitImage u w)) (hz : Fits L (unitImage v w)) : False := by
  obtain ⟨a, ha, hac⟩ := unit_inverse546 (mem_units.mp hu).2
  let r := a * v % 546
  have hr : r ∈ units :=
    mem_units.mpr ⟨Nat.mod_lt _ (by decide), coprime_mul_mod hac (mem_units.mp hv).2⟩
  have hur : u * r % 546 = v := mul_mod_cancel ha (mem_units.mp hv).1
  have eq : unitImage r (unitImage u w) = unitImage v w := by
    rw [unitImage_comp, hur]
  exact no_second_to_first hK hL hr hw (by rw [eq]; exact hz)

/-- Every matching destination of a fixed word is in a single group
together with the shared fourth pattern. No properness assumption is needed. -/
theorem images_one_group (w : Nat → Fin 6) :
    ∃ G ∈ [firstEleven, secondEleven], ∀ u ∈ units, ∀ K ∈ cores,
      Fits K (unitImage u w) → K ∈ cores[3]! :: G := by
  by_cases h : ∃ u ∈ units, ∃ K ∈ secondEleven, Fits K (unitImage u w)
  · obtain ⟨u, hu, K, hK, hw⟩ := h
    refine ⟨secondEleven, by simp, ?_⟩
    intro v hv L hL hz
    rcases classify_cores L hL with e | h₁ | h₂
    · exact List.mem_cons.mpr (Or.inl e)
    · exact (no_opposite_images hK h₁ hu hv hw hz).elim
    · exact List.mem_cons.mpr (Or.inr h₂)
  · refine ⟨firstEleven, by simp, ?_⟩
    intro v hv L hL hz
    rcases classify_cores L hL with e | h₁ | h₂
    · exact List.mem_cons.mpr (Or.inl e)
    · exact List.mem_cons.mpr (Or.inr h₁)
    · exact (h ⟨v, hv, L, h₂, hz⟩).elim

theorem goodUnits_one_group {w : Nat → Fin 6} (hw : InPatterns w) :
    ∃ G ∈ [firstEleven, secondEleven], ∀ u ∈ goodUnits w,
      ∃ K ∈ cores[3]! :: G, Fits K (unitImage u w) := by
  obtain ⟨G, hg, hall⟩ := images_one_group w
  refine ⟨G, hg, ?_⟩
  intro u hu
  obtain ⟨hlt, hc, hp⟩ := mem_goodUnits.mp hu
  obtain ⟨K, hk, hfit⟩ := inPatterns_unitImage hw hc hp
  exact ⟨K, hall u (mem_units.mpr ⟨hlt, hc⟩) K hk hfit, hfit⟩

/-- The two twelve-element lists meet only in pattern four. -/
theorem group_lists :
    (∀ K ∈ firstEleven, K ∉ secondEleven) ∧
    ∀ G ∈ [firstEleven, secondEleven],
      (cores[3]! :: G).length = 12 ∧ (cores[3]! :: G).Nodup ∧
      ∀ K ∈ cores[3]! :: G, K ∈ cores := by
  decide +kernel

theorem no_first_to_second {K L : List Nat} {w : Nat → Fin 6} {u : Nat}
    (hK : K ∈ firstEleven) (hL : L ∈ secondEleven) (hu : u ∈ units)
    (hw : Fits K w) (hv : Fits L (unitImage u w)) : False := by
  exact no_opposite_images hL hK hu (v := 1) (by decide +kernel) hv hw.one

/-- At equality every one of the twelve destinations in that group occurs. -/
theorem goodUnits_fill_group {w : Nat → Fin 6} (hw : InPatterns w)
    (hn : (goodUnits w).card = 12) :
    ∃ G ∈ [firstEleven, secondEleven], ∀ K ∈ cores[3]! :: G,
      ∃ u ∈ goodUnits w, Fits K (unitImage u w) := by
  obtain ⟨G, hg, hall⟩ := goodUnits_one_group hw
  obtain ⟨hlen, hnd, hsub⟩ := group_lists.2 G hg
  let f (u : Nat) (hu : u ∈ goodUnits w) := Classical.choose (hall u hu)
  have hf (u : Nat) (hu : u ∈ goodUnits w) :
      f u hu ∈ cores[3]! :: G ∧ Fits (f u hu) (unitImage u w) :=
    Classical.choose_spec (hall u hu)
  have hinj : ∀ u v hu hv, f u hu = f v hv → u = v := by
    intro u v hu hv h
    exact goodUnits_common_core (hsub _ (hf u hu).1) hu hv (hf u hu).2
      (by rw [h]; exact (hf v hv).2)
  have hs := Finset.surj_on_of_inj_on_of_card_le (t := (cores[3]! :: G).toFinset)
    f (fun u hu => List.mem_toFinset.mpr (hf u hu).1) hinj
    (by rw [List.toFinset_card_of_nodup hnd, hlen, hn])
  refine ⟨G, hg, ?_⟩
  intro K hK
  obtain ⟨u, hu, rfl⟩ := hs K (List.mem_toFinset.mpr hK)
  exact ⟨u, hu, (hf u hu).2⟩

/-- If the other destinations are too few, a good image must complete
a member of the selected list. -/
theorem goodUnits_hit {G S : List (List Nat)} {w : Nat → Fin 6}
    (hG : ∀ K ∈ G, K ∈ cores)
    (hall : ∀ u ∈ goodUnits w, ∃ K ∈ G, Fits K (unitImage u w))
    (hs : (G.filter fun K => !S.contains K).length < (goodUnits w).card) :
    ∃ u ∈ goodUnits w, ∃ K ∈ S, Fits K (unitImage u w) := by
  classical
  by_contra h
  let R := G.filter fun K => !S.contains K
  have ht (u : ↥(goodUnits w)) : ∃ K ∈ R, Fits K (unitImage u w) := by
    obtain ⟨K, hk, hw⟩ := hall u u.property
    have hn : K ∉ S := fun he => h ⟨u, u.property, K, he, hw⟩
    exact ⟨K, List.mem_filter.mpr ⟨hk, by simp [hn]⟩, hw⟩
  let f : ↥(goodUnits w) → ↥(R.toFinset) :=
    fun u => ⟨(ht u).choose, List.mem_toFinset.mpr (ht u).choose_spec.1⟩
  have hi : Function.Injective f := by
    intro u v huv
    have he : (ht u).choose = (ht v).choose := congrArg Subtype.val huv
    have hk := (List.mem_filter.mp (ht u).choose_spec.1).1
    exact Subtype.ext (goodUnits_common_core (hG _ hk) u.property v.property
      (ht u).choose_spec.2 (by rw [he]; exact (ht v).choose_spec.2))
  exact (Nat.not_lt.mpr ((Finset.card_le_card_of_injective hi).trans
    (List.toFinset_card_le _))) hs

end ClassicalSchur.Locked545
