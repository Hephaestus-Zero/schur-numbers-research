/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedDistance545
import ClassicalSchur.PairTrace545

/-! # Edits when the complementary set of colours stays fixed

A frozen colour cannot occur at a pin that changes colour. The bound
on internal edits counts fixed sites only, so free positions can still
take any colour compatible with properness.
-/

namespace ClassicalSchur.Locked545

/-- The fixed sites of a pattern, indexed from one. -/
def fixedPins (K : List ℕ) : Finset ℕ :=
  (Finset.Icc 1 545).filter fun j => (K[j-1]?).getD 6 < 6

/-- The forward mask marks fixed sites of d. The reverse mask marks their
reflections in 546. The two bit tests certify sums and differences. -/
private def pinMasks (p d : ℕ) : ℕ × ℕ :=
  (List.range 545).foldl (fun masks i =>
    if (p >>> (3 * i)) % 8 == d then
      (masks.1 ||| (1 <<< (i + 1)), masks.2 ||| (1 <<< (545 - i)))
    else masks) (0, 0)

/-- A pin at twice x, a pair differing by x, or a pair with sum x. -/
private def blockedAt (f r x : ℕ) : Bool :=
  f.testBit (2 * x) || (f &&& (f >>> x)) != 0 || (f &&& (r >>> (546 - x))) != 0

private def lockedTest (K : List ℕ) : Bool :=
  let p := pack K
  (List.range 6).all fun d =>
    let masks := pinMasks p d
    (List.range 545).all fun i =>
      let c := (p >>> (3 * i)) % 8
      decide (6 ≤ c) || c == d || blockedAt masks.1 masks.2 (i + 1)

/-- List the smaller endpoints of complementary pairs, including 273
for a double. Each 30-bit charge contains both endpoints and site 546. -/
private def endCharges (m : ℕ) : ℕ :=
  (List.range 273).foldl (fun bits i =>
    let u := i + 1
    if m.testBit u then u + ((546 - u) <<< 10) + (546 <<< 20) + (bits <<< 30)
    else bits) 0

private def terminalTest (K : List ℕ) : Bool :=
  let p := pack K
  (List.range 6).all fun d =>
    let masks := pinMasks p d
    lossPack p (1 <<< 546) d 27 (endCharges (masks.1 &&& masks.2)) 0

private theorem pinMasks_sound {K : List ℕ} {w : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (d : Fin 6) :
    let m := pinMasks (pack K) d.val
    (∀ j, m.1.testBit j = true → j ∈ fixedPins K ∧ w j = d) ∧
    (∀ j, m.2.testBit j = true → j ≤ 545 ∧ 546 - j ∈ fixedPins K ∧ w (546 - j) = d) := by
  let good (m : ℕ × ℕ) :=
    (∀ j, m.1.testBit j = true → j ∈ fixedPins K ∧ w j = d) ∧
    (∀ j, m.2.testBit j = true → j ≤ 545 ∧ 546 - j ∈ fixedPins K ∧ w (546 - j) = d)
  let step (m : ℕ × ℕ) (i : ℕ) :=
    if (pack K >>> (3 * i)) % 8 == d.val then
      (m.1 ||| (1 <<< (i + 1)), m.2 ||| (1 <<< (545 - i)))
    else m
  have inc (m : ℕ × ℕ) (hm : good m) (i : ℕ) (hi : i < 545) : good (step m i) := by
    unfold step
    split
    · rename_i h
      have he := packed_fixed_digit hk (i := i + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel, beq_iff_eq] at h he
      rw [h] at he
      have hp : i + 1 ∈ fixedPins K ∧ w (i + 1) = d := by
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by simp [he]⟩, Fin.ext (hw _ _ (by omega) (by omega) he d.isLt)⟩
      constructor
      · intro j hj
        simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hj
        rcases hj with h' | rfl
        · exact hm.1 j h'
        · exact hp
      · intro j hj
        simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hj
        rcases hj with h' | rfl
        · exact hm.2 j h'
        · rw [show 546 - (545 - i) = i + 1 by omega]
          exact ⟨by omega, hp⟩
    · exact hm
  have fold (xs : List ℕ) (hxs : ∀ i ∈ xs, i < 545) (m : ℕ × ℕ) (hm : good m) :
      good (xs.foldl step m) := by
    induction xs generalizing m with
    | nil => exact hm
    | cons i xs ih =>
      exact ih (fun j hj => hxs j (by simp [hj])) (step m i) (inc m hm i (hxs i (by simp)))
  exact fold (List.range 545) (fun _ h => List.mem_range.mp h) (0, 0) (by simp [good])

private theorem blockedAt_sound {K : List ℕ} {w : ℕ → Fin 6} {i f r : ℕ} {c : Fin 6}
    (hi : 1 ≤ i) (hi' : i ≤ 545)
    (hf : ∀ j, f.testBit j = true → j ∈ fixedPins K ∧ w j = c)
    (hr : ∀ j, r.testBit j = true → j ≤ 545 ∧ 546 - j ∈ fixedPins K ∧ w (546 - j) = c)
    (hb : blockedAt f r i = true) : LockedCore.Blocks 545 (fixedPins K) w i c := by
  have overlap {g s : ℕ} (h : f &&& (g >>> s) ≠ 0) :
      ∃ j, f.testBit j = true ∧ g.testBit (s + j) = true := by
    refine ⟨(f &&& (g >>> s)).log2, ?_⟩
    simpa only [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.add_comm]
      using Nat.testBit_log2 h
  have bounds {j : ℕ} (hj : j ∈ fixedPins K) : 1 ≤ j ∧ j ≤ 545 :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  simp only [blockedAt, Bool.or_eq_true, bne_iff_ne] at hb
  rcases hb with (hd | hdiff) | hsum
  · rw [two_mul] at hd
    have h := hf _ hd
    refine ⟨i, i, hi, hi, (bounds h.1).2, by simp, ?_⟩
    intro j hj hne
    have : j = i + i := by simpa [hne] using hj
    exact this.symm ▸ h
  · obtain ⟨j, hj, hij⟩ := overlap hdiff
    have ha := hf _ hj
    have hb := hf _ hij
    refine ⟨i, j, hi, (bounds ha.1).1, (bounds hb.1).2, by simp, ?_⟩
    intro k hk hne
    have : k = j ∨ k = i + j := by simpa [hne] using hk
    rcases this with rfl | rfl
    · exact ha
    · exact hb
  · obtain ⟨j, hj, hij⟩ := overlap hsum
    have ha := hf _ hj
    obtain ⟨hj', hb⟩ := hr _ hij
    have he : j + (546 - (546 - i + j)) = i := by omega
    refine ⟨j, 546 - (546 - i + j), (bounds ha.1).1, (bounds hb.1).1,
      by omega, by simp [he], ?_⟩
    intro k hk hne
    have : k = j ∨ k = 546 - (546 - i + j) := by simpa [he, hne] using hk
    rcases this with rfl | rfl
    · exact ha
    · exact hb

private theorem lockedTest_sound {K : List ℕ} {w : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (h : lockedTest K = true) :
    LockedCore.Locked 545 (fixedPins K) w := by
  intro i hi d hd
  obtain ⟨hir, hfix⟩ := Finset.mem_filter.mp hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hir
  have hx := packed_fixed_digit hk hlo hhi
  rw [hx, Option.getD_some] at hfix
  have hw' : (w i).val = (pack K >>> (3 * (i - 1))) % 8 := hw i _ hlo hhi hx hfix
  have hd' := List.all_eq_true.mp h d.val (List.mem_range.mpr d.isLt)
  have hp := List.all_eq_true.mp hd' (i - 1) (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rcases hp with (hge | heq) | hblock
  · exact (not_le.mpr hfix hge).elim
  · exact (hd (Fin.ext (hw'.trans heq).symm)).elim
  · rw [Nat.sub_add_cancel hlo] at hblock
    have hm := pinMasks_sound hk hw d
    exact blockedAt_sound hlo hhi hm.1 hm.2 hblock

private theorem rename_locked {P : Finset ℕ} {w : ℕ → Fin 6}
    (h : LockedCore.Locked 545 P w) (π : Equiv.Perm (Fin 6)) :
    LockedCore.Locked 545 P (π ∘ w) := by
  intro i hi d hd
  obtain ⟨c, rfl⟩ := π.surjective d
  obtain ⟨x, y, hx, hy, hle, hm, he⟩ := h i hi c (fun h' => hd (congrArg π h'))
  refine ⟨x, y, hx, hy, hle, hm, ?_⟩
  intro j hj hne
  exact ⟨(he j hj hne).1, congrArg π (he j hj hne).2⟩

set_option exponentiation.threshold 550 in
private theorem terminalTest_sound {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) (h : terminalTest K = true) :
    27 ≤ (changedFixedSitesOf K (π ∘ w) v (v 546)).card := by
  obtain ⟨d, hd⟩ := π.surjective (v 546)
  have ha : ∀ i, (1 <<< 546 : ℕ).testBit i = true → v i = π d := by
    intro i hi
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    exact hd.symm
  have hh := List.all_eq_true.mp h d.val (List.mem_range.mpr d.isLt)
  rw [← hd]
  exact lossPack_sound hk hw hv π ha hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
private theorem all_locked : cores.all lockedTest = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem all_terminal : cores.all terminalTest = true := by
  decide +kernel

/-- Each fixed pin has a blocker, entirely among the pins, for every
alternative colour. This holds for every completion and relabelling. -/
theorem cores_locked {K : List ℕ} {w : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (π : Equiv.Perm (Fin 6)) :
    LockedCore.Locked 545 (fixedPins K) (π ∘ w) :=
  rename_locked (lockedTest_sound hk hw (List.all_eq_true.mp all_locked K hk)) π

/-- The colour at site 546 must lose at least 27 of its original fixed pins. -/
theorem terminal_source_loses_twenty_seven {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) :
    27 ≤ (changedFixedSitesOf K (π ∘ w) v (v 546)).card :=
  terminalTest_sound hk hw hv π (List.all_eq_true.mp all_terminal K hk)

variable {K : List ℕ} {π : Equiv.Perm (Fin 6)} {w v : ℕ → Fin 6}

/-- Adopting a new colour at a fixed pin requires an edit at another
fixed pin that originally carried the adopted colour. -/
theorem fixed_adoption_forces_source_loss
    (hl : LockedCore.Locked 545 (fixedPins K) (π ∘ w)) (hv : SchurColoring 546 v)
    {x : ℕ} (hx : x ∈ fixedPins K) (he : π (w x) ≠ v x) :
    ∃ y ∈ changedFixedSitesOf K (π ∘ w) v (v x), y ≠ x := by
  have block := hl x hx (v x) he.symm
  obtain ⟨y, hy, hyx, hcol⟩ := block.other_edit (f := v) (hv.mono (by decide))
  obtain ⟨hfix, hchange⟩ := Finset.mem_filter.mp hy
  obtain ⟨hrange, hpin⟩ := Finset.mem_filter.mp hfix
  exact ⟨y, Finset.mem_filter.mpr ⟨hrange, hpin, hcol, hchange.symm⟩, hyx⟩

/-- Freezing every source colour outside `R` also prevents any changed
fixed pin from adopting a colour outside `R`. -/
theorem changed_pin_stays_released
    (hl : LockedCore.Locked 545 (fixedPins K) (π ∘ w)) (hv : SchurColoring 546 v)
    {R : Finset (Fin 6)} (hfreeze : ∀ i ∈ fixedPins K, π (w i) ∉ R → v i = π (w i))
    {x : ℕ} (hx : x ∈ fixedPins K) (he : π (w x) ≠ v x) :
    π (w x) ∈ R ∧ v x ∈ R := by
  have released (i : ℕ) (hi : i ∈ fixedPins K) (he' : π (w i) ≠ v i) : π (w i) ∈ R := by
    by_contra h
    exact he' (hfreeze i hi h).symm
  obtain ⟨y, hy, _⟩ := fixed_adoption_forces_source_loss hl hv hx he
  obtain ⟨hrange, hpin, hcol, hchange⟩ := Finset.mem_filter.mp hy
  exact ⟨released x hx he, hcol ▸ released y (Finset.mem_filter.mpr ⟨hrange, hpin⟩) hchange⟩

/-- Freezing all other colours confines the terminal colour and every
fixed-site edit to the released palette. -/
theorem frozen_complement {K : List ℕ} {w v : ℕ → Fin 6} (hk : K ∈ cores)
    (hw : Completes K w) (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6))
    {R : Finset (Fin 6)} (hfreeze : ∀ i ∈ fixedPins K, π (w i) ∉ R → v i = π (w i)) :
    v 546 ∈ R ∧ (∀ x ∈ fixedPins K, π (w x) ∈ R → v x ∈ R) ∧
      60 ≤ ((fixedPins K).filter fun i =>
        π (w i) ∈ R ∧ v i ∈ R ∧ π (w i) ≠ v i).card := by
  have hl := cores_locked hk hw π
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 27) (terminal_source_loses_twenty_seven hk hw hv π))
    obtain ⟨hrange, hpin, hcol, he⟩ := Finset.mem_filter.mp hi
    have hfix : i ∈ fixedPins K := Finset.mem_filter.mpr ⟨hrange, hpin⟩
    rw [← hcol]
    exact (changed_pin_stays_released hl hv hfreeze hfix he).1
  · intro x hx hr
    by_cases he : π (w x) = v x
    · exact he ▸ hr
    · exact (changed_pin_stays_released hl hv hfreeze hx he).2
  · refine (fixed_distance hk hw hv π.symm).trans (Finset.card_le_card ?_)
    intro i hi
    obtain ⟨hrange, hpin, hne⟩ := Finset.mem_filter.mp hi
    have hfix : i ∈ fixedPins K := Finset.mem_filter.mpr ⟨hrange, hpin⟩
    have he : π (w i) ≠ v i := fun h ↦ hne (by rw [← h, π.symm_apply_apply])
    obtain ⟨hs, ht⟩ := changed_pin_stays_released hl hv hfreeze hfix he
    exact Finset.mem_filter.mpr ⟨hfix, hs, ht, he⟩

/-! ## Capacity for a single colour -/

/-- A bit test for a blocking sum or difference using fixed sites. -/
def sourceBlocked (K : List ℕ) (d : Fin 6) (i : ℕ) : Bool :=
  let m := pinMasks (pack K) d.val
  blockedAt m.1 m.2 i

theorem unblocked_of_colour {K : List ℕ} {w : ℕ → Fin 6} {d : Fin 6} {i : ℕ}
    (hk : K ∈ cores) (hw : Completes K w) (hp : SchurColoring 545 w)
    (hi : 1 ≤ i) (hi' : i ≤ 545) (hd : w i = d) : sourceBlocked K d i = false := by
  subst d
  obtain ⟨hf, hr⟩ := pinMasks_sound hk hw (w i)
  apply Bool.eq_false_iff.mpr
  intro hb
  have h := blockedAt_sound hi hi' hf hr hb
  obtain ⟨j, hj, _⟩ := h.other_edit hp
  exact (Finset.mem_filter.mp hj).2 rfl

/-- The forward pin count and the number of sites not blocked by pins of colour d. -/
def colourCapacity (K : List ℕ) (d : Fin 6) : ℕ × ℕ :=
  let m := pinMasks (pack K) d.val
  (((List.range' 1 545).filter fun i => m.1.testBit i).length,
   ((List.range' 1 545).filter fun i => !blockedAt m.1 m.2 i).length)

private theorem site_count (p : ℕ → Bool) :
    ((List.range' 1 545).filter p).length =
      ((Finset.Icc 1 545).filter fun i => p i = true).card := by
  have hnd : ((List.range' 1 545).filter p).Nodup :=
    List.Nodup.filter _ (by simp [List.nodup_range'])
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_Icc]
  have hr : i ∈ List.range' 1 545 ↔ 1 ≤ i ∧ i ≤ 545 := by
    rw [List.mem_range']
    constructor
    · rintro ⟨j, hj, he⟩
      omega
    · intro h
      exact ⟨i-1, by omega, by omega⟩
  rw [hr]

theorem colourCapacity_lower {K : List ℕ} {w : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (d : Fin 6) :
    (colourCapacity K d).1 ≤ ((Finset.Icc 1 545).filter fun i => w i = d).card := by
  simp only [colourCapacity, site_count]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hbound, hbit⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hbound, ((pinMasks_sound hk hw d).1 i hbit).2⟩

theorem unblocked_of_update {K : List ℕ} {w : ℕ → Fin 6} {d : Fin 6} {i : ℕ}
    (hk : K ∈ cores) (hw : Completes K w) (hi : 1 ≤ i) (hi' : i ≤ 545)
    (hp : SchurColoring 545 (Function.update w i d)) : sourceBlocked K d i = false := by
  obtain ⟨hf, hr⟩ := pinMasks_sound hk hw d
  apply Bool.eq_false_iff.mpr
  intro hb
  have h := blockedAt_sound hi hi' hf hr hb
  have h' : LockedCore.Blocks 545 (fixedPins K) w i (Function.update w i d i) := by
    simpa using h
  obtain ⟨j, hj, hne, _⟩ := h'.other_edit hp
  exact (Finset.mem_filter.mp hj).2 (Function.update_of_ne hne d w)

open scoped Classical in
/-- Count the existing sites of a colour and all possible individual additions.
The additions need not be simultaneously legal. -/
theorem colourCapacity_update_upper {K : List ℕ} {w : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hp : SchurColoring 545 w) (d : Fin 6) :
    ((Finset.Icc 1 545).filter fun i =>
      w i = d ∨ (w i ≠ d ∧ SchurColoring 545 (Function.update w i d))).card ≤
        (colourCapacity K d).2 := by
  simp only [colourCapacity, site_count, Bool.not_eq_true']
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hbound, hd⟩ := Finset.mem_filter.mp hi
  obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hbound
  refine Finset.mem_filter.mpr ⟨hbound, ?_⟩
  rcases hd with he | ⟨_, hp'⟩
  · exact unblocked_of_colour hk hw hp hi hi' he
  · exact unblocked_of_update hk hw hi hi' hp'

end ClassicalSchur.Locked545
