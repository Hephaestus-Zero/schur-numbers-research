/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.ReleaseCounts545

/-!
# Releasing colours 2, 3, 4, 5 in pattern 4

The two frozen classes have reported labels 0, 1 and pattern labels 2, 0.
After cutting four sites from the hull for 0, the two hulls are sum-free.
Every feasible transfer extends to one of six choices of this cut. Their
unions form three inclusion chains, so a word has at most three maximal
transfer domains. Under a separate bound on the number of movable sites,
all of them can move at once and a single 361-site problem remains.

The conclusions require a proper completion with the specified alignment.
They do not assert that the tracked patterns cover all proper words.
-/

namespace ClassicalSchur.Locked545.Release2345

open Finset

def mask : Finset (Fin 6) := {2, 3, 4, 5}

/-- A possible position for core colour `d` given the pins of pattern 4. -/
def hull (d : Fin 6) : List ℕ :=
  (List.range' 1 545).filter fun i => !sourceBlocked cores[3]! d i

/-- Small sets of sites to omit from the hull of reported colour 0. -/
def omitted : Fin 6 → List ℕ :=
  ![[158, 265, 281, 388], [98, 158, 388, 448], [98, 158, 265, 388],
    [98, 205, 341, 448], [98, 205, 158, 448], [98, 205, 158, 265]]

def left (k : Fin 6) := (hull 2).filter fun i => !(omitted k).contains i

def right := hull 0

/-- Two sum-free sets whose union can contain the two frozen classes. -/
def cover (k : Fin 6) : Finset ℕ := (left k).toFinset ∪ right.toFinset

/-- Sites left after filling the two frozen classes, including the new endpoint. -/
def domain (k : Fin 6) := insert 546 (Icc 1 545 \ cover k)

def problem (k : Fin 6) (j : Fin 6) : Prop :=
  ∃ g : ℕ → Fin 6, LockedCore.ProperPins 546 (domain k) g ∧
    (∀ i ∈ domain k, g i ∈ mask) ∧ g 546 = j

/-! ### Finite checks on the two hulls -/

private def bits : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| bits xs

private theorem mem_bits (xs : List ℕ) (x : ℕ) : (bits xs).testBit x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons a as ih =>
    simp only [bits, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    rw [eq_comm (a := a)]

private def check (xs : List ℕ) :=
  let b := bits xs
  xs.all fun x => b &&& (b >>> x) == 0

private theorem check_sound {xs : List ℕ} (h : check xs = true) :
    ∀ x ∈ xs.toFinset, ∀ y ∈ xs.toFinset, x + y ∉ xs.toFinset := by
  intro x hx y hy hxy
  have hz : bits xs &&& (bits xs >>> x) = 0 :=
    eq_of_beq (List.all_eq_true.mp h x (List.mem_toFinset.mp hx))
  have hh : (bits xs &&& (bits xs >>> x)).testBit y = true := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, mem_bits, mem_bits]
    exact ⟨List.mem_toFinset.mp hy, by simpa [Nat.add_comm] using List.mem_toFinset.mp hxy⟩
  simp [hz] at hh

private def listed (k : Fin 6) : List ℕ :=
  let b := bits (left k) ||| bits right
  (List.range' 1 545).filter fun x => b.testBit x

section
set_option maxRecDepth 8192

private theorem core_mem : cores[3]! ∈ cores := by decide +kernel

private theorem check_right : check right = true := by decide +kernel

private theorem check_left : ∀ k, check (left k) = true := by decide +kernel

private theorem lengths :
    ∀ k : Fin 6, (listed k).length = ![185, 185, 185, 187, 186, 186] k := by decide +kernel

end

private theorem in_range {i : ℕ} : i ∈ List.range' 1 545 ↔ i ∈ Icc 1 545 := by
  rw [List.mem_range', mem_Icc]
  constructor
  · rintro ⟨j, hj, he⟩
    omega
  · intro h
    exact ⟨i - 1, by omega, by omega⟩

theorem cover_subset (k : Fin 6) : cover k ⊆ Icc 1 545 := by
  intro i hi
  rcases mem_union.mp hi with hl | hr
  · exact in_range.mp
      (List.mem_filter.mp (List.mem_filter.mp (List.mem_toFinset.mp hl)).1).1
  · exact in_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hr)).1

theorem cover_card (k : Fin 6) : (cover k).card = ![185, 185, 185, 187, 186, 186] k := by
  have hd : (listed k).Nodup := List.Nodup.filter _ (by simp [List.nodup_range'])
  have he : (listed k).toFinset = cover k := by
    ext i
    have hs := @cover_subset k i
    simp only [cover, mem_union, List.mem_toFinset] at hs
    simp only [listed, List.mem_toFinset, List.mem_filter, in_range, Nat.testBit_or,
      Bool.or_eq_true, mem_bits, cover, mem_union]
    exact and_iff_right_of_imp hs
  rw [← he, List.toFinset_card_of_nodup hd, lengths]

private theorem cover_sizes (k : Fin 6) :
    185 ≤ (cover k).card ∧ ((cover k).card = 185 ↔ k.val < 3) := by
  rw [cover_card]
  fin_cases k <;> decide

theorem domain_card {k : Fin 6} (hk : k.val < 3) : (domain k).card = 361 := by
  have hn : 546 ∉ Icc 1 545 \ cover k := fun hi =>
    (Nat.not_succ_le_self 545) (mem_Icc.mp (mem_sdiff.mp hi).1).2
  rw [domain, card_insert_of_notMem hn, card_sdiff_of_subset (cover_subset k),
    Nat.card_Icc, (cover_sizes k).2.mpr hk]

/-- The four fixed colour-zero sites exclude one entire omission list. -/
theorem avoid_omit {w : ℕ → Fin 6} {π : Equiv.Perm (Fin 6)}
    (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w)) (h0 : π 0 = 2) :
    ∃ k : Fin 6, ∀ i ∈ omitted k, w i ≠ 0 := by
  have pin (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ 545)
      (hdata : (cores[3]!)[i - 1]? = some 2) : w i = 0 := by
    apply π.injective
    apply Fin.ext
    have htwo : (2 : Fin 6).val = 2 := by decide
    simpa only [Function.comp_apply, h0, htwo] using hp i 2 hi hle hdata (by decide)
  have h183 := pin 183 (by decide) (by decide) (by decide)
  have h256 := pin 256 (by decide) (by decide) (by decide)
  have h290 := pin 290 (by decide) (by decide) (by decide)
  have h363 := pin 363 (by decide) (by decide) (by decide)
  have noSum (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hle : x + y ≤ 545)
      (hx0 : w x = 0) (hy0 : w y = 0) : w (x + y) ≠ 0 := by
    intro hz0
    exact hw x y hx hy hle (hx0.trans hy0.symm) (hz0.trans hx0.symm)
  have noPartner (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hle : x + y ≤ 545)
      (hx0 : w x = 0) (hs0 : w (x + y) = 0) : w y ≠ 0 :=
    fun hy0 => noSum x y hx hy hle hx0 hy0 hs0
  by_cases h98 : w 98 = 0
  · refine ⟨0, ?_⟩
    intro i hi
    change i ∈ [158, 265, 281, 388] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact noPartner 98 158 (by decide) (by decide) (by decide) h98 h256
    · exact noPartner 98 265 (by decide) (by decide) (by decide) h98 h363
    · exact noSum 98 183 (by decide) (by decide) (by decide) h98 h183
    · exact noSum 98 290 (by decide) (by decide) (by decide) h98 h290
  by_cases h158 : w 158 = 0
  · refine ⟨3, ?_⟩
    intro i hi
    change i ∈ [98, 205, 341, 448] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact h98
    · exact noPartner 158 205 (by decide) (by decide) (by decide) h158 h363
    · exact noSum 158 183 (by decide) (by decide) (by decide) h158 h183
    · exact noSum 158 290 (by decide) (by decide) (by decide) h158 h290
  by_cases h388 : w 388 = 0
  · have h205 := noPartner 183 205 (by decide) (by decide) (by decide) h183 h388
    by_cases h448 : w 448 = 0
    · refine ⟨5, ?_⟩
      intro i hi
      change i ∈ [98, 205, 158, 265] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h98
      · exact h205
      · exact h158
      · exact noPartner 183 265 (by decide) (by decide) (by decide) h183 h448
    · refine ⟨4, ?_⟩
      intro i hi
      change i ∈ [98, 205, 158, 448] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h98
      · exact h205
      · exact h158
      · exact h448
  · by_cases h448 : w 448 = 0
    · refine ⟨2, ?_⟩
      intro i hi
      change i ∈ [98, 158, 265, 388] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h98
      · exact h158
      · exact noPartner 183 265 (by decide) (by decide) (by decide) h183 h448
      · exact h388
    · refine ⟨1, ?_⟩
      intro i hi
      change i ∈ [98, 158, 388, 448] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h98
      · exact h158
      · exact h388
      · exact h448

/-! ### Transfer to a pair of sum-free sets -/

variable {w : ℕ → Fin 6} {π : Equiv.Perm (Fin 6)} {k : Fin 6} {D : Finset ℕ}

/-- The left set must still contain every old site of colour 0. -/
def Admissible (w : ℕ → Fin 6) (k : Fin 6) : Prop :=
  ∀ i ∈ omitted k, w i ≠ 0

def transfer (w : ℕ → Fin 6) (k : Fin 6) := Release.sites 545 w mask ∩ cover k

private theorem hull_mem (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    {i : ℕ} {d : Fin 6} (hi : i ∈ Icc 1 545) (he : w i = d) : i ∈ hull (π d) := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hi
  refine List.mem_filter.mpr ⟨in_range.mpr hi, ?_⟩
  rw [unblocked_of_colour core_mem hp (hw.comp_perm π) hl hr (congrArg π he)]
  rfl

private theorem mask_iff (d : Fin 6) : d ∈ mask ↔ d ≠ 0 ∧ d ≠ 1 := by
  fin_cases d <;> decide

theorem sites_card (w : ℕ → Fin 6) : (Release.sites 545 w mask).card = remaining w 0 1 := by
  simp only [Release.sites, remaining]
  congr 1
  exact filter_congr fun i _ => mask_iff (w i)

private theorem contain (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k) :
    (∀ i ∈ Icc 1 545, w i = 0 → i ∈ (left k).toFinset) ∧
    (∀ i ∈ Icc 1 545, w i = 1 → i ∈ right.toFinset) := by
  constructor
  · intro i hi he
    have hh := hull_mem hw hp hi he
    rw [h0] at hh
    have hn : i ∉ omitted k := fun hm => hk i hm he
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hh, by simpa using hn⟩)
  · intro i hi he
    have hh := hull_mem hw hp hi he
    rw [h1] at hh
    exact List.mem_toFinset.mpr hh

theorem feasible (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k) :
    Release.Feasible 545 w mask (transfer w k) := by
  obtain ⟨ha, hb⟩ := contain hw hp h0 h1 hk
  exact Release.feasible_of_two_sets hw ha hb (check_sound (check_left k)) (check_sound check_right)

private theorem frozen_subset (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k)
    {i : ℕ} (hi : i ∈ Icc 1 545) (hn : w i ∉ mask) : i ∈ cover k := by
  obtain ⟨ha, hb⟩ := contain hw hp h0 h1 hk
  by_cases he : w i = 0
  · exact mem_union_left _ (ha i hi he)
  · have he' : w i = 1 := by
      by_contra h'
      exact hn ((mask_iff _).2 ⟨he, h'⟩)
    exact mem_union_right _ (hb i hi he')

private theorem full_union (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k) :
    Release.sites 545 w mask ∪ cover k = Icc 1 545 := by
  apply Subset.antisymm (union_subset (filter_subset _ _) (cover_subset k))
  intro i hi
  by_cases hm : w i ∈ mask
  · exact mem_union_left _ (mem_filter.mpr ⟨hi, hm⟩)
  · exact mem_union_right _ (frozen_subset hw hp h0 h1 hk hi hm)

theorem transfer_card (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k) :
    545 + (transfer w k).card = remaining w 0 1 + (cover k).card := by
  have hc := card_union_add_card_inter (Release.sites 545 w mask) (cover k)
  rw [full_union hw hp h0 h1 hk, Nat.card_Icc, sites_card] at hc
  exact hc

private theorem diff_eq (s t : Finset ℕ) : s \ (s ∩ t) = (s ∪ t) \ t := by
  ext i
  simp only [mem_sdiff, mem_inter, mem_union]
  tauto

theorem rest_eq (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k) :
    Release.rest 545 w mask (transfer w k) = domain k := by
  apply congrArg (insert (546 : ℕ) : Finset ℕ → Finset ℕ)
  unfold transfer
  rw [diff_eq, full_union hw hp h0 h1 hk]

private theorem omitted_range (k : Fin 6) (i : ℕ) (hi : i ∈ omitted k) : i ∈ Icc 1 545 := by
  rw [mem_Icc]
  fin_cases k <;> simp [omitted] at hi <;> omega

/-- Any feasible transfer extends to one of six transfers determined by the pins.
No population or crossing counts are needed here. -/
theorem extend (hp : Completes cores[3]! (π ∘ w)) (h0 : π 0 = 2) (h1 : π 1 = 0)
    (hd : Release.Feasible 545 w mask D) : ∃ k, Admissible w k ∧ D ⊆ transfer w k := by
  obtain ⟨f, hf, hc, moved, keep⟩ := completes_of_feasible π core_mem hp hd
  obtain ⟨k, hk⟩ := avoid_omit hf hc h0
  have ha : Admissible w k := by
    intro i hi he
    have hh := omitted_range k i hi
    have hn : i ∉ D := fun h => ((mask_iff _).mp (mem_filter.mp (hd.1 h)).2).1 he
    exact hk i hi ((keep i hh hn).trans he)
  refine ⟨k, ha, fun i hi => mem_inter.mpr ⟨hd.1 hi, ?_⟩⟩
  exact frozen_subset hf hc h0 h1 hk (mem_filter.mp (hd.1 hi)).1 (moved i hi)

theorem maximal_eq (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hd : Release.MaximalTransfer 545 w mask D) :
    ∃ k, Admissible w k ∧ D = transfer w k := by
  obtain ⟨k, hk, hs⟩ := extend hp h0 h1 hd.1
  exact ⟨k, hk, Subset.antisymm hs (hd.2 _ (feasible hw hp h0 h1 hk) hs)⟩

private theorem residual_iff (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (hk : Admissible w k) (j : Fin 6) :
    Release.Residual 545 w mask (transfer w k) j ↔ problem k j := by
  unfold Release.Residual
  rw [rest_eq hw hp h0 h1 hk]
  rfl

/-- A repair with any endpoint colour exists exactly when an admissible
domain has a four-colouring with a chosen released colour at site 546. -/
theorem repair_iff_six (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) {j : Fin 6} (hj : j ∈ mask) :
    (∃ d, Release.Repair 545 w mask d) ↔ ∃ k, Admissible w k ∧ problem k j := by
  constructor
  · intro h
    obtain ⟨E, hm, _, hr⟩ := (tracked_repair_iff_maximal π core_mem hp hw hj).mp h
    obtain ⟨k, hk, rfl⟩ := maximal_eq hw hp h0 h1 hm
    exact ⟨k, hk, (residual_iff hw hp h0 h1 hk j).mp hr⟩
  · rintro ⟨k, hk, hr⟩
    exact ⟨j, (feasible hw hp h0 h1 hk).repair ((residual_iff hw hp h0 h1 hk j).mpr hr)⟩

/-! ### The threshold for a single maximal transfer -/

/-- At least `remaining w 0 1 - 360` sites can be transferred simultaneously. -/
theorem many_transfers (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) :
    ∃ D, Release.Feasible 545 w mask D ∧ remaining w 0 1 ≤ D.card + 360 := by
  obtain ⟨k, hk⟩ := avoid_omit hw hp h0
  refine ⟨transfer w k, feasible hw hp h0 h1 hk, ?_⟩
  have hc := transfer_card hw hp h0 h1 hk
  have := (cover_sizes k).1
  omega

/-- The count of distinct candidate sites suffices, even when one site
has two possible destinations. At the threshold there is a single
maximal transfer and it leaves one of the first three domains. -/
theorem saturated (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0)
    (ht : (Release.candidates 545 w mask).card + 360 ≤ remaining w 0 1) :
    ∃ k : Fin 6, k.val < 3 ∧ Admissible w k ∧
      transfer w k = Release.candidates 545 w mask ∧
      (Release.candidates 545 w mask).card + 360 = remaining w 0 1 := by
  obtain ⟨k, hk⟩ := avoid_omit hw hp h0
  have hs := (feasible hw hp h0 h1 hk).subset_candidates hw
  have hle := card_le_card hs
  have hc := transfer_card hw hp h0 h1 hk
  obtain ⟨hl, he⟩ := cover_sizes k
  exact ⟨k, he.mp (by omega), hk, eq_of_subset_of_card_le hs (by omega), by omega⟩

theorem repair_iff_one (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0)
    (ht : (Release.candidates 545 w mask).card + 360 ≤ remaining w 0 1) :
    ∃ k : Fin 6, k.val < 3 ∧ (domain k).card = 361 ∧
      ∀ j ∈ mask, ((∃ d, Release.Repair 545 w mask d) ↔ problem k j) := by
  obtain ⟨k, hlt, hk, he, _⟩ := saturated hw hp h0 h1 ht
  have hf := feasible hw hp h0 h1 hk
  refine ⟨k, hlt, domain_card hlt, fun j hj => ?_⟩
  rw [← residual_iff hw hp h0 h1 hk j]
  constructor
  · intro h
    obtain ⟨E, hm, _, hr⟩ := (tracked_repair_iff_maximal π core_mem hp hw hj).mp h
    exact hr.mono (he.symm ▸ hm.1.subset_candidates hw)
  · exact fun hr => ⟨j, hf.repair hr⟩

section Counts

-- Do not unfold the full product of old sites and colours.
attribute [local irreducible] Release.changes

/-- Under the five counts and the two alignment observations, an upper
bound of 15 directed crossings forces exactly 15 distinct sites.
They can all be transferred simultaneously. -/
theorem of_counts {K : List ℕ} (π : Equiv.Perm (Fin 6))
    (hk : K ∈ cores) (hp : Completes K (π ∘ w)) (hw : SchurColoring 545 w)
    (hc : FiveCounts w) (h5 : (395, 5) ∈ Release.crossing 545 w {0, 1, 3, 4})
    (h7 : 7 ≤ ((Release.crossing 545 w mask).filter fun p => p.2 = 1).card)
    (ht : (Release.crossing 545 w mask).card ≤ 15) :
    (Release.crossing 545 w mask).card = 15 ∧
    (Release.candidates 545 w mask).card = 15 ∧
    Release.Feasible 545 w mask (Release.candidates 545 w mask) ∧
    ∃ k : Fin 6, k.val < 3 ∧ (domain k).card = 361 ∧
      ∀ j ∈ mask, ((∃ d, Release.Repair 545 w mask d) ↔ problem k j) := by
  obtain ⟨rfl, _, he⟩ := alignment_of_five_counts_and_crossings π hk hp hw hc h5 h7
  have h0 : π 0 = 2 := he 0
  have h1 : π 1 = 0 := he 1
  have hl : (Release.candidates 545 w mask).card ≤ (Release.crossing 545 w mask).card := by
    rw [← Release.image_crossing]
    exact card_image_le
  have hb : (Release.candidates 545 w mask).card + 360 ≤ remaining w 0 1 := by
    rw [hc.1]
    omega
  obtain ⟨k, _, ha, heq, hcand⟩ := saturated hw hp h0 h1 hb
  rw [hc.1] at hcand
  exact ⟨by omega, by omega, heq ▸ feasible hw hp h0 h1 ha, repair_iff_one hw hp h0 h1 hb⟩

end Counts

/-! ### Three chains of transfer sets -/

private def chain : Fin 6 → Fin 3 := ![0, 1, 2, 1, 1, 2]

private def top : Fin 3 → Fin 6 := ![0, 3, 5]

private def inside (k l : Fin 6) : Bool :=
  let b := bits (left l) ||| bits right
  (left k).all fun i => b.testBit i

private theorem inside_sound {k l : Fin 6} (h : inside k l = true) : cover k ⊆ cover l := by
  intro i hi
  rcases mem_union.mp hi with hm | hm
  · have he := List.all_eq_true.mp h i (List.mem_toFinset.mp hm)
    simpa only [cover, mem_union, List.mem_toFinset, Nat.testBit_or, Bool.or_eq_true,
      mem_bits] using he
  · exact mem_union_right _ hm

section
set_option maxRecDepth 8192

private theorem checked_chains : ∀ i j, chain i = chain j →
    (inside i j || inside j i) = true := by decide +kernel

private theorem checked_top : ∀ i, inside i (top (chain i)) = true := by decide +kernel

end

private theorem cover_comparable (i j : Fin 6) (h : chain i = chain j) :
    cover i ⊆ cover j ∨ cover j ⊆ cover i := by
  have hcheck := checked_chains i j h
  rw [Bool.or_eq_true] at hcheck
  exact hcheck.imp inside_sound inside_sound

theorem problem_of_subset {l : Fin 6} {j : Fin 6} (hs : cover k ⊆ cover l)
    (h : problem k j) : problem l j := by
  have hr : domain l ⊆ domain k :=
    insert_subset_insert 546 (sdiff_subset_sdiff (Subset.refl _) hs)
  obtain ⟨g, hg, hm, he⟩ := h
  exact ⟨g, hg.mono hr, fun i hi => hm i (hr hi), he⟩

/-- These three fixed domains suffice to exclude repairs of all aligned
pattern-4 completions, without any counts. -/
theorem three_of_repair (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) {j : Fin 6} (hj : j ∈ mask)
    (hr : ∃ d, Release.Repair 545 w mask d) : problem 0 j ∨ problem 3 j ∨ problem 5 j := by
  obtain ⟨k, _, h⟩ := (repair_iff_six hw hp h0 h1 hj).mp hr
  have ht : ∃ t, problem (top t) j :=
    ⟨chain k, problem_of_subset (inside_sound (checked_top k)) h⟩
  obtain ⟨t, ht⟩ := ht
  fin_cases t
  · exact .inl ht
  · exact .inr (.inl ht)
  · exact .inr (.inr ht)

private theorem at_most_three {C : Fin 6 → Finset ℕ} {f : Fin 6 → Fin 3}
    (chains : ∀ i j, f i = f j → C i ⊆ C j ∨ C j ⊆ C i)
    (s : Finset (Finset ℕ)) (enum : ∀ D ∈ s, ∃ i, D = C i)
    (maxi : ∀ D ∈ s, ∀ E ∈ s, D ⊆ E → D = E) : s.card ≤ 3 := by
  let index (D : s) := Classical.choose (enum D D.property)
  have hindex (D : s) : (D : Finset ℕ) = C (index D) :=
    Classical.choose_spec (enum D D.property)
  have hinj : Function.Injective (fun D : s => f (index D)) := by
    intro D E he
    have hcomp : (D : Finset ℕ) ⊆ E ∨ (E : Finset ℕ) ⊆ D := by
      rw [hindex D, hindex E]
      exact chains _ _ he
    apply Subtype.ext
    rcases hcomp with hDE | hED
    · exact maxi D D.property E E.property hDE
    · exact (maxi E E.property D D.property hED).symm
  simpa using Fintype.card_le_of_injective _ hinj

/-- For one source there are at most three maximal sets of sites.
Different assignments of frozen colours on one set count only once. -/
theorem maximal_card_le_three (hw : SchurColoring 545 w) (hp : Completes cores[3]! (π ∘ w))
    (h0 : π 0 = 2) (h1 : π 1 = 0) (s : Finset (Finset ℕ))
    (hs : ∀ D ∈ s, Release.MaximalTransfer 545 w mask D) : s.card ≤ 3 := by
  apply at_most_three (C := transfer w) (f := chain) _ s
  · intro D hD
    obtain ⟨k, _, he⟩ := maximal_eq hw hp h0 h1 (hs D hD)
    exact ⟨k, he⟩
  · intro D hD E hE hsub
    exact Subset.antisymm hsub ((hs D hD).2 E (hs E hE).1 hsub)
  · intro i j h
    exact (cover_comparable i j h).imp inter_subset_inter_left inter_subset_inter_left

/-! ### Attainment of the three inclusion-maximal covers -/

private theorem inside_complete {i j : Fin 6} (h : cover i ⊆ cover j) :
    inside i j = true := by
  apply List.all_eq_true.mpr
  intro x hx
  have ht := h (mem_union_left _ (List.mem_toFinset.mpr hx))
  simpa only [Nat.testBit_or, Bool.or_eq_true, mem_bits, cover, mem_union,
    List.mem_toFinset] using ht

set_option maxRecDepth 8192 in
private theorem checked_maxima : ∀ t i, inside (top t) i = true → i = top t := by
  decide +kernel

private theorem cover_mono {l : Fin 6} (hw : SchurColoring 545 w)
    (hp : Completes cores[3]! (π ∘ w)) (h0 : π 0 = 2) (h1 : π 1 = 0)
    (hl : Admissible w l) (hs : transfer w k ⊆ transfer w l) : cover k ⊆ cover l := by
  intro i hi
  have hb := cover_subset k hi
  by_cases hm : w i ∈ mask
  · exact (mem_inter.mp (hs (mem_inter.mpr ⟨mem_filter.mpr ⟨hb, hm⟩, hi⟩))).2
  · exact frozen_subset hw hp h0 h1 hl hb hm

private theorem maximal_top (hw : SchurColoring 545 w)
    (hp : Completes cores[3]! (π ∘ w)) (h0 : π 0 = 2) (h1 : π 1 = 0)
    (t : Fin 3) (ha : Admissible w (top t)) :
    Release.MaximalTransfer 545 w mask (transfer w (top t)) := by
  refine ⟨feasible hw hp h0 h1 ha, fun E hE hs => ?_⟩
  obtain ⟨i, hi, hle⟩ := extend hp h0 h1 hE
  have hc := cover_mono hw hp h0 h1 hi (Subset.trans hs hle)
  rwa [← checked_maxima t i (inside_complete hc)]

/-- All three inclusion-maximal covers can be admissible for one source.
Then the bound of three is attained. -/
theorem three_maximal (hw : SchurColoring 545 w)
    (hp : Completes cores[3]! (π ∘ w)) (h0 : π 0 = 2) (h1 : π 1 = 0)
    (ha : Admissible w 0) (hb : Admissible w 3) (hc : Admissible w 5) :
    ∃ s : Finset (Finset ℕ), s.card = 3 ∧ ∀ D ∈ s, Release.MaximalTransfer 545 w mask D := by
  have hall (t : Fin 3) : Admissible w (top t) := by
    fin_cases t
    · exact ha
    · exact hb
    · exact hc
  have inj : Function.Injective (fun t => transfer w (top t)) := by
    intro i j he
    have hs : transfer w (top i) ⊆ transfer w (top j) := by
      rw [show transfer w (top i) = transfer w (top j) from he]
    have ht := checked_maxima i (top j) (inside_complete (cover_mono hw hp h0 h1 (hall j) hs))
    have hinj : ∀ i j, top i = top j → i = j := by decide
    exact hinj i j ht.symm
  refine ⟨univ.image (fun t => transfer w (top t)), ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · intro D hD
    obtain ⟨t, _, rfl⟩ := mem_image.mp hD
    exact maximal_top hw hp h0 h1 t (hall t)

end ClassicalSchur.Locked545.Release2345
