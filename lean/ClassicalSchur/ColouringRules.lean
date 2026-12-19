/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Midpoint
import ClassicalSchur.IntervalAbsorption
import ClassicalSchur.Lift

/-!
# Rules for Schur colourings of `[1, N]`

Operations on a Schur colouring `c` of `[1, N]` (`SchurColoring`):

* restriction to `[1, N']` for `N' ≤ N` (`SchurColoring.mono`);
* dilation: `x ↦ c (t x)` colours `[1, ⌊N / t⌋]` (`SchurColoring.dilate`);
* renaming of the colours (`SchurColoring.comp_perm`);
* `c d ≠ c (2d)` (`SchurColoring.ne_two_mul`), and the five-term rule: one of
  the five points `t, t + d, …, t + 4d` has a colour other than `c d` and
  `c (2d)` (`SchurColoring.five_term`).

The blockers of `M` in colour `i` are the points `a ∈ [1, ⌊M/2⌋]` with
`c a = c (M − a) = i` (`blockerCount`). Let `c` be a Schur colouring of
`[1, M − 1]` and put colour `i` on `M`. If `c` has no blocker of `M` in colour
`i`, the result is a Schur colouring of `[1, M]`; if `c` has a blocker, it is
not one (`schurColoring_update_iff`). The number of blockers is the least
number of points to delete from the colour class `i` so that the class with
`M` added is sumfree (`absorptionCost_colourClass`). This is the case
`L = U = M` of interval absorption (`absorptionCost_singleton`).

Source: the consolidated S(6) research results of 2026-10-06,
claims A-1 (ii), A-19, A-98, A-100, B-75, E-9, E-36, F-14 and T-20.

Theory completions (claims T-53 (b), T-91, T-94, T-95, T-99, T-102 and
T-111 of the catalogue): a Schur colouring of `[1, M]` differs from any
colouring `c` at no fewer points of `[1, M − 1]` than the number of
blockers of `M` in its colour of `M` (`blockerCount_le_card_ne`, T-102).
Modular, palindromic and fully palindromic colourings (`ModSchurColoring`,
`Palindromic`, `FullyPalindromic`) and the numbers `S(k)`, `Smod(k)`,
`Spd(k)` (`schurNumber`, `schurModNumber`, `schurPalNumber`):
`Smod(k) ≤ S(k)` (T-91), `Spd(k) ≤ Smod(k)` (T-94), no fully palindromic
Schur colouring of `[1, N]` when `3 ∣ N + 1` (T-95), full palindromy at
`N = 160` gives a modular colouring (T-111), multiplication by a unit keeps
a modular colouring and the orbit bounds `φ(n)` and `φ(n)/2` (T-99), and
`L(n) ≥ Smod(n − 1) + 1` (T-53 (b)). These results exclude no case of the
537 question.

Claims G-34 and G-50 of topic G of the catalogue (closure plan §11.3, rows 9
and 12): let `a`, `b`, `a + b` be nonzero residues mod `m ≥ 3` with
`c a = c b = c (a + b)` and `c (−a) = c (−b) = c (−(a + b))`; then no unit
multiple `x ↦ c (u x)` is a Schur colouring of `[1, m − 1]`
(`not_schurColoring_mul_unit`, G-34). For two colourings `c` and `c'`, with
no Schur hypothesis, the blockers of `M` in one colour grow by at most the
number of changed points of `[1, M − 1]` (`blockerCount_le_add_card_ne`),
and the total number of blockers grows by at most the number of
`a ∈ [1, ⌊M/2⌋]` with `c a ≠ c (M − a)` and `a` or `M − a` changed
(`sum_blockerCount_le_add_card`, G-50). These results also exclude no case
of the 537 question.
-/

namespace ClassicalSchur

open Finset

variable {n N : ℕ} {c : ℕ → Fin n}

/-! ### Restriction, dilation, renaming -/

/-- A Schur colouring of `[1, N]` is a Schur colouring of `[1, N']` for
`N' ≤ N`. -/
theorem SchurColoring.mono {N' : ℕ} (hN : N' ≤ N) (hc : SchurColoring N c) :
    SchurColoring N' c :=
  fun x y hx hy hxy => hc x y hx hy (hxy.trans hN)

/-- Dilation: if `c` is a Schur colouring of `[1, N]` and `t ≥ 1`, then
`x ↦ c (t x)` is a Schur colouring of `[1, ⌊N / t⌋]`. -/
theorem SchurColoring.dilate {t : ℕ} (ht : 0 < t) (hc : SchurColoring N c) :
    SchurColoring (N / t) (fun x => c (t * x)) := by
  intro x y hx hy hxy hcol
  have hle : t * x + t * y ≤ N := by
    rw [← mul_add, mul_comm]
    exact (Nat.le_div_iff_mul_le ht).mp hxy
  show c (t * (x + y)) ≠ c (t * x)
  rw [mul_add]
  exact hc (t * x) (t * y) (Nat.mul_pos ht hx) (Nat.mul_pos ht hy) hle hcol

/-- A renaming of the colours of a Schur colouring is a Schur colouring. -/
theorem SchurColoring.comp_perm (hc : SchurColoring N c) (π : Equiv.Perm (Fin n)) :
    SchurColoring N (π ∘ c) :=
  fun x y hx hy hxy hcol h => hc x y hx hy hxy (π.injective hcol) (π.injective h)

/-! ### Two local rules -/

/-- `c d ≠ c (2d)` for `d ≥ 1` and `2d ≤ N` (the triple `d + d = 2d`). -/
theorem SchurColoring.ne_two_mul (hc : SchurColoring N c) {d : ℕ} (hd : 0 < d)
    (hdN : 2 * d ≤ N) : c d ≠ c (2 * d) := by
  intro h
  exact hc d d hd hd (by omega) rfl (by rw [← two_mul]; exact h.symm)

/-- The five-term rule: for `d, t ≥ 1` with `t + 4d ≤ N`, one of the five
points `t + r d` (`r ≤ 4`) has a colour other than `c d` and `c (2d)`. Two
points at distance `d` do not both have the colour of `d`, and two points at
distance `2d` do not both have the colour of `2d`; no word of length five in
two letters avoids both patterns. -/
theorem SchurColoring.five_term (hc : SchurColoring N c) {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (hN : t + 4 * d ≤ N) :
    ∃ r ≤ 4, c (t + r * d) ≠ c d ∧ c (t + r * d) ≠ c (2 * d) := by
  have stepD : ∀ x z, 0 < x → x + d = z → z ≤ N → c x = c d → c z ≠ c d := by
    rintro x z hx rfl hz hcx h
    exact hc x d hx hd hz hcx (h.trans hcx.symm)
  have stepD2 : ∀ x z, 0 < x → x + 2 * d = z → z ≤ N → c x = c (2 * d) →
      c z ≠ c (2 * d) := by
    rintro x z hx rfl hz hcx h
    exact hc x (2 * d) hx (by omega) hz hcx (h.trans hcx.symm)
  by_contra hcon
  -- Each point has the colour of `d` or the colour of `2d`.
  have H : ∀ r ≤ 4, c (t + r * d) ≠ c d → c (t + r * d) = c (2 * d) := fun r hr h1 =>
    Classical.byContradiction fun h2 => hcon ⟨r, hr, h1, h2⟩
  have h0 := H 0 (by norm_num)
  have h1 := H 1 (by norm_num)
  have h2 := H 2 (by norm_num)
  have h3 := H 3 (by norm_num)
  have h4 := H 4 (by norm_num)
  simp only [zero_mul, add_zero, one_mul] at h0 h1
  have a0 := stepD t (t + d) ht rfl (by omega)
  have a1 := stepD (t + d) (t + 2 * d) (by omega) (by ring) (by omega)
  have a2 := stepD (t + 2 * d) (t + 3 * d) (by omega) (by ring) (by omega)
  have a3 := stepD (t + 3 * d) (t + 4 * d) (by omega) (by ring) (by omega)
  have b0 := stepD2 t (t + 2 * d) ht rfl (by omega)
  have b1 := stepD2 (t + d) (t + 3 * d) (by omega) (by ring) (by omega)
  have b2 := stepD2 (t + 2 * d) (t + 4 * d) (by omega) (by ring) (by omega)
  by_cases e0 : c t = c d
  · have n3 := b1 (h1 (a0 e0))
    by_cases e2 : c (t + 2 * d) = c d
    · exact n3 (h3 (a2 e2))
    · have p3 : c (t + 3 * d) = c d := by
        by_contra h
        exact n3 (h3 h)
      exact b2 (h2 e2) (h4 (a3 p3))
  · have n2 := b0 (h0 e0)
    have p2 : c (t + 2 * d) = c d := by
      by_contra h
      exact n2 (h2 h)
    by_cases e1 : c (t + d) = c d
    · exact a1 e1 p2
    · exact b1 (h1 e1) (h3 (a2 p2))

/-! ### Blockers and the extension by one point -/

/-- The number of blockers of `M` in colour `i`: the points `a ∈ [1, ⌊M/2⌋]`
with `c a = c (M − a) = i`. For even `M` the point `a = M/2` counts once. For
`M = 537` this is the number `B_i(537)` of the S(6) results record. -/
def blockerCount (c : ℕ → Fin n) (M : ℕ) (i : Fin n) : ℕ :=
  ((Icc 1 (M / 2)).filter fun a => c a = i ∧ c (M - a) = i).card

/-- Extension by one point: let `c` be a Schur colouring of `[1, M − 1]` and
put colour `i` on `M`. The result is a Schur colouring of `[1, M]` if `c` has
no blocker of `M` in colour `i`, and is not one if `c` has a blocker. -/
theorem schurColoring_update_iff {M : ℕ} (hc : SchurColoring (M - 1) c) (i : Fin n) :
    SchurColoring M (Function.update c M i) ↔ blockerCount c M i = 0 := by
  have hupd : ∀ x, x < M → Function.update c M i x = c x := fun x hx =>
    Function.update_of_ne (show x ≠ M by omega) i c
  have hM : Function.update c M i M = i := Function.update_self M i c
  rw [blockerCount, card_eq_zero, filter_eq_empty_iff]
  constructor
  · rintro h a ha ⟨hai, hMai⟩
    rw [mem_Icc] at ha
    have hlt : a < M := by omega
    have hlt' : M - a < M := by omega
    refine h a (M - a) (by omega) (by omega) (by omega) ?_ ?_
    · rw [hupd a hlt, hupd (M - a) hlt', hai, hMai]
    · rw [show a + (M - a) = M by omega, hM, hupd a hlt, hai]
  · intro h x y hx hy hxy hcol
    rw [hupd x (by omega), hupd y (by omega)] at hcol
    rcases Nat.lt_or_ge (x + y) M with hlt | hge
    · rw [hupd (x + y) hlt, hupd x (by omega)]
      exact hc x y hx hy (by omega) hcol
    · rw [show x + y = M by omega, hM, hupd x (by omega)]
      intro hxi
      rcases le_total x y with hle | hle
      · refine h (mem_Icc.mpr ⟨hx, by omega⟩) ⟨hxi.symm, ?_⟩
        rw [show M - x = y by omega]
        exact hcol.symm.trans hxi.symm
      · refine h (mem_Icc.mpr ⟨hy, by omega⟩) ⟨hcol.symm.trans hxi.symm, ?_⟩
        rw [show M - y = x by omega]
        exact hxi.symm

/-! ### Blockers as a deletion cost -/

/-- Interval absorption for the one-point interval `[M, M]`: for a sumfree set
`A` of naturals below `M`, the least number of deletions from `A` that make
`(A \ D) ∪ {M}` sumfree is the number of `a ∈ A` with `2a = M` plus the
number of `a ∈ A` with `2a < M` and `M − a ∈ A`. The residual graph is a
matching, so its matching number is its number of edges. (This is for
`M ≥ 1`. For `M = 0` the set `A` is empty, no deletion makes `{0}` sumfree,
and both sides are `0`: `absorptionCost` takes the value `sInf ∅ = 0`.) -/
theorem absorptionCost_singleton {A : Finset ℕ} {M : ℕ} (hA : SumFree (A : Set ℕ))
    (hAM : ∀ a ∈ A, a < M) :
    absorptionCost A M M =
      (A.filter (2 * · = M)).card + (A.filter fun a => 2 * a < M ∧ M - a ∈ A).card := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hA0 : A = ∅ := eq_empty_of_forall_notMem fun a ha => Nat.not_lt_zero a (hAM a ha)
    subst hA0
    simp only [filter_empty, card_empty, add_zero]
    unfold absorptionCost
    apply Nat.sInf_eq_zero.mpr
    right
    apply Set.eq_empty_of_forall_notMem
    rintro k ⟨D, -, hS, -⟩
    exact hS 0 (Or.inr ⟨le_rfl, le_rfl⟩) 0 (Or.inr ⟨le_rfl, le_rfl⟩) (Or.inr ⟨le_rfl, le_rfl⟩)
  have hF : absorptionForced A M M = A.filter (2 * · = M) := by
    unfold absorptionForced
    refine filter_congr fun a ha => ?_
    have := pos_of_mem_of_sumFree hA (mem_coe.mpr ha)
    constructor <;> intro h <;> omega
  set C := A.filter fun a => 2 * a < M ∧ M - a ∈ A with hCdef
  have hcov : (absorptionGraph A M M).IsVertexCover (C : Set ℕ) := by
    intro a b hab
    obtain ⟨hne, ha, hb, h1, h2⟩ := absorptionGraph_adj.mp hab
    have haA := (mem_sdiff.mp ha).1
    have hbA := (mem_sdiff.mp hb).1
    rcases Nat.lt_or_ge (2 * a) M with h | h
    · left
      refine mem_coe.mpr (mem_filter.mpr ⟨haA, h, ?_⟩)
      rwa [show M - a = b by omega]
    · right
      refine mem_coe.mpr (mem_filter.mpr ⟨hbA, by omega, ?_⟩)
      rwa [show M - b = a by omega]
  let e : ℕ ↪ ℕ × ℕ := ⟨fun a => (a, M - a), fun a b h => congrArg Prod.fst h⟩
  have hmem : ∀ p ∈ C.map e, ∃ a ∈ A, 2 * a < M ∧ M - a ∈ A ∧ p = (a, M - a) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hp
    obtain ⟨haA, h2a, hMa⟩ := mem_filter.mp ha
    exact ⟨a, haA, h2a, hMa, rfl⟩
  have hP : ∀ p ∈ C.map e, (absorptionGraph A M M).Adj p.1 p.2 := by
    intro p hp
    obtain ⟨a, haA, h2a, hMa, rfl⟩ := hmem p hp
    rw [absorptionGraph_adj, hF]
    refine ⟨by omega, mem_sdiff.mpr ⟨haA, fun h => ?_⟩, mem_sdiff.mpr ⟨hMa, fun h => ?_⟩,
      by omega, by omega⟩
    · have := (mem_filter.mp h).2
      omega
    · have := (mem_filter.mp h).2
      omega
  have hle : C.card ≤ matchingNumber (absorptionGraph A M M) := by
    have h := card_le_matchingNumber hcov (C.map e) hP (X := {a | 2 * a < M})
      (Y := {a | M < 2 * a})
      (Set.disjoint_left.mpr fun a h1 h2 => by
        simp only [Set.mem_ofPred_eq] at h1 h2
        omega)
      (fun p hp => by
        obtain ⟨a, -, h2a, -, rfl⟩ := hmem p hp
        exact h2a)
      (fun p hp => by
        obtain ⟨a, -, h2a, -, rfl⟩ := hmem p hp
        show M < 2 * (M - a)
        omega)
      (fun p hp q hq h => by
        obtain ⟨a, -, -, -, rfl⟩ := hmem p hp
        obtain ⟨b, -, -, -, rfl⟩ := hmem q hq
        obtain rfl : a = b := h
        rfl)
      (fun p hp q hq h => by
        obtain ⟨a, -, ha, -, rfl⟩ := hmem p hp
        obtain ⟨b, -, hb, -, rfl⟩ := hmem q hq
        obtain rfl : a = b := by
          have : M - a = M - b := h
          omega
        rfl)
    rwa [card_map] at h
  rw [absorptionCost_eq hA hAM (by omega), hF]
  exact congrArg _ (le_antisymm (matchingNumber_le_card_of_isVertexCover hcov) hle)

/-- For a Schur colouring `c` of `[1, M − 1]`, the least number of points to
delete from the colour class `i` of `c` on `[1, M − 1]` so that the rest of
the class with `M` added is sumfree is the number of blockers of `M` in
colour `i`. (For `M = 0` both sides are `0`; see `absorptionCost_singleton`.) -/
theorem absorptionCost_colourClass {M : ℕ} (hc : SchurColoring (M - 1) c) (i : Fin n) :
    absorptionCost ((Icc 1 (M - 1)).filter (c · = i)) M M = blockerCount c M i := by
  set A := (Icc 1 (M - 1)).filter (c · = i) with hAdef
  have hA : SumFree (A : Set ℕ) := by
    intro x hx y hy hxy
    rw [mem_coe, hAdef, mem_filter, mem_Icc] at hx hy hxy
    exact hc x y (by omega) (by omega) hxy.1.2 (hx.2.trans hy.2.symm) (hxy.2.trans hx.2.symm)
  have hAM : ∀ a ∈ A, a < M := fun a ha => by
    rw [hAdef, mem_filter, mem_Icc] at ha
    omega
  rw [absorptionCost_singleton hA hAM, blockerCount,
    ← card_filter_add_card_filter_not
      (s := (Icc 1 (M / 2)).filter fun a => c a = i ∧ c (M - a) = i) (fun a => 2 * a = M)]
  congr 1
  · congr 1
    ext a
    simp only [hAdef, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4⟩
      refine ⟨⟨⟨h1, by omega⟩, h3, ?_⟩, h4⟩
      rwa [show M - a = a by omega]
    · rintro ⟨⟨⟨h1, -⟩, h3, -⟩, h4⟩
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · congr 1
    ext a
    simp only [hAdef, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, -⟩, h3⟩, h4, -, h7⟩
      exact ⟨⟨⟨h1, by omega⟩, h3, h7⟩, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h7⟩, h4⟩
      exact ⟨⟨⟨h1, by omega⟩, h3⟩, by omega, ⟨by omega, by omega⟩, h7⟩

/-! ### T-102: the distance to a colouring that colours `M` -/

/-- **T-102**, local form. If `c'` has no blocker of `M` in its own colour
`c' M`, then `c'` differs from `c` at no fewer points of `[1, M − 1]` coloured
`c' M` by `c` than the number of blockers of `M` in colour `c' M` for `c`. -/
theorem blockerCount_le_card_ne_local {n M : ℕ} (c c' : ℕ → Fin n)
    (hc' : ∀ a, 1 ≤ a → a ≤ M / 2 → ¬ (c' a = c' M ∧ c' (M - a) = c' M)) :
    blockerCount c M (c' M) ≤
      ((Icc 1 (M - 1)).filter fun x => c x = c' M ∧ c' x ≠ c x).card := by
  classical
  unfold blockerCount
  refine card_le_card_of_injOn (fun a => if c' a ≠ c a then a else M - a) ?_ ?_
  · intro a ha
    rw [mem_coe, mem_filter, mem_Icc] at ha
    obtain ⟨⟨ha1, ha2⟩, hca, hcMa⟩ := ha
    rw [mem_coe, mem_filter, mem_Icc]
    dsimp only
    by_cases h : c' a ≠ c a
    · rw [ite_eq_left h]
      exact ⟨⟨ha1, by omega⟩, hca, h⟩
    · rw [ite_eq_right h]
      push Not at h
      refine ⟨⟨by omega, by omega⟩, hcMa, fun hMa => ?_⟩
      exact hc' a ha1 ha2 ⟨h.trans hca, hMa.trans hcMa⟩
  · intro a ha b hb hab
    rw [mem_coe, mem_filter, mem_Icc] at ha hb
    simp only at hab
    split_ifs at hab <;> omega

/-- **T-102.** If `c'` is a Schur colouring of `[1, M]`, then `c'` differs
from any colouring `c` at no fewer points of `[1, M − 1]` than the number of
blockers of `M` in the colour `c' M` (the blocked pairs are disjoint, and
each needs a changed point). -/
theorem blockerCount_le_card_ne {n M : ℕ} (c : ℕ → Fin n) {c' : ℕ → Fin n}
    (hc' : SchurColoring M c') :
    blockerCount c M (c' M) ≤ ((Icc 1 (M - 1)).filter fun x => c' x ≠ c x).card := by
  refine (blockerCount_le_card_ne_local c c' ?_).trans
    (card_le_card fun x hx => by
      rw [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩)
  rintro a ha1 ha2 ⟨h1, h2⟩
  exact hc' a (M - a) (by omega) (by omega) (by omega) (h1.trans h2.symm)
    (by rw [show a + (M - a) = M by omega, h1])

/-- **T-102** for a partial colouring `K`. If `v` is a Schur colouring of
`[1, M]`, the pairs `{a, M − a}` that `K` colours `v M` at both ends number
at most the sites of `[1, M − 1]` that `K` colours `v M` and `v` colours
otherwise. -/
theorem fixed_pairs_le_fixed_changes {n M : ℕ} (K : ℕ → Option (Fin n)) {v : ℕ → Fin n}
    (hv : SchurColoring M v) :
    ((Icc 1 (M / 2)).filter fun a => K a = some (v M) ∧ K (M - a) = some (v M)).card ≤
      ((Icc 1 (M - 1)).filter fun x => K x = some (v M) ∧ some (v x) ≠ K x).card := by
  classical
  let c : ℕ → Fin n := fun x => (K x).getD (v x)
  have h := blockerCount_le_card_ne_local c v (by
    rintro a ha1 ha2 ⟨h1, h2⟩
    exact hv a (M - a) (by omega) (by omega) (by omega) (h1.trans h2.symm)
      (by rw [show a + (M - a) = M by omega, h1]))
  refine le_trans (card_le_card ?_) (h.trans (card_le_card ?_))
  · intro a ha
    rw [mem_filter] at ha ⊢
    refine ⟨ha.1, ?_, ?_⟩
    · simp [c, ha.2.1]
    · simp [c, ha.2.2]
  · intro x hx
    rw [mem_filter] at hx ⊢
    obtain ⟨hx1, hcx, hne⟩ := hx
    refine ⟨hx1, ?_⟩
    cases hK : K x with
    | none => simp [c, hK] at hne
    | some u =>
      simp only [c, hK, Option.getD_some] at hcx hne
      exact ⟨by rw [hcx], fun e => hne (Option.some_injective _ e)⟩

/-- **T-102**, minimum form: at least `min_i B_i(M)` changed points. -/
theorem iInf_blockerCount_le_card_ne {n M : ℕ} (c : ℕ → Fin n) {c' : ℕ → Fin n}
    (hc' : SchurColoring M c') :
    ⨅ i, blockerCount c M i ≤ ((Icc 1 (M - 1)).filter fun x => c' x ≠ c x).card :=
  (ciInf_le (OrderBot.bddBelow _) (c' M)).trans (blockerCount_le_card_ne c hc')

/-! ### G-50: the blockers of two colourings compared -/

/-- **G-50**, one colour: the blockers of `M` in colour `i` for `c'` are at most the
blockers for `c` plus the number of points of `[1, M − 1]` where `c'` and `c` differ. No
Schur hypothesis. -/
theorem blockerCount_le_add_card_ne {n M : ℕ} (c c' : ℕ → Fin n) (i : Fin n) :
    blockerCount c' M i ≤
      blockerCount c M i + ((Icc 1 (M - 1)).filter fun x => c' x ≠ c x).card := by
  classical
  unfold blockerCount
  rw [← card_filter_add_card_filter_not (p := fun a => c' a = c a ∧ c' (M - a) = c (M - a))]
  refine add_le_add (card_le_card fun a ha => ?_) (card_le_card_of_injOn
    (fun a => if c' a ≠ c a then a else M - a) (fun a ha => ?_) fun a ha b hb hab => ?_)
  · rw [mem_filter, mem_filter] at ha
    obtain ⟨⟨ha1, hai, hMai⟩, h1, h2⟩ := ha
    exact mem_filter.mpr ⟨ha1, h1.symm.trans hai, h2.symm.trans hMai⟩
  · rw [mem_coe, mem_filter, mem_filter, mem_Icc] at ha
    obtain ⟨⟨⟨ha1, ha2⟩, -⟩, hne⟩ := ha
    rw [mem_coe, mem_filter, mem_Icc]
    dsimp only
    by_cases h : c' a ≠ c a
    · rw [ite_eq_left h]
      exact ⟨⟨ha1, by omega⟩, h⟩
    · rw [ite_eq_right h]
      push Not at h
      exact ⟨⟨by omega, by omega⟩, fun h' => hne ⟨h, h'⟩⟩
  · rw [mem_coe, mem_filter, mem_filter, mem_Icc] at ha hb
    simp only at hab
    split_ifs at hab <;> omega

/-- The total number of blockers of `M` is the number of `a ∈ [1, ⌊M/2⌋]` with
`c a = c (M − a)`. -/
private theorem sum_blockerCount_eq_card {n M : ℕ} (c : ℕ → Fin n) :
    ∑ i, blockerCount c M i = ((Icc 1 (M / 2)).filter fun a => c a = c (M - a)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := c) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => ?_
  rw [blockerCount, filter_filter]
  refine congrArg card (filter_congr fun a _ => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h2.symm, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h1.symm.trans h2⟩

/-- **G-50**, all colours: the total number of blockers of `M` for `c'` is at most the
total for `c` plus the number `U` of `a ∈ [1, ⌊M/2⌋]` with `c a ≠ c (M − a)` at which `c'`
changes `a` or `M − a`. No Schur hypothesis. -/
theorem sum_blockerCount_le_add_card {n M : ℕ} (c c' : ℕ → Fin n) :
    ∑ i, blockerCount c' M i ≤ ∑ i, blockerCount c M i +
      ((Icc 1 (M / 2)).filter fun a =>
        c a ≠ c (M - a) ∧ (c' a ≠ c a ∨ c' (M - a) ≠ c (M - a))).card := by
  classical
  rw [sum_blockerCount_eq_card, sum_blockerCount_eq_card]
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  rw [mem_filter] at ha
  rw [mem_union, mem_filter, mem_filter]
  by_cases h : c a = c (M - a)
  · exact Or.inl ⟨ha.1, h⟩
  · refine Or.inr ⟨ha.1, h, ?_⟩
    by_contra h'
    push Not at h'
    exact h (h'.1.symm.trans (ha.2.trans h'.2))

/-! ### T-91, T-94, T-95, T-99, T-111, T-53 (b): modular and palindromic colourings -/

section Modular

variable {k : ℕ}

/-- A Schur colouring of the nonzero residues mod `n`: no `x, y ≠ 0` with
`x + y ≠ 0` and `c x = c y = c (x + y)` in `ZMod n` (`x = y` allowed). -/
def ModSchurColoring (n : ℕ) (c : ZMod n → Fin k) : Prop :=
  ∀ x y : ZMod n, x ≠ 0 → y ≠ 0 → x + y ≠ 0 → c x = c y → c (x + y) ≠ c x

/-- Palindromic colouring of `[1, N]` with the exception of
Fredricksen–Sweet: `c x = c (N + 1 − x)`, except at `x = (N + 1)/3` and
`x = 2(N + 1)/3` (these occur only when `3 ∣ N + 1`). -/
def Palindromic (N : ℕ) (c : ℕ → Fin k) : Prop :=
  ∀ x, 1 ≤ x → x ≤ N → 3 * x ≠ N + 1 → 3 * x ≠ 2 * (N + 1) → c x = c (N + 1 - x)

/-- Full palindromy: `c x = c (N + 1 − x)` for every `x ∈ [1, N]`. -/
def FullyPalindromic (N : ℕ) (c : ℕ → Fin k) : Prop :=
  ∀ x, 1 ≤ x → x ≤ N → c x = c (N + 1 - x)

/-- `S(k)`: the largest `N` with a Schur `k`-colouring of `[1, N]`
(`S(0) = 0`: the set is empty). -/
noncomputable def schurNumber (k : ℕ) : ℕ :=
  sSup {N | ∃ c : ℕ → Fin k, SchurColoring N c}

/-- `Smod(k)`: the largest `N` such that the nonzero residues mod `N + 1`
have a Schur `k`-colouring. -/
noncomputable def schurModNumber (k : ℕ) : ℕ :=
  sSup {N | ∃ c : ZMod (N + 1) → Fin k, ModSchurColoring (N + 1) c}

/-- `Spd(k)`: the largest `N` with a palindromic Schur `k`-colouring of
`[1, N]` (with the exception). -/
noncomputable def schurPalNumber (k : ℕ) : ℕ :=
  sSup {N | ∃ c : ℕ → Fin k, SchurColoring N c ∧ Palindromic N c}

/-- The set defining `S(k)` is bounded: a Schur `k`-colouring of `[1, N]`
has `N + 1 < ramseyBound k`. -/
theorem bddAbove_schurColoring (k : ℕ) : BddAbove {N | ∃ c : ℕ → Fin k, SchurColoring N c} := by
  refine ⟨ramseyBound k - 2, fun N ⟨c, hc⟩ => ?_⟩
  by_contra hlt
  exact not_coveredBySumFree_Icc_sub_one_of_triangleRamsey (triangleRamsey_ramseyBound k)
    ((coveredBySumFree_of_schurColoring hc).mono (Set.Icc_subset_Icc le_rfl (by omega)))

/-- **T-91.** Restriction: a modular Schur colouring mod `N + 1` is a Schur
colouring of `[1, N]`. -/
theorem ModSchurColoring.schurColoring {N : ℕ} {c : ZMod (N + 1) → Fin k}
    (hc : ModSchurColoring (N + 1) c) : SchurColoring N (fun x => c x) := by
  have hne : ∀ z : ℕ, 0 < z → z ≤ N → (z : ZMod (N + 1)) ≠ 0 := by
    intro z hz hzN h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hz h) (by omega)
  intro x y hx hy hxy hcol
  simp only [Nat.cast_add] at hcol ⊢
  exact hc x y (hne x hx (by omega)) (hne y hy (by omega))
    (by rw [← Nat.cast_add]; exact hne _ (by omega) hxy) hcol

/-- **T-91.** `Smod(k) ≤ S(k)`. -/
theorem schurModNumber_le_schurNumber (k : ℕ) : schurModNumber k ≤ schurNumber k := by
  exact csSup_le_csSup' (bddAbove_schurColoring k) fun N hN => by
    obtain ⟨c, hc⟩ := hN
    exact ⟨_, hc.schurColoring⟩

/-- **T-94.** A palindromic Schur colouring of `[1, N]` (with the exception)
has no monochromatic `x + y ≡ z (mod N + 1)`. -/
theorem modSchurColoring_of_palindromic {N : ℕ} {c : ℕ → Fin k} (hc : SchurColoring N c)
    (hp : Palindromic N c) : ModSchurColoring (N + 1) (fun x : ZMod (N + 1) => c x.val) := by
  intro x y hx hy hxy hcol
  simp only at hcol ⊢
  have hxv : x.val ≠ 0 := (ZMod.val_ne_zero x).mpr hx
  have hyv : y.val ≠ 0 := (ZMod.val_ne_zero y).mpr hy
  have hxN := ZMod.val_lt x
  have hyN := ZMod.val_lt y
  have hxyv : (x + y).val ≠ 0 := (ZMod.val_ne_zero (x + y)).mpr hxy
  rw [ZMod.val_add] at hxyv ⊢
  set a := x.val
  set b := y.val
  rcases Nat.lt_or_ge (a + b) (N + 1) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    exact hc a b (by omega) (by omega) (by omega) hcol
  · have hmod : (a + b) % (N + 1) = a + b - (N + 1) := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hxyv ⊢
    intro h
    by_cases ha : 3 * a ≠ N + 1 ∧ 3 * a ≠ 2 * (N + 1)
    · have hpa := hp a (by omega) (by omega) ha.1 ha.2
      refine hc (a + b - (N + 1)) (N + 1 - a) (by omega) (by omega) (by omega)
        (h.trans hpa) ?_
      rw [show a + b - (N + 1) + (N + 1 - a) = b by omega, ← hcol, ← h]
    · by_cases hb : 3 * b ≠ N + 1 ∧ 3 * b ≠ 2 * (N + 1)
      · have hpb := hp b (by omega) (by omega) hb.1 hb.2
        refine hc (a + b - (N + 1)) (N + 1 - b) (by omega) (by omega) (by omega)
          ((h.trans hcol).trans hpb) ?_
        rw [show a + b - (N + 1) + (N + 1 - b) = a by omega, h]
      · have hs : a = (a + b - (N + 1)) + (a + b - (N + 1)) := by omega
        refine hc (a + b - (N + 1)) (a + b - (N + 1)) (by omega) (by omega) (by omega) rfl ?_
        rw [← hs, h]

/-- **T-94.** `Spd(k) ≤ Smod(k)`. -/
theorem schurPalNumber_le_schurModNumber (k : ℕ) : schurPalNumber k ≤ schurModNumber k := by
  have hbdd : BddAbove {N | ∃ c : ZMod (N + 1) → Fin k, ModSchurColoring (N + 1) c} :=
    (bddAbove_schurColoring k).mono fun N hN => by
      obtain ⟨c, hc⟩ := hN
      exact ⟨_, hc.schurColoring⟩
  exact csSup_le_csSup' hbdd fun N hN => by
    obtain ⟨c, hc, hp⟩ := hN
    exact ⟨_, modSchurColoring_of_palindromic hc hp⟩

/-- **T-95.** If `3 ∣ N + 1`, no fully palindromic Schur colouring of
`[1, N]` exists: with `t = (N + 1)/3`, `c (2t) = c t` and `t + t = 2t`. -/
theorem not_schurColoring_of_fullyPalindromic {N : ℕ} (h3 : 3 ∣ N + 1) {c : ℕ → Fin k}
    (hp : FullyPalindromic N c) : ¬ SchurColoring N c := by
  intro hc
  obtain ⟨t, ht⟩ := h3
  have h1 := hp t (by omega) (by omega)
  rw [show N + 1 - t = t + t by omega] at h1
  exact hc t t (by omega) (by omega) (by omega) rfl h1.symm

/-- **T-95** at `N = 44` and `N = 536`. (For `N = 537`, `3` does not divide
`538`, and T-95 says nothing.) -/
theorem not_schurColoring_of_fullyPalindromic_44_536 (c : ℕ → Fin k) :
    (FullyPalindromic 44 c → ¬ SchurColoring 44 c) ∧
      (FullyPalindromic 536 c → ¬ SchurColoring 536 c) :=
  ⟨not_schurColoring_of_fullyPalindromic (by norm_num),
    not_schurColoring_of_fullyPalindromic (by norm_num)⟩

/-- **T-111.** A fully palindromic Schur colouring of `[1, 160]` is modular
(mod 161). The example section applies it to `x ↦ min x (161 − x)` with 161
colours; no fully palindromic Schur colouring of `[1, 160]` with five
colours is constructed here. -/
theorem modSchurColoring_of_fullyPalindromic_160 {c : ℕ → Fin k}
    (hc : SchurColoring 160 c) (hp : FullyPalindromic 160 c) :
    ModSchurColoring 161 (fun x : ZMod 161 => c x.val) :=
  modSchurColoring_of_palindromic hc fun x h1 h2 _ _ => hp x h1 h2

/-- **T-99.** Multiplication by a unit maps a modular Schur colouring to a
modular Schur colouring. -/
theorem ModSchurColoring.mul_unit {n : ℕ} {c : ZMod n → Fin k} (hc : ModSchurColoring n c)
    (u : (ZMod n)ˣ) : ModSchurColoring n (fun x => c (u * x)) := by
  intro x y hx hy hxy hcol
  simp only at hcol ⊢
  rw [mul_add]
  exact hc _ _ (fun h => hx ((Units.mul_right_eq_zero u).mp h))
    (fun h => hy ((Units.mul_right_eq_zero u).mp h))
    (fun h => hxy ((Units.mul_right_eq_zero u).mp (by rw [mul_add]; exact h))) hcol

/-- **G-34.** Let `a`, `b`, `a + b` be nonzero residues mod `m` with
`c a = c b = c (a + b)` and `c (−a) = c (−b) = c (−(a + b))`. Then for every unit `u`
the colouring `x ↦ c (u x)` of `[1, m − 1]` is not a Schur colouring. -/
theorem not_schurColoring_mul_unit {m : ℕ} (hm : 3 ≤ m) {c : ZMod m → Fin k}
    {a b : ZMod m} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (h₁ : c a = c b)
    (h₂ : c (a + b) = c a) (h₃ : c (-a) = c (-b)) (h₄ : c (-(a + b)) = c (-a))
    (u : (ZMod m)ˣ) : ¬ SchurColoring (m - 1) (fun x : ℕ => c (u * (x : ZMod m))) := by
  intro hc
  have : NeZero m := ⟨by omega⟩
  -- a triple `x, y, x + y` of `[1, m − 1]` that `u` maps to `p, q, p + q`
  have key : ∀ x y : ℕ, 0 < x → 0 < y → x + y ≤ m - 1 → ∀ p q : ZMod m,
      u * (x : ZMod m) = p → u * (y : ZMod m) = q → c p = c q → c (p + q) = c p → False := by
    intro x y hx hy hxy p q hp hq hpq hpq'
    refine hc x y hx hy hxy (by simp only [hp, hq, hpq]) ?_
    simp only [Nat.cast_add, mul_add, hp, hq, hpq']
  have hunit : ∀ z : ZMod m, u * (((u⁻¹ : (ZMod m)ˣ) * z).val : ZMod m) = z := fun z => by
    rw [ZMod.natCast_zmod_val, ← mul_assoc, Units.mul_inv, one_mul]
  have hpos : ∀ z : ZMod m, z ≠ 0 → 0 < ((u⁻¹ : (ZMod m)ˣ) * z).val := fun z hz => by
    refine Nat.pos_of_ne_zero fun h => hz ?_
    rw [← hunit z, h, Nat.cast_zero, mul_zero]
  have hneg : ∀ x : ℕ, x < m → ∀ z : ZMod m, u * (x : ZMod m) = z →
      u * ((m - x : ℕ) : ZMod m) = -z := fun x hx z hz => by
    rw [Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub, mul_neg, hz]
  set r := ((u⁻¹ : (ZMod m)ˣ) * a).val
  set s := ((u⁻¹ : (ZMod m)ˣ) * b).val
  have hr : r < m := ZMod.val_lt _
  have hs : s < m := ZMod.val_lt _
  rcases lt_trichotomy (r + s) m with hlt | heq | hgt
  · exact key r s (hpos a ha) (hpos b hb) (by omega) a b (hunit a) (hunit b) h₁ h₂
  · refine hab ?_
    rw [← hunit a, ← hunit b, ← mul_add, ← Nat.cast_add, heq, ZMod.natCast_self, mul_zero]
  · refine key (m - r) (m - s) (by omega) (by omega) (by omega) (-a) (-b)
      (hneg r hr a (hunit a)) (hneg s hs b (hunit b)) h₃ ?_
    rw [← neg_add]
    exact h₄

/-- **T-99.** The orbit of a colouring under the unit group has at most
`φ(n)` elements. -/
theorem card_unitOrbit_le (n : ℕ) [NeZero n] (c : ZMod n → Fin k) :
    (univ.image fun u : (ZMod n)ˣ => fun x => c (u * x)).card ≤ n.totient := by
  classical
  exact card_image_le.trans (by rw [card_univ, ZMod.card_units_eq_totient])

/-- **T-99.** For a palindromic colouring (`c (−x) = c x`) and `n > 2`, the
units `u` and `−u` give the same colouring, so the orbit has at most
`φ(n)/2` elements. -/
theorem card_unitOrbit_le_half {n : ℕ} [NeZero n] (hn : 2 < n) (c : ZMod n → Fin k)
    (hc : ∀ x, c (-x) = c x) :
    (univ.image fun u : (ZMod n)ˣ => fun x => c (u * x)).card ≤ n.totient / 2 := by
  classical
  set f : (ZMod n)ˣ → ZMod n → Fin k := fun u x => c (u * x) with hf
  have hneg : ∀ u, f (-u) = f u := fun u => funext fun x => by
    simp only [hf, Units.val_neg, neg_mul, hc]
  have hne : ∀ u : (ZMod n)ˣ, -u ≠ u := by
    intro u h
    have h1 : ((-u : (ZMod n)ˣ) : ZMod n) = u := congrArg Units.val h
    rw [Units.val_neg, neg_eq_iff_add_eq_zero] at h1
    have h2 : ((2 : ℕ) : ZMod n) = 0 := by
      have : ((2 : ℕ) : ZMod n) = ((u : ZMod n) + u) * ↑u⁻¹ := by
        rw [add_mul, Units.mul_inv]
        norm_num
      rw [this, h1, zero_mul]
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
  have hfib : ∀ y ∈ univ.image f, 2 ≤ (univ.filter fun u => f u = y).card := by
    intro y hy
    obtain ⟨u, -, rfl⟩ := mem_image.mp hy
    have hsub : ({u, -u} : Finset (ZMod n)ˣ) ⊆ univ.filter fun v => f v = f u := by
      intro v hv
      rw [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, hneg _⟩
    calc 2 = ({u, -u} : Finset (ZMod n)ˣ).card := (card_pair (hne u).symm).symm
      _ ≤ _ := card_le_card hsub
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod n)ˣ)) (t := univ.image f)
    (f := f) fun u _ => mem_image_of_mem f (mem_univ u)
  have h2 : ∑ _y ∈ univ.image f, 2 ≤ ∑ y ∈ univ.image f, (univ.filter fun u => f u = y).card :=
    sum_le_sum hfib
  rw [sum_const, smul_eq_mul, ← hsum, card_univ, ZMod.card_units_eq_totient] at h2
  omega

/-- **T-99** values: `φ(161) = 132`, `φ(538) = 268`, `φ(161)/2 = 66`. -/
theorem totient_161_538 : Nat.totient 161 = 132 ∧ Nat.totient 538 = 268 ∧
    Nat.totient 161 / 2 = 66 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show 161 = 7 * 23 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  · rw [show 538 = 2 * 269 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  · rw [show 161 = 7 * 23 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]

/-- **T-53 (b).** Corollary 4.2 of the paper with `m₂ = 1`: a modular Schur
`(n − 1)`-colouring mod `N + 1` gives `L(n) ≥ N + 1`. -/
theorem le_erL_of_modSchurColoring {n N : ℕ} (hn : 3 ≤ n) {c : ZMod (N + 1) → Fin (n - 1)}
    (hc : ModSchurColoring (N + 1) c) : N + 1 ≤ erL n := by
  have h := le_erL_of_groupPartition (n := n) (m₁ := N + 1) (m₂ := 1) hn (by omega) one_pos
    (fun i => {g | g.1 ≠ 0 ∧ c g.1 = i}) ?_ ?_
  · simpa using h
  · intro i x hx y hy hxy
    obtain ⟨hx0, hxi⟩ := hx
    obtain ⟨hy0, hyi⟩ := hy
    obtain ⟨hxy0, hxyi⟩ := hxy
    exact hc x.1 y.1 hx0 hy0 hxy0 (hxi.trans hyi.symm) (hxyi.trans hxi.symm)
  · intro g hg
    refine ⟨c g.1, fun h0 => hg (Prod.ext h0 (Subsingleton.elim _ _)), rfl⟩

/-- **T-53 (b)**, number form: `L(n) ≥ Smod(n − 1) + 1`. -/
theorem schurModNumber_add_one_le_erL {n : ℕ} (hn : 3 ≤ n) :
    schurModNumber (n - 1) + 1 ≤ erL n := by
  rcases Set.eq_empty_or_nonempty
    {N | ∃ c : ZMod (N + 1) → Fin (n - 1), ModSchurColoring (N + 1) c} with he | hne
  · rw [schurModNumber, he, csSup_empty]
    exact le_erL (by omega) fun L hL _ => hL
  · have hbdd : BddAbove {N | ∃ c : ZMod (N + 1) → Fin (n - 1), ModSchurColoring (N + 1) c} :=
      (bddAbove_schurColoring (n - 1)).mono fun N hN => by
        obtain ⟨c, hc⟩ := hN
        exact ⟨_, hc.schurColoring⟩
    obtain ⟨c, hc⟩ := Nat.sSup_mem hne hbdd
    exact le_erL_of_modSchurColoring hn hc

/-- ER Proposition 5.3 (lower bound), for the comparison in T-53: a Schur
`(n − 1)`-colouring of `[1, N]` gives `L(n) ≥ N + 1` (the sequence of `N`
ones). -/
theorem le_erL_of_schurColoring {n N : ℕ} (hn : 2 ≤ n) {c : ℕ → Fin (n - 1)}
    (hc : SchurColoring N c) : N + 1 ≤ erL n := by
  refine le_erL (by omega) fun L hL hP => ?_
  by_contra hlt
  have hcov : CoveredBySumFree (blockSums (List.replicate L 1)) (n - 1) :=
    (coveredBySumFree_of_schurColoring hc).mono
      (by rw [blockSums_replicate_one]; exact Set.Icc_subset_Icc le_rfl (by omega))
  have havg : average (List.replicate L 1) ≤ n := by
    rw [average_le_iff (by simp; omega)]
    simpa using Nat.le_mul_of_pos_left L (by omega : 0 < n)
  have h := (hP (List.replicate L 1) (by simp)
    (fun a ha => by rw [List.eq_of_mem_replicate ha]; norm_num) havg).trans
    (sdeg_le_of_coveredBySumFree (by omega) hcov)
  norm_cast at h
  omega

/-- `S(0) = 0`. -/
theorem schurNumber_zero : schurNumber 0 = 0 := by
  have he : {N | ∃ c : ℕ → Fin 0, SchurColoring N c} = ∅ :=
    Set.eq_empty_of_forall_notMem fun N ⟨c, _⟩ => (c 0).elim0
  rw [schurNumber, he, csSup_empty]
  rfl

end Modular

/-! ### Example: the Schur 2-colouring of `[1, 4]` -/

/-- The Schur 2-colouring `1, 2, 2, 1` of `[1, 4]`, with colours `0, 1, 1, 0`. -/
def schurTwoColouring : ℕ → Fin 2 := fun x => if x = 2 ∨ x = 3 then 1 else 0

/-- `1, 2, 2, 1` is a Schur colouring of `[1, 4]`. -/
theorem schurColoring_schurTwoColouring : SchurColoring 4 schurTwoColouring := by
  intro x y hx hy hxy
  have hx' : x ≤ 3 := by omega
  have hy' : y ≤ 3 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | decide

/-- `5` has one blocker in each colour: `1 + 4` in colour `0`, `2 + 3` in
colour `1`. -/
theorem blockerCount_schurTwoColouring_five (i : Fin 2) :
    blockerCount schurTwoColouring 5 i = 1 := by
  revert i
  decide

/-- So no colour can be put on `5`: the colouring does not extend to `[1, 5]`
(the direction of `schurColoring_update_iff` with a blocker). -/
theorem not_schurColoring_update_schurTwoColouring (i : Fin 2) :
    ¬ SchurColoring 5 (Function.update schurTwoColouring 5 i) := by
  rw [schurColoring_update_iff (M := 5) schurColoring_schurTwoColouring i,
    blockerCount_schurTwoColouring_five]
  decide

/-- `3` has no blocker in colour `0` for the restriction to `[1, 2]` (the only
candidate is `1 + 2`, and `c 2 = 1`), so the colour of `3` can be changed from
`1` to `0`: `0, 1, 0` is a Schur colouring of `[1, 3]` (the other direction of
`schurColoring_update_iff`). -/
theorem schurColoring_update_schurTwoColouring_three :
    SchurColoring 3 (Function.update schurTwoColouring 3 0) :=
  (schurColoring_update_iff (M := 3) (schurColoring_schurTwoColouring.mono (by norm_num)) 0).mpr
    (by decide)

/-! ### Examples: the theory-completion statements applied with all their hypotheses -/

section Examples

/-- The colouring `0, 1, 1, 0` of `[1, 4]` with three colours available. -/
private def fourColouring : ℕ → Fin 3 := fun x => if x = 2 ∨ x = 3 then 1 else 0

/-- The Schur colouring `2, 1, 1, 2, 0` of `[1, 5]`. -/
private def fiveColouring : ℕ → Fin 3 := fun x =>
  if x = 2 ∨ x = 3 then 1 else if x = 5 then 0 else 2

private theorem schurColoring_fiveColouring : SchurColoring 5 fiveColouring := by
  intro x y hx hy hxy
  have hx' : x ≤ 4 := by omega
  have hy' : y ≤ 4 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | decide

/-- T-102 (`blockerCount_le_card_ne`): `2, 1, 1, 2, 0` against `0, 1, 1, 0`;
here the bound reads `1 ≤ 2` (next example). -/
example : blockerCount fourColouring 5 (fiveColouring 5) ≤
    ((Icc 1 (5 - 1)).filter fun x => fiveColouring x ≠ fourColouring x).card :=
  blockerCount_le_card_ne fourColouring schurColoring_fiveColouring

/-- The two sides of the previous example: one blocker (`1 + 4`), two
changed points (`1` and `4`). -/
example : blockerCount fourColouring 5 (fiveColouring 5) = 1 ∧
    ((Icc 1 (5 - 1)).filter fun x => fiveColouring x ≠ fourColouring x).card = 2 := by
  decide

/-- T-102, minimum form (`iInf_blockerCount_le_card_ne`), the same instance. -/
example : ⨅ i, blockerCount fourColouring 5 i ≤
    ((Icc 1 (5 - 1)).filter fun x => fiveColouring x ≠ fourColouring x).card :=
  iInf_blockerCount_le_card_ne fourColouring schurColoring_fiveColouring

/-- G-50, one colour (`blockerCount_le_add_card_ne`): `0, 1, 1, 0` against
`2, 1, 1, 2`, colour `2`, `M = 5`; here `1 ≤ 0 + 2` (next example). -/
example : blockerCount fiveColouring 5 2 ≤ blockerCount fourColouring 5 2 +
    ((Icc 1 (5 - 1)).filter fun x => fiveColouring x ≠ fourColouring x).card :=
  blockerCount_le_add_card_ne fourColouring fiveColouring 2

example : blockerCount fiveColouring 5 2 = 1 ∧ blockerCount fourColouring 5 2 = 0 ∧
    ((Icc 1 (5 - 1)).filter fun x => fiveColouring x ≠ fourColouring x).card = 2 := by
  decide

/-- The constant colouring `0` (the word `S = 1, 1` on `[1, 2]`). -/
private def pairS : ℕ → Fin 2 := fun _ => 0

/-- The constant colouring `1` (the word `C = 2, 2` on `[1, 2]`). -/
private def pairC : ℕ → Fin 2 := fun _ => 1

/-- G-50, all colours (`sum_blockerCount_le_add_card`): `pairS` against `pairC`, `M = 3`;
here `1 ≤ 1 + 0` (next example). -/
example : ∑ i, blockerCount pairC 3 i ≤ ∑ i, blockerCount pairS 3 i +
    ((Icc 1 (3 / 2)).filter fun a =>
      pairS a ≠ pairS (3 - a) ∧ (pairC a ≠ pairS a ∨ pairC (3 - a) ≠ pairS (3 - a))).card :=
  sum_blockerCount_le_add_card pairS pairC

/-- The two sides of the previous example: one blocker for each colouring, and the count
`U` is `0`. -/
example : ∑ i, blockerCount pairC 3 i = 1 ∧ ∑ i, blockerCount pairS 3 i = 1 ∧
    ((Icc 1 (3 / 2)).filter fun a =>
      pairS a ≠ pairS (3 - a) ∧ (pairC a ≠ pairS a ∨ pairC (3 - a) ≠ pairS (3 - a))).card = 0 := by
  decide

/-- The one-colour bound is false with `U` in place of the number of changed points: in
colour `1`, `pairC` has one blocker, `pairS` has none, and `U = 0`. -/
example : ¬ blockerCount pairC 3 1 ≤ blockerCount pairS 3 1 +
    ((Icc 1 (3 / 2)).filter fun a =>
      pairS a ≠ pairS (3 - a) ∧ (pairC a ≠ pairS a ∨ pairC (3 - a) ≠ pairS (3 - a))).card := by
  decide

/-- The modular Schur colouring `{1, 4}, {2, 3}` of the nonzero residues
mod 5. -/
private def modFive : ZMod 5 → Fin 2 := fun x => if x = 2 ∨ x = 3 then 1 else 0

private theorem modSchurColoring_modFive : ModSchurColoring 5 modFive := by
  unfold ModSchurColoring
  decide

/-- T-91 (`ModSchurColoring.schurColoring`): `modFive` restricts to a Schur
colouring of `[1, 4]`. -/
example : SchurColoring 4 (fun x : ℕ => modFive x) :=
  ModSchurColoring.schurColoring (N := 4) modSchurColoring_modFive

/-- The Schur colouring `0, 1, 0, 2, 2, 1, 1, 0` of `[1, 8]`: palindromic
except at `3` and `6` (`3 · 3 = 9`), where the colours differ. -/
private def palEight : ℕ → Fin 3 := fun x =>
  if x = 4 ∨ x = 5 then 2 else if x = 2 ∨ x = 6 ∨ x = 7 then 1 else 0

private theorem schurColoring_palEight : SchurColoring 8 palEight := by
  intro x y hx hy hxy
  have hx' : x ≤ 7 := by omega
  have hy' : y ≤ 7 := by omega
  interval_cases x <;> interval_cases y <;> first | omega | decide

private theorem palindromic_palEight : Palindromic 8 palEight := by
  intro x h1 h2 h3 h4
  interval_cases x <;> first | omega | decide

/-- The exception is used: `palEight 3 ≠ palEight 6`. -/
example : palEight 3 ≠ palEight 6 := by decide

/-- T-94 (`modSchurColoring_of_palindromic`), with the exception at `3, 6`:
`palEight` is modular mod 9. -/
example : ModSchurColoring 9 (fun x : ZMod 9 => palEight x.val) :=
  modSchurColoring_of_palindromic schurColoring_palEight palindromic_palEight

/-- T-95 (`not_schurColoring_of_fullyPalindromic`): the fully palindromic
colouring `0, 1, 2, 1, 0` of `[1, 5]` is not Schur (`2 + 2 = 4`). -/
example : ¬ SchurColoring 5
    (fun x => if x = 3 then (2 : Fin 3) else if x = 2 ∨ x = 4 then 1 else 0) :=
  not_schurColoring_of_fullyPalindromic (by norm_num) (by
    intro x h1 h2
    interval_cases x <;> decide)

/-- T-99 (`ModSchurColoring.mul_unit`): multiplication by the unit `2`. -/
example : ModSchurColoring 5
    (fun x => modFive (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 5) * x)) :=
  modSchurColoring_modFive.mul_unit _

/-- `0` on `{0, 1, 2, 3}` and `1` on `{4, 5, 6}` mod 7. -/
private def modSeven : ZMod 7 → Fin 2 := fun x => if x.val ≤ 3 then 0 else 1

/-- G-34 (`not_schurColoring_mul_unit`) at `m = 7`, `a = 1`, `b = 2`: `1, 2, 3` have
colour `0` and `6, 5, 4` have colour `1`; so no unit multiple of `modSeven` is a Schur
colouring of `[1, 6]`. -/
example (u : (ZMod 7)ˣ) : ¬ SchurColoring 6 (fun x : ℕ => modSeven (u * (x : ZMod 7))) :=
  not_schurColoring_mul_unit (m := 7) (a := 1) (b := 2) (by norm_num) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) u

/-- T-99 (`card_unitOrbit_le`) for `modFive`. -/
example : (univ.image fun u : (ZMod 5)ˣ => fun x => modFive (u * x)).card ≤ Nat.totient 5 :=
  card_unitOrbit_le 5 modFive

/-- T-99 (`card_unitOrbit_le_half`): `modFive` satisfies `c (−x) = c x`. -/
example : (univ.image fun u : (ZMod 5)ˣ => fun x => modFive (u * x)).card ≤
    Nat.totient 5 / 2 :=
  card_unitOrbit_le_half (by norm_num) modFive (by decide)

/-- T-53 (b) (`le_erL_of_modSchurColoring`): `modFive` gives `L(3) ≥ 5`. -/
example : 4 + 1 ≤ erL 3 :=
  le_erL_of_modSchurColoring (n := 3) (N := 4) (by norm_num) modSchurColoring_modFive

/-- T-53 (b), number form (`schurModNumber_add_one_le_erL`) at `n = 3`. -/
example : schurModNumber 2 + 1 ≤ erL 3 := schurModNumber_add_one_le_erL (n := 3) (by norm_num)

/-- ER Proposition 5.3, lower bound (`le_erL_of_schurColoring`), with
`1, 2, 2, 1`: `L(3) ≥ 5`. -/
example : 4 + 1 ≤ erL 3 :=
  le_erL_of_schurColoring (n := 3) (by norm_num) schurColoring_schurTwoColouring

/-- The colouring `x ↦ min x (161 − x)` with 161 colours (for the T-111
example). -/
private def palMin : ℕ → Fin 161 := fun x => ⟨min x (161 - x), by omega⟩

private theorem schurColoring_palMin : SchurColoring 160 palMin := by
  intro x y hx hy hxy h1 h2
  simp only [palMin, Fin.ext_iff] at h1 h2
  omega

private theorem fullyPalindromic_palMin : FullyPalindromic 160 palMin := by
  intro x h1 h2
  simp only [palMin, Fin.ext_iff]
  omega

/-- T-111 applied with all its hypotheses proved (161 colours). -/
example : ModSchurColoring 161 (fun x : ZMod 161 => palMin x.val) :=
  modSchurColoring_of_fullyPalindromic_160 schurColoring_palMin fullyPalindromic_palMin

end Examples

end ClassicalSchur
