/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Basic

/-!
# Monochromatic triangles and ER Theorem 4.1

`TriangleRamsey k N` says: every colouring, with at most `k` colours, of the
pairs `x < y` of a set of at least `N` naturals has a monochromatic triangle.
`ramseyBound` is the pigeonhole recursion `R_{k+1}(3) ≤ (k+1)(R_k(3) − 1) + 2`
from `R_0(3) = 2`, so `ramseyBound 3 = 17` and `ramseyBound 4 = 66`.

With it we prove ER Theorem 4.1 (Eliahou–Revuelta, Discrete Math. 344 (2021)
112332) with `ramseyBound k` in place of the Ramsey number `R_k(3)`: a
sequence of length at least `ramseyBound k − 1` has `sdeg(Â) ≥ k + 1`.
The pairs of prefix indices are coloured by a cover set that holds their
block sum; a monochromatic triangle gives `x + y = z` in one sumfree set.

Claim T-129 of the catalogue of the S(6) results record of 2026-10-06: if
the pairs of a core `V` use three colours and `V ∪ {v}` has no
monochromatic triangle, then `v` has at most five neighbours in `V` in each
of these colours (`card_nbhd_le_five`, from `R_2(3) ≤ 6`); so a core of 16
points forces a fourth colour on some pair from `v`
(`exists_col_notMem_of_sixteen_le`).
-/

namespace ClassicalSchur

/-- Every colouring with at most `k` colours of the pairs `x < y` of a set
of at least `N` naturals has a monochromatic triangle. -/
def TriangleRamsey (k N : ℕ) : Prop :=
  ∀ (V K : Finset ℕ) (c : ℕ → ℕ → ℕ), K.card ≤ k → N ≤ V.card →
    (∀ x ∈ V, ∀ y ∈ V, x < y → c x y ∈ K) →
    ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ V, x < y ∧ y < z ∧ c x y = c y z ∧ c x y = c x z

/-- The pigeonhole upper bound for the triangle Ramsey numbers:
`2, 3, 6, 17, 66, …`. -/
def ramseyBound : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 1) * (ramseyBound k - 1) + 2

theorem two_le_ramseyBound (k : ℕ) : 2 ≤ ramseyBound k := by
  cases k <;> simp [ramseyBound]

theorem ramseyBound_three : ramseyBound 3 = 17 := by decide

theorem ramseyBound_four : ramseyBound 4 = 66 := by decide

/-- The pigeonhole bound: `k` colours force a monochromatic triangle on
`ramseyBound k` vertices. -/
theorem triangleRamsey_ramseyBound (k : ℕ) : TriangleRamsey k (ramseyBound k) := by
  induction k with
  | zero =>
    intro V K c hK hV hc
    have hK0 : K = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < V.card by simp [ramseyBound] at hV; omega)
    rcases lt_or_gt_of_ne hab with h | h
    · simpa [hK0] using hc a ha b hb h
    · simpa [hK0] using hc b hb a ha h
  | succ k ih =>
    intro V K c hK hV hc
    have h2 := two_le_ramseyBound (k + 1)
    have hVne : V.Nonempty := by rw [← Finset.card_pos]; omega
    set v := V.min' hVne with hv
    have hvV : v ∈ V := V.min'_mem hVne
    set W := V.erase v with hW
    have hWcard : (k + 1) * (ramseyBound k - 1) + 1 ≤ W.card := by
      rw [hW, Finset.card_erase_of_mem hvV]
      simp only [ramseyBound] at hV
      omega
    have hvW : ∀ w ∈ W, v < w := fun w hw =>
      lt_of_le_of_ne (V.min'_le w (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw).symm
    have hmaps : ∀ w ∈ W, c v w ∈ K := fun w hw =>
      hc v hvV w (Finset.mem_of_mem_erase hw) (hvW w hw)
    have hlt : K.card * (ramseyBound k - 1) < W.card :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ hK) (by omega)
    obtain ⟨i, hiK, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hlt
    set U := W.filter fun w => c v w = i with hU
    have hUV : U ⊆ V := fun u hu => Finset.mem_of_mem_erase (Finset.mem_filter.mp hu).1
    by_cases hmono : ∃ x ∈ U, ∃ y ∈ U, x < y ∧ c x y = i
    · obtain ⟨x, hx, y, hy, hxy, hcxy⟩ := hmono
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      exact ⟨v, hvV, x, hUV hx, y, hUV hy, hvW x hx'.1, hxy, by rw [hx'.2, hcxy],
        by rw [hx'.2, hy'.2]⟩
    · push Not at hmono
      obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4⟩ := ih U (K.erase i) c
        (by rw [Finset.card_erase_of_mem hiK]; omega) (by omega)
        (fun x hx y hy hxy =>
          Finset.mem_erase.mpr ⟨hmono x hx y hy hxy, hc x (hUV hx) y (hUV hy) hxy⟩)
      exact ⟨x, hUV hx, y, hUV hy, z, hUV hz, h1, h2, h3, h4⟩

/-- If `TriangleRamsey k N` and the sequence has at least `N − 1` entries,
its block sums are not covered by `q ≤ k` sumfree sets. -/
theorem not_coveredBySumFree_blockSums {k N : ℕ} (hR : TriangleRamsey k N)
    {A : List ℕ} (hA : N ≤ A.length + 1) {q : ℕ} (hq : q ≤ k) :
    ¬ CoveredBySumFree (blockSums A) q := by
  classical
  rintro ⟨C, hC, hcov⟩
  have hmem : ∀ p : {p : ℕ × ℕ // p.1 < p.2 ∧ p.2 ≤ A.length},
      ∃ t : Fin q, (A.take p.1.2).sum - (A.take p.1.1).sum ∈ C t := fun p =>
    Set.mem_iUnion.mp (hcov (sub_mem_blockSums A p.2.1 p.2.2))
  choose f hf using hmem
  let col : ℕ → ℕ → ℕ := fun x y =>
    if h : x < y ∧ y ≤ A.length then (f ⟨(x, y), h⟩).val else 0
  have hcol : ∀ x y (h : x < y ∧ y ≤ A.length), col x y = (f ⟨(x, y), h⟩).val :=
    fun x y h => dite_eq_left h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    hR (Finset.range (A.length + 1)) (Finset.range q) col (by simpa using hq)
      (by simpa using hA)
      (fun x _ y hy hxy => by
        rw [Finset.mem_range] at hy
        rw [hcol x y ⟨hxy, by omega⟩, Finset.mem_range]
        exact (f _).isLt)
  rw [Finset.mem_range] at hx hy hz
  have hxy' : x < y ∧ y ≤ A.length := ⟨hxy, by omega⟩
  have hyz' : y < z ∧ z ≤ A.length := ⟨hyz, by omega⟩
  have hxz' : x < z ∧ z ≤ A.length := ⟨hxy.trans hyz, by omega⟩
  rw [hcol x y hxy', hcol y z hyz'] at h1
  rw [hcol x y hxy', hcol x z hxz'] at h2
  have m1 := hf ⟨(x, y), hxy'⟩
  have m2 := hf ⟨(y, z), hyz'⟩
  have m3 := hf ⟨(x, z), hxz'⟩
  rw [show f ⟨(y, z), hyz'⟩ = f ⟨(x, y), hxy'⟩ from Fin.ext h1.symm] at m2
  rw [show f ⟨(x, z), hxz'⟩ = f ⟨(x, y), hxy'⟩ from Fin.ext h2.symm] at m3
  have p1 := prefixSum_mono A hxy.le
  have p2 := prefixSum_mono A hyz.le
  refine hC _ _ m1 _ m2 ?_
  convert m3 using 1
  dsimp only
  omega

/-- ER Theorem 4.1, with `ramseyBound k` in place of `R_k(3)`. -/
theorem le_sdeg_blockSums {k : ℕ} {A : List ℕ} (hA : ramseyBound k ≤ A.length + 1) :
    ((k + 1 : ℕ) : ℕ∞) ≤ sdeg (blockSums A) :=
  le_sdeg_of_forall_not_covered fun _ _ hq =>
    not_coveredBySumFree_blockSums (triangleRamsey_ramseyBound k) hA (by omega)

/-- The property of ER Definition 5.1 holds at every length `L` with
`ramseyBound k ≤ L + 1`, whatever the average. -/
theorem erProperty_of_ramseyBound (k L : ℕ) (hL : ramseyBound k ≤ L + 1) :
    ERProperty (k + 1) L := by
  intro A hlen _ _
  exact le_sdeg_blockSums (by omega)

/-- A lower bound for `L(n)` from a lower bound for every length with the
property. The set is nonempty by `erProperty_of_ramseyBound`. -/
theorem le_erL {n m : ℕ} (hn : 1 ≤ n) (h : ∀ L, 0 < L → ERProperty n L → m ≤ L) :
    m ≤ erL n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h2 := two_le_ramseyBound k
  have hne : {L | 0 < L ∧ ERProperty (k + 1) L}.Nonempty :=
    ⟨ramseyBound k - 1, by omega, erProperty_of_ramseyBound k _ (by omega)⟩
  exact le_csInf hne fun L hL => h L hL.1 hL.2

/-- ER Proposition 5.3 (upper bound), with `ramseyBound k` in place of
`R_k(3)`: `L(k + 1) ≤ ramseyBound k − 1`. -/
theorem erL_le (k : ℕ) : erL (k + 1) ≤ ramseyBound k - 1 := by
  have h2 := two_le_ramseyBound k
  exact Nat.sInf_le ⟨by omega, erProperty_of_ramseyBound k _ (by omega)⟩

/-! ### T-129: a fourth colour into a three-coloured core -/

section FourthColour

open Finset

/-- **T-129 (a).** Let `col` be a symmetric colouring of pairs with no
monochromatic triangle on `V ∪ {v}`, and let the pairs of `V` take at most
three colours `K`. For `i ∈ K`, the colour-`i` neighbourhood of `v` in `V`
has at most five points (`R₂(3) = 6`). The symmetry hypothesis `_hsymm` is
not used by the proof: `hno` is stated for the three points in every
order. -/
theorem card_nbhd_le_five {V : Finset ℕ} {v : ℕ} (hv : v ∉ V) (col : ℕ → ℕ → ℕ)
    (_hsymm : ∀ x y, col x y = col y x) {K : Finset ℕ} (hK : K.card ≤ 3)
    (hVK : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → col x y ∈ K)
    (hno : ∀ x ∈ insert v V, ∀ y ∈ insert v V, ∀ z ∈ insert v V, x ≠ y → y ≠ z → x ≠ z →
      ¬ (col x y = col y z ∧ col x y = col x z))
    {i : ℕ} (hi : i ∈ K) : (V.filter fun x => col v x = i).card ≤ 5 := by
  by_contra hlt
  push Not at hlt
  have h6 : TriangleRamsey 2 6 := by
    have := triangleRamsey_ramseyBound 2
    rwa [show ramseyBound 2 = 6 by decide] at this
  have hUV : ∀ x ∈ V.filter (fun x => col v x = i), x ∈ V ∧ col v x = i :=
    fun x hx => mem_filter.mp hx
  have hvx : ∀ x ∈ V, v ≠ x := fun x hx h => hv (h ▸ hx)
  have hcolK : ∀ x ∈ V.filter (fun x => col v x = i), ∀ y ∈ V.filter (fun x => col v x = i),
      x < y → col x y ∈ K.erase i := by
    intro x hx y hy hxy
    obtain ⟨hxV, hxi⟩ := hUV x hx
    obtain ⟨hyV, hyi⟩ := hUV y hy
    refine mem_erase.mpr ⟨fun hxyi => ?_, hVK x hxV y hyV hxy.ne⟩
    exact hno v (mem_insert_self v V) x (mem_insert_of_mem hxV) y (mem_insert_of_mem hyV)
      (hvx x hxV) hxy.ne (hvx y hyV) ⟨by rw [hxi, hxyi], by rw [hxi, hyi]⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    h6 _ (K.erase i) col (by rw [card_erase_of_mem hi]; omega) (by omega) hcolK
  exact hno x (mem_insert_of_mem (hUV x hx).1) y (mem_insert_of_mem (hUV y hy).1) z
    (mem_insert_of_mem (hUV z hz).1) hxy.ne hyz.ne (hxy.trans hyz).ne ⟨h1, h2⟩

/-- **T-129 (b).** If moreover `V` has at least 16 points, some pair from `v`
into `V` has a colour outside `K` (`16 > 3 · 5`). -/
theorem exists_col_notMem_of_sixteen_le {V : Finset ℕ} {v : ℕ} (hv : v ∉ V)
    (hV : 16 ≤ V.card) (col : ℕ → ℕ → ℕ) (hsymm : ∀ x y, col x y = col y x) {K : Finset ℕ}
    (hK : K.card ≤ 3) (hVK : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → col x y ∈ K)
    (hno : ∀ x ∈ insert v V, ∀ y ∈ insert v V, ∀ z ∈ insert v V, x ≠ y → y ≠ z → x ≠ z →
      ¬ (col x y = col y z ∧ col x y = col x z)) :
    ∃ x ∈ V, col v x ∉ K := by
  classical
  by_contra hall
  push Not at hall
  have hcard := card_eq_sum_card_fiberwise (f := fun x => col v x) (s := V) (t := K)
    fun x hx => hall x hx
  have hle : ∑ i ∈ K, (V.filter fun x => col v x = i).card ≤ ∑ _i ∈ K, 5 :=
    sum_le_sum fun i hi => card_nbhd_le_five hv col hsymm hK hVK hno hi
  rw [sum_const, smul_eq_mul] at hle
  omega

end FourthColour

/-! ### Examples: the theory-completion statements applied with all their hypotheses -/

section Examples

open Finset

/-- A tight instance of T-129 (a): `v = 0` joined to the pentagon
`1, …, 5` in colour `0`, the pentagon edges in colour `1` and its diagonals
in colour `2`. The colour-`0` neighbourhood has five points. -/
private def pentagonCol (x y : ℕ) : ℕ :=
  if x = 0 ∨ y = 0 then 0 else if Nat.dist x y = 1 ∨ Nat.dist x y = 4 then 1 else 2

/-- T-129 (a) applied to the pentagon instance. -/
example : (({1, 2, 3, 4, 5} : Finset ℕ).filter fun x => pentagonCol 0 x = 0).card ≤ 5 :=
  card_nbhd_le_five (V := {1, 2, 3, 4, 5}) (v := 0) (by decide) pentagonCol
    (fun x y => by simp only [pentagonCol, or_comm, Nat.dist_comm]) (K := {0, 1, 2})
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- The colour of a nonzero element of `GF(16) = 𝔽₂[x]/(x⁴ + x + 1)`, given
as a 4-bit number: its discrete logarithm to the base `x`, mod 3 (entry `0`
is not used). -/
private def ggTable : List ℕ := [0, 0, 1, 1, 2, 2, 2, 1, 0, 2, 0, 1, 0, 1, 2, 0]

/-- A 16-point core with three colours and no monochromatic triangle (the
Greenwood–Gleason colouring: the colour of `{x, y}` is that of `x xor y`),
and a point `16` joined to it in colour `3`. -/
private def ggCol (x y : ℕ) : ℕ :=
  if x = 16 ∨ y = 16 then 3 else ggTable.getD (x ^^^ y) 0

/-- `ggCol` has no monochromatic triangle on the 17 points. -/
private theorem ggCol_no_triangle :
    ∀ x ∈ insert 16 (range 16), ∀ y ∈ insert 16 (range 16), ∀ z ∈ insert 16 (range 16),
      x ≠ y → y ≠ z → x ≠ z → ¬ (ggCol x y = ggCol y z ∧ ggCol x y = ggCol x z) := by
  decide +kernel

/-- T-129 (b) applied to a 16-point core with three colours: some pair from
the point `16` into the core has a colour outside `{0, 1, 2}`. -/
example : ∃ x ∈ range 16, ggCol 16 x ∉ ({0, 1, 2} : Finset ℕ) :=
  exists_col_notMem_of_sixteen_le (by simp) (by simp) ggCol
    (fun x y => by simp only [ggCol, or_comm, Nat.xor_comm]) (by decide) (by decide +kernel)
    ggCol_no_triangle

end Examples

end ClassicalSchur
