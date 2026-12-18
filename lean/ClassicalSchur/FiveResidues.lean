import ClassicalSchur.Ramsey
import ClassicalSchur.MixedPairCore

/-!
# Sliding sixteen-point windows on five residues

Task 48 of `classical-schur-s6/universal-obstruction.md`, following
`docs/audits/s6-early-witness-2026-12-17/five-residues.md` in the main
Schur numbers repository. The first part uses only indices of lifts.
-/

namespace ClassicalSchur.FiveResidues

open Finset

/-- The graph assumptions on the indices of an infinite increasing list of lifts. -/
structure Windows (e : ℕ → ℕ → ℕ) (K : Finset ℕ) : Prop where
  symm : ∀ i j, e i j = e j i
  shift : ∀ i j, e (i+5) (j+5) = e i j
  small : K.card ≤ 3
  palette : ∀ n, ∀ i ∈ Icc n (n+15), ∀ j ∈ Icc n (n+15), i ≠ j → e i j ∈ K
  triangle : ∀ n, ∀ i ∈ Icc n (n+15), ∀ j ∈ Icc n (n+15), ∀ k ∈ Icc n (n+15),
    i ≠ j → j ≠ k → i ≠ k → ¬ (e i j = e j k ∧ e i j = e i k)

variable {e : ℕ → ℕ → ℕ} {K : Finset ℕ}

/-- Every available colour attains the Ramsey degree bound at each vertex. -/
theorem Windows.degree (h : Windows e K) {n v : ℕ} (hv : v ∈ Icc n (n+15)) :
    K.card = 3 ∧ ∀ c ∈ K, (((Icc n (n+15)).erase v).filter fun i => e v i = c).card = 5 := by
  let S := (Icc n (n+15)).erase v
  have hs : S.card = 15 := by
    simp [S, card_erase_of_mem hv, Nat.card_Icc]
    omega
  have hc := card_eq_sum_card_fiberwise (s := S) (t := K) (f := e v)
    (fun i hi => h.palette n v hv i (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm)
  have hb : ∀ c ∈ K, (S.filter fun i => e v i = c).card ≤ 5 := by
    intro c hc
    apply card_nbhd_le_five (notMem_erase v _) e h.symm h.small _ _ hc
    · exact fun i hi j hj => h.palette n i (mem_erase.mp hi).2 j (mem_erase.mp hj).2
    · rw [insert_erase hv]
      exact h.triangle n
  have ht := sum_le_sum hb
  rw [sum_const, smul_eq_mul] at ht
  have := h.small
  refine ⟨by omega, fun c hmem => (hb c hmem).eq_of_not_lt ?_⟩
  intro hlt
  have hu := sum_lt_sum hb ⟨c, hmem, hlt⟩
  rw [sum_const, smul_eq_mul] at hu
  omega

/-- A shared vertex sees the entering vertex in the departing vertex's colour. -/
theorem Windows.slide (h : Windows e K) {n v : ℕ} (hl : n < v) (hr : v < n+16) :
    e n v = e v (n+16) := by
  let S := (Icc (n+1) (n+15)).erase v
  have h₁ : (Icc n (n+15)).erase v = insert n S := by
    ext i
    simp only [S, mem_insert, mem_erase, mem_Icc]
    omega
  have h₂ : (Icc (n+1) (n+1+15)).erase v = insert (n+16) S := by
    ext i
    simp only [S, mem_insert, mem_erase, mem_Icc]
    omega
  have hn : n ∉ S := by simp [S]
  have hv : v ∈ Icc n (n+15) := mem_Icc.mpr (by omega)
  have hc := h.palette n v hv n (mem_Icc.mpr (by omega)) hl.ne'
  have ha := (h.degree hv).2 _ hc
  have hb := (h.degree (n := n+1) (v := v) (mem_Icc.mpr (by omega))).2 _ hc
  rw [h.symm n v]
  by_contra hne
  rw [h₁, filter_insert, ite_eq_left rfl, card_insert_of_notMem (by simp [hn])] at ha
  rw [h₂, filter_insert, ite_eq_right (Ne.symm hne)] at hb
  omega

/-- Two slides across complementary steps give period 16. Period 5 then
gives period 1, since 16 = 3 · 5 + 1. -/
theorem Windows.step (h : Windows e K) {d : ℕ} (hd : 0 < d) (hd' : d < 16)
    (n : ℕ) : e n (n+d) = e 0 d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h16 : e n (n+d) = e (n+16) (n+d+16) :=
      (h.slide (by omega) (by omega)).trans (h.slide (by omega) (by omega))
    have hs (m : ℕ) : e (m+5) (m+5+d) = e m (m+d) := by
      rw [show m+5+d = m+d+5 by omega, h.shift]
    rw [show n+d+16 = n+16+d by omega, hs (n+11), hs (n+6), hs (n+1)] at h16
    exact h16.symm.trans ih

/-- Among the fifteen incident steps, all except 8 pair with their reverse.
A colour missing step 8 therefore has even degree, contradicting degree five. -/
theorem Windows.impossible (h : Windows e K) : False := by
  obtain ⟨hK, hdeg⟩ := h.degree (n := 0) (v := 0) (by simp)
  obtain ⟨c, hc, hne⟩ := exists_mem_ne (s := K) (by omega) (e 0 8)
  let A := (Icc 1 7).filter fun d => e 0 d = c
  let B := (Icc 9 15).filter fun d => e 0 d = c
  have hrev {d : ℕ} (hd : 0 < d) (hd' : d < 16) : e 0 d = e 0 (16-d) := by
    have he := h.step (d := 16-d) (by omega) (by omega) d
    rw [show d+(16-d) = 16 by omega] at he
    exact (h.slide (n := 0) (v := d) hd hd').trans he
  have hpair : A.card = B.card := by
    apply card_bij (fun d _ => 16-d)
    · intro d hd
      simp only [A, B, mem_filter, mem_Icc] at hd ⊢
      exact ⟨by omega, (hrev (d := d) (by omega) (by omega)).symm.trans hd.2⟩
    · intro d hd i hi he
      simp only [A, mem_filter, mem_Icc] at hd hi
      omega
    · intro d hd
      simp only [B, mem_filter, mem_Icc] at hd
      refine ⟨16-d, ?_, by omega⟩
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),
        (hrev (d := d) (by omega) (by omega)).symm.trans hd.2⟩
  have hdisj : Disjoint A B := by
    simp only [disjoint_left, A, B, mem_filter, mem_Icc]
    grind
  have hu : ((Icc 0 (0+15)).erase 0).filter (fun d => e 0 d = c) = A ∪ B := by
    ext d
    simp only [A, B, mem_filter, mem_union, mem_erase, mem_Icc]
    grind
  have h5 := hdeg c hc
  rw [hu, card_union_of_disjoint hdisj] at h5
  omega

variable {w : ℕ → Fin 6}

private theorem triangle_of_gaps (hw : MixedPairCore.Proper 546 w) {x y z : ℕ}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h₁ : Nat.dist x y ≤ 546) (h₂ : Nat.dist y z ≤ 546) (h₃ : Nat.dist x z ≤ 546)
    (ha : w (Nat.dist x y) = w (Nat.dist y z))
    (hb : w (Nat.dist x y) = w (Nat.dist x z)) : False := by
  have p := Nat.dist_pos_of_ne hxy
  have q := Nat.dist_pos_of_ne hyz
  have r := Nat.dist_pos_of_ne hxz
  have h : Nat.dist x y + Nat.dist y z = Nat.dist x z ∨
      Nat.dist x y + Nat.dist x z = Nat.dist y z ∨
      Nat.dist y z + Nat.dist x z = Nat.dist x y := by
    unfold Nat.dist
    omega
  rcases h with h | h | h
  · exact hw _ _ p q (by omega) ⟨ha, by rw [h, ← hb, ← ha]⟩
  · exact hw _ _ p r (by omega) ⟨hb, by rw [h, ← hb, ← ha]⟩
  · exact hw _ _ q r (by omega) ⟨ha.symm.trans hb, by rw [h, ← hb]⟩

/-- The sliding-window obstruction for an increasing sequence of period five
up to translation by 182. Only distances inside a window are needed. -/
theorem no_three_colours (hw : MixedPairCore.Proper 546 w) {P : Finset (Fin 6)}
    (hp : P.card ≤ 3) (x : ℕ → ℕ) (hx : StrictMono x)
    (hs : ∀ i, x (i+5) = x i + 182)
    (hpal : ∀ i j, i < j → j ≤ i+15 → w (x j - x i) ∈ P) : False := by
  have hbound (n : ℕ) (i : ℕ) (hi : i ∈ Icc n (n+15)) :
      x n ≤ x i ∧ x i ≤ x n + 546 := by
    have he : x (n+15) = x n + 546 := by
      rw [hs (n+10), hs (n+5), hs n]
    exact ⟨hx.monotone (mem_Icc.mp hi).1, (hx.monotone (mem_Icc.mp hi).2).trans_eq he⟩
  have hdist (n : ℕ) (i : ℕ) (hi : i ∈ Icc n (n+15)) (j : ℕ) (hj : j ∈ Icc n (n+15)) :
      Nat.dist (x i) (x j) ≤ 546 := by
    have := hbound n i hi
    have := hbound n j hj
    unfold Nat.dist
    omega
  let e := fun i j => (w (Nat.dist (x i) (x j))).val
  apply Windows.impossible (e := e) (K := P.image Fin.val)
  refine ⟨?_, ?_, card_image_le.trans hp, ?_, ?_⟩
  · intro i j
    simp only [e, Nat.dist_comm (x i) (x j)]
  · intro i j
    simp only [e, hs, Nat.dist, Nat.add_sub_add_right]
  · intro n i hi j hj hij
    apply mem_image_of_mem
    rw [mem_Icc] at hi hj
    rcases hij.lt_or_gt with h | h
    · rw [show Nat.dist (x i) (x j) = x j - x i by
        have := hx h; unfold Nat.dist; omega]
      exact hpal i j h (by omega)
    · rw [show Nat.dist (x i) (x j) = x i - x j by
        have := hx h; unfold Nat.dist; omega]
      exact hpal j i h (by omega)
  · rintro n i hi j hj k hk hij hjk hik ⟨ha, hb⟩
    exact triangle_of_gaps hw (hx.injective.ne hij) (hx.injective.ne hjk) (hx.injective.ne hik)
      (hdist n i hi j hj) (hdist n j hj k hk) (hdist n i hi k hk) (Fin.ext ha) (Fin.ext hb)

/-- Any set whose integer lifts have at most three colours on positive
differences through 546 has at most four residues. -/
theorem card_le_four (hw : MixedPairCore.Proper 546 w)
    {X : Finset (Fin 182)} {K : Finset (Fin 6)} (hK : K.card ≤ 3)
    (hpal : ∀ r ∈ X, ∀ d : ℕ, 0 < d → d ≤ 546 →
      r + (⟨d % 182, by omega⟩ : Fin 182) ∈ X → w d ∈ K) : X.card ≤ 4 := by
  by_contra! h
  obtain ⟨Y, hYX, hY⟩ := exists_subset_card_eq (s := X) (n := 5) h
  let a (n : ℕ) : Fin 5 := ⟨n % 5, by omega⟩
  let r (n : ℕ) := Y.orderEmbOfFin hY (a n)
  have hr (n : ℕ) : r n ∈ X := hYX (Y.orderEmbOfFin_mem hY (a n))
  let x (n : ℕ) := (r n).val + 182 * (n / 5)
  have hx : StrictMono x := by
    intro i j hij
    by_cases he : i / 5 = j / 5
    · have hlt : a i < a j := by simp only [a, Fin.mk_lt_mk]; omega
      have hrij : (r i).val < (r j).val := (Y.orderEmbOfFin hY).strictMono hlt
      unfold x
      omega
    · unfold x
      omega
  have hs (i : ℕ) : x (i+5) = x i + 182 := by
    have he : r (i+5) = r i := by
      unfold r
      congr 1
      apply Fin.ext
      simp [a]
    unfold x
    rw [he]
    omega
  apply no_three_colours hw hK x hx hs
  intro i j hij hij'
  have hp := hx hij
  have hle := hx.monotone hij'
  rw [hs (i+10), hs (i+5), hs i] at hle
  refine hpal (r i) (hr i) (x j - x i) (by omega) (by omega) ?_
  have he : r i + (⟨(x j - x i) % 182, by omega⟩ : Fin 182) = r j := by
    apply Fin.ext
    simp only [Fin.val_add]
    unfold x at hp ⊢
    omega
  rw [he]
  exact hr j

end ClassicalSchur.FiveResidues
