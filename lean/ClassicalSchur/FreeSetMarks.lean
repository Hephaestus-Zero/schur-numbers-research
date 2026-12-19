/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FreeSetCapacity
import ClassicalSchur.FiniteTriangleRamsey

/-!
# Marked translates of difference-free sets

Colour the edge between two points of an `A`-free set `X` by the selected
colour of their difference: the colour of `rep 546 t`, or of its complement
when that one has the colour of 546. The edge colours avoid `A` and
`c 546`, so they take at most `r` values.

* `mono_split_apex`: under properness, a monochromatic triangle has a vertex
  whose two differences to the other vertices are both mixed. Two matched
  sides would give a Schur triple.
* `cap_marks`: split the cycle into `n` blocks of `g` consecutive residues.
  Suppose every triangle that could be monochromatic has its two mixed
  differences in `gℤ`, and `T0 ⊆ [0, n)` contains no translate of the
  triangle's block pattern. Then `X` meets each of the `n` block translates
  of `T0` in a set with no monochromatic triangle, so in fewer than
  `ramseyBound r` points. Each point of `X` lies in `T0.card` translates,
  so `X.card * T0.card ≤ n * (ramseyBound r - 1)`.

The triangle hypothesis is a semantic statement about `c`. Checking it for a
particular colouring of finitely many sites is left to the callers.
-/

namespace ClassicalSchur.FreeSetCapacity

open MixedPairCore

/-- The selected colour of the difference `t`. -/
def edgeCol (c : ℕ → Fin 6) (t : ℕ) : Fin 6 := c (selected (n := 546) c (rep 546 t))

theorem edgeCol_available {c : ℕ → Fin 6} (hc : Proper 546 c) {t : ℕ}
    (ht : 0 < t) (ht' : t < 546) : Available 546 c t (edgeCol c t) :=
  available_unfold ht' (selected_available hc (rep_bounds ht ht').1 (rep_bounds ht ht').2)

theorem edgeCol_symm (c : ℕ → Fin 6) {t : ℕ} (ht : t ≤ 546) :
    edgeCol c (546 - t) = edgeCol c t := by
  have h : rep 546 (546 - t) = rep 546 t := by unfold rep; omega
  simp only [edgeCol, h]

theorem edge_symm (c : ℕ → Fin 6) {x y : Fin 546} (h : x ≠ y) :
    edgeCol c (gap y x) = edgeCol c (gap x y) := by
  rw [gap_swap h]
  exact edgeCol_symm c (gap_lt x y).le

theorem mixed_symm {c : ℕ → Fin 6} {x y : Fin 546} (h : x ≠ y) :
    Mixed 546 c (gap y x) ↔ Mixed 546 c (gap x y) := by
  have hl := gap_lt x y
  have hn : 546 - (546 - gap x y) = gap x y := by omega
  rw [gap_swap h]
  simp only [Mixed, hn]
  exact ⟨Ne.symm, Ne.symm⟩

/-- Two matched sides of a monochromatic triangle give a Schur triple. -/
theorem no_two_matched {c : ℕ → Fin 6} (hc : Proper 546 c) {p q s : Fin 546}
    (hpq : p ≠ q) (hqs : q ≠ s) (hps : p ≠ s)
    (h1 : edgeCol c (gap p q) = edgeCol c (gap q s))
    (h2 : edgeCol c (gap p q) = edgeCol c (gap p s))
    (hm1 : ¬ Mixed 546 c (gap p q)) (hm2 : ¬ Mixed 546 c (gap q s)) : False := by
  have hp := p.isLt
  have hq := q.isLt
  have hs := s.isLt
  have hu0 := gap_pos hpq
  have hu1 := gap_lt p q
  have hv0 := gap_pos hqs
  have hv1 := gap_lt q s
  have hw0 := gap_pos hps
  have hw1 := gap_lt p s
  have hsum : (gap p q + gap q s) % 546 = gap p s := by unfold gap; omega
  have hsum' : (546 - gap p q + (546 - gap q s)) % 546 = 546 - gap p s := by
    unfold gap at hu0 hv0 hw0 ⊢; omega
  have mu : c (gap p q) = c (546 - gap p q) := by
    by_contra h; exact hm1 h
  have mv : c (gap q s) = c (546 - gap q s) := by
    by_contra h; exact hm2 h
  have au := edgeCol_available hc hu0 hu1
  have av := edgeCol_available hc hv0 hv1
  have aw := edgeCol_available hc hw0 hw1
  have cu : c (gap p q) = edgeCol c (gap p q) := by
    rcases au.2 with h | h
    · exact h
    · exact mu.trans h
  have cv : c (gap q s) = edgeCol c (gap p q) := by
    rw [h1]
    rcases av.2 with h | h
    · exact h
    · exact mv.trans h
  rcases aw.2 with hw | hw
  · exact no_oriented hc ⟨hu0, hu1⟩ ⟨hv0, hv1⟩ ⟨hw0, hw1⟩ hsum (cu.trans cv.symm)
      (cv.trans (h2.trans hw.symm)) (Or.inl mu)
  · have hu' : 546 - (546 - gap p q) = gap p q := by omega
    exact no_oriented hc (a := 546 - gap p q) (b := 546 - gap q s) (z := 546 - gap p s)
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hsum'
      ((mu.symm.trans cu).trans (mv.symm.trans cv).symm)
      ((mv.symm.trans cv).trans (h2.trans hw.symm)) (Or.inl (by rw [hu']; exact mu.symm))

/-- A monochromatic triangle has a vertex whose differences to the other
two vertices are both mixed. -/
theorem mono_split_apex {c : ℕ → Fin 6} (hc : Proper 546 c) {x y z : Fin 546}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (h1 : edgeCol c (gap x y) = edgeCol c (gap y z))
    (h2 : edgeCol c (gap x y) = edgeCol c (gap x z)) :
    (Mixed 546 c (gap x y) ∧ Mixed 546 c (gap x z)) ∨
    (Mixed 546 c (gap y x) ∧ Mixed 546 c (gap y z)) ∨
    (Mixed 546 c (gap z x) ∧ Mixed 546 c (gap z y)) := by
  have sxy := edge_symm c hxy
  have syz := edge_symm c hyz
  have sxz := edge_symm c hxz
  by_cases mxy : Mixed 546 c (gap x y) <;> by_cases myz : Mixed 546 c (gap y z) <;>
    by_cases mxz : Mixed 546 c (gap x z)
  · exact Or.inl ⟨mxy, mxz⟩
  · exact Or.inr (Or.inl ⟨(mixed_symm hxy).mpr mxy, myz⟩)
  · exact Or.inl ⟨mxy, mxz⟩
  · exact (no_two_matched hc hxz (Ne.symm hyz) hxy (by rw [syz, ← h1, h2]) h2.symm mxz
      (by rw [mixed_symm hyz]; exact myz)).elim
  · exact Or.inr (Or.inr ⟨(mixed_symm hxz).mpr mxz, (mixed_symm hyz).mpr myz⟩)
  · exact (no_two_matched hc (Ne.symm hxy) hxz hyz (by rw [sxy, ← h2])
      (by rw [sxy, h1]) (by rw [mixed_symm hxy]; exact mxy) mxz).elim
  · exact (no_two_matched hc hxy hyz hxz h1 h2 mxy myz).elim
  · exact (no_two_matched hc hxy hyz hxz h1 h2 mxy myz).elim

/-- The block of `a` moved back by `t` blocks, modulo `n`. -/
def blockShift (n a t : ℕ) : ℕ := if t ≤ a then a - t else a + n - t

theorem blockShift_lt {n a t : ℕ} (ha : a < n) (ht : t < n) : blockShift n a t < n := by
  unfold blockShift; split_ifs <;> omega

theorem blockShift_invol {n a t : ℕ} (ha : a < n) (ht : t < n) :
    blockShift n a (blockShift n a t) = t := by
  unfold blockShift; split_ifs <;> omega

private theorem mod_of_lt_two {x n : ℕ} (h : x < 2 * n) :
    x % n = if x < n then x else x - n := by
  split_ifs with h'
  · exact Nat.mod_eq_of_lt h'
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem blockShift_add {n a k t : ℕ} (ha : a < n) (hk : k < n) (ht : t < n) :
    blockShift n ((a + k) % n) t = (blockShift n a t + k) % n := by
  have hb := blockShift_lt ha ht
  rw [mod_of_lt_two (x := a + k) (by omega), mod_of_lt_two (x := blockShift n a t + k) (by omega)]
  unfold blockShift at hb ⊢
  split_ifs at hb ⊢ <;> omega

/-- The block of a point moved forward by a multiple of the block length. -/
theorem block_gap {g n : ℕ} (hgn : g * n = 546) (hg : 0 < g) {p q : Fin 546}
    (hd : g ∣ gap p q) : q.val / g = (p.val / g + gap p q / g) % n := by
  have hq : q.val = (p.val + gap p q) % (g * n) := by
    have := shift_gap p q
    rw [hgn]
    exact (congrArg Fin.val this).symm
  obtain ⟨k, hk⟩ := hd
  rw [hq, Nat.mod_mul_right_div_self, hk, Nat.add_mul_div_left _ _ hg,
    Nat.mul_div_cancel_left _ hg]

/-- A pair of mixed differences from an apex of an `A`-free set whose
triangle could be monochromatic. -/
def Shape (c : ℕ → Fin 6) (A : Finset (Fin 6)) (t₁ t₂ : ℕ) : Prop :=
  0 < t₁ ∧ t₁ < 546 ∧ 0 < t₂ ∧ t₂ < 546 ∧ t₁ ≠ t₂ ∧
  Mixed 546 c t₁ ∧ Mixed 546 c t₂ ∧
  c t₁ ∉ A ∧ c (546 - t₁) ∉ A ∧ c t₂ ∉ A ∧ c (546 - t₂) ∉ A ∧
  c ((t₂ + 546 - t₁) % 546) ∉ A ∧ c (546 - (t₂ + 546 - t₁) % 546) ∉ A ∧
  edgeCol c t₁ = edgeCol c t₂ ∧ edgeCol c t₁ = edgeCol c ((t₂ + 546 - t₁) % 546)

/-- Every shape lies in `gℤ` and no translate of its block pattern lies
in `T0`. -/
def Marked (c : ℕ → Fin 6) (A : Finset (Fin 6)) (g n : ℕ) (T0 : Finset ℕ) : Prop :=
  ∀ t₁ t₂, Shape c A t₁ t₂ →
    g ∣ t₁ ∧ g ∣ t₂ ∧ ∀ a ∈ T0, (a + t₁ / g) % n ∈ T0 → (a + t₂ / g) % n ∉ T0

/-- The points of `X` whose block, moved back by `t` blocks, lies in `T0`. -/
def translate (X : Finset (Fin 546)) (g n : ℕ) (T0 : Finset ℕ) (t : ℕ) : Finset (Fin 546) :=
  X.filter fun y => blockShift n (y.val / g) t ∈ T0

private theorem apex_false {c : ℕ → Fin 6} {A : Finset (Fin 6)} {X : Finset (Fin 546)}
    (hX : Free c A X) {g n : ℕ} (hgn : g * n = 546) (hg : 0 < g) {T0 : Finset ℕ}
    (hM : Marked c A g n T0) {t : ℕ} (ht : t < n) {p q₁ q₂ : Fin 546}
    (hp : p ∈ translate X g n T0 t) (hq₁ : q₁ ∈ translate X g n T0 t)
    (hq₂ : q₂ ∈ translate X g n T0 t) (hpq₁ : p ≠ q₁) (hpq₂ : p ≠ q₂) (hq : q₁ ≠ q₂)
    (m₁ : Mixed 546 c (gap p q₁)) (m₂ : Mixed 546 c (gap p q₂))
    (e₁ : edgeCol c (gap p q₁) = edgeCol c (gap p q₂))
    (e₂ : edgeCol c (gap p q₁) = edgeCol c (gap q₁ q₂)) : False := by
  simp only [translate, Finset.mem_filter] at hp hq₁ hq₂
  have hpv := p.isLt
  have hq₁v := q₁.isLt
  have hq₂v := q₂.isLt
  have h12 : gap q₁ q₂ = (gap p q₂ + 546 - gap p q₁) % 546 := by unfold gap; omega
  have hne : gap p q₁ ≠ gap p q₂ := by
    intro h
    apply hq
    rw [← shift_gap p q₁, h, shift_gap]
  have f₁ := hX p hp.1 q₁ hq₁.1 hpq₁
  have f₂ := hX p hp.1 q₂ hq₂.1 hpq₂
  have f₃ := hX q₁ hq₁.1 q₂ hq₂.1 hq
  rw [h12] at f₃ e₂
  obtain ⟨d₁, d₂, hT⟩ := hM _ _ ⟨gap_pos hpq₁, gap_lt p q₁, gap_pos hpq₂, gap_lt p q₂, hne,
    m₁, m₂, f₁.1, f₁.2, f₂.1, f₂.2, f₃.1, f₃.2, e₁, e₂⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hgn; omega
    · exact h
  have hlt : ∀ y : ℕ, y < 546 → y / g < n := fun y hy =>
    (Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.mul_comm]; omega)
  have hb₁ := block_gap hgn hg d₁
  have hb₂ := block_gap hgn hg d₂
  rw [hb₁, blockShift_add (hlt _ hpv) (hlt _ (gap_lt p q₁)) ht] at hq₁
  rw [hb₂, blockShift_add (hlt _ hpv) (hlt _ (gap_lt p q₂)) ht] at hq₂
  exact hT _ hp.2 hq₁.2 hq₂.2

/-- A block translate of an `A`-free set has no monochromatic triangle, so
it has fewer than `ramseyBound r` points. -/
theorem translate_card_lt {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)} {r : ℕ}
    (hK : ((Finset.univ \ A).erase (c 546)).card ≤ r) {X : Finset (Fin 546)}
    (hX : Free c A X) {g n : ℕ} (hgn : g * n = 546) (hg : 0 < g) {T0 : Finset ℕ}
    (hM : Marked c A g n T0) {t : ℕ} (ht : t < n) :
    (translate X g n T0 t).card < ramseyBound r := by
  have hsub : translate X g n T0 t ⊆ X := Finset.filter_subset _ _
  apply finite_card_lt_of_triangle_free (triangleRamsey_ramseyBound r) Fin.valEmbedding
    (translate X g n T0 t) ((Finset.univ \ A).erase (c 546)) (fun x y => edgeCol c (gap x y)) hK
  · intro x hx y hy hxy
    have hf := hX x (hsub hx) y (hsub hy) hxy
    have hav := edgeCol_available hc (gap_pos hxy) (gap_lt x y)
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨hav.1, Finset.mem_univ _, ?_⟩
    rcases hav.2 with h | h
    · rw [← h]; exact hf.1
    · rw [← h]; exact hf.2
  · intro x hx y hy z hz hxy hyz hxz ⟨h1, h2⟩
    have sxy := edge_symm c hxy
    have syz := edge_symm c hyz
    have sxz := edge_symm c hxz
    rcases mono_split_apex hc hxy hyz hxz h1 h2 with ⟨m₁, m₂⟩ | ⟨m₁, m₂⟩ | ⟨m₁, m₂⟩
    · exact apex_false hX hgn hg hM ht hx hy hz hxy hxz hyz m₁ m₂ h2 h1
    · exact apex_false hX hgn hg hM ht hy hx hz (Ne.symm hxy) hyz hxz m₁ m₂
        (by rw [sxy, ← h1]) (by rw [sxy, h2])
    · exact apex_false hX hgn hg hM ht hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy m₁ m₂
        (by rw [sxz, syz, ← h2, h1]) (by rw [sxz, ← h2])

/-- Each point lies in `T0.card` of the `n` block translates. -/
theorem sum_translate_card (X : Finset (Fin 546)) {g n : ℕ} (hgn : g * n = 546) (hg : 0 < g)
    {T0 : Finset ℕ} (hT0 : ∀ a ∈ T0, a < n) :
    ∑ t ∈ Finset.range n, (translate X g n T0 t).card = X.card * T0.card := by
  simp only [translate, Finset.card_filter]
  rw [Finset.sum_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.card_filter]
  have hy : y.val / g < n :=
    (Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.mul_comm, hgn]; exact y.isLt)
  apply Finset.card_nbij' (blockShift n (y.val / g)) (blockShift n (y.val / g))
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro a ha
    have ha' := hT0 a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (blockShift_lt hy ha'), ?_⟩
    rw [blockShift_invol hy ha']
    exact ha
  · intro t ht
    exact blockShift_invol hy (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
  · intro a ha
    exact blockShift_invol hy (hT0 a ha)

/-- The marked-translate capacity bound. -/
theorem cap_marks {c : ℕ → Fin 6} (hc : Proper 546 c) {A : Finset (Fin 6)} {r : ℕ}
    (hK : ((Finset.univ \ A).erase (c 546)).card ≤ r) {g n : ℕ} (hgn : g * n = 546)
    {T0 : Finset ℕ} (hT0 : ∀ a ∈ T0, a < n) (hM : Marked c A g n T0) {m : ℕ}
    (hm : n * (ramseyBound r - 1) < (m + 1) * T0.card) : Cap c A m := by
  intro X hX
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at hgn; omega
    · exact h
  have hle : ∑ t ∈ Finset.range n, (translate X g n T0 t).card ≤ n * (ramseyBound r - 1) := by
    have := Finset.sum_le_card_nsmul (Finset.range n) (fun t => (translate X g n T0 t).card)
      (ramseyBound r - 1) (fun t ht => by
        have := translate_card_lt hc hK hX hgn hg hM (Finset.mem_range.mp ht)
        omega)
    simpa only [Finset.card_range, smul_eq_mul] using this
  rw [sum_translate_card X hgn hg hT0] at hle
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (hle.trans_lt hm))

end ClassicalSchur.FreeSetCapacity
