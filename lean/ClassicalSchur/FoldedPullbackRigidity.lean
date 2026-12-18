/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Core
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-! The rigidity argument from
`docs/audits/s6-early-witness-2026-12-17/pullback-rigidity.md`. -/
namespace ClassicalSchur.FoldedPullback

/-- Two elements have the same folded label when one is the other up to sign. -/
def SameLabel {G : Type*} [AddCommGroup G] (a b : G) : Prop := a = b ∨ a = -b

/-- A folded sum allows a separate sign choice on each of its inputs. -/
def SignedSum {G : Type*} [AddCommGroup G] (a b z : G) : Prop :=
  SameLabel z (a + b) ∨ SameLabel z (b - a)

section AddCommGroup
variable {G : Type*} [AddCommGroup G]

private theorem sameLabel_symm {a b : G} (h : SameLabel a b) : SameLabel b a := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, neg_neg])

private theorem sameLabel_trans {a b c : G} (h : SameLabel a b) (h' : SameLabel b c) :
    SameLabel a c := by
  rcases h with h | h <;> rcases h' with h' | h' <;>
    simp only [SameLabel, h, h', neg_neg, true_or, or_true]

private theorem signedSum_replace {a b a' b' z : G}
    (ha : SameLabel a a') (hb : SameLabel b b') (h : SignedSum a b z) :
    SignedSum a' b' z := by
  rcases ha with h | h <;> rcases hb with h' | h' <;> subst a <;> subst b
  · exact ‹SignedSum a' b' z›
  · have e₁ : a' + -b' = -(b' - a') := by abel
    have e₂ : -b' - a' = -(a' + b') := by abel
    simpa only [SignedSum, SameLabel, e₁, e₂, neg_neg, or_comm] using h
  · have e₁ : -a' + b' = b' - a' := by abel
    have e₂ : b' - -a' = a' + b' := by abel
    simpa only [SignedSum, e₁, e₂, or_comm] using h
  · have e₁ : -a' + -b' = -(a' + b') := by abel
    have e₂ : -b' - -a' = -(b' - a') := by abel
    simpa only [SignedSum, SameLabel, e₁, e₂, neg_neg, or_comm] using h

private theorem eq_add_or_eq_sub {a z : G} {i j : ℕ} (hij : i ≤ j)
    (h : SignedSum (i • a) (j • a) z) :
    SameLabel z ((i + j) • a) ∨ SameLabel z ((j - i) • a) := by
  have e : j • a - i • a = (j - i) • a :=
    by simpa only [sub_eq_add_neg] using (sub_nsmul a hij).symm
  simpa only [SignedSum, add_nsmul, e] using h

private theorem sum_eq_zero_of_folded_step {r d : G} (hd : d ≠ 0)
    (h : SameLabel (r + d) r) : r + r + d = 0 := by
  rcases h with h | h
  · exact (hd (add_left_cancel (h.trans (add_zero r).symm))).elim
  · calc
      r + r + d = (r + d) + r := by abel
      _ = 0 := by rw [h, neg_add_cancel]

/-- Preserving every in-range signed sum forces a multiplier on folded
labels. The distinctness condition rules out a monochromatic double at 2. -/
theorem sameLabel_nsmul {m : ℕ} (z : ℕ → G) (hm : 4 ≤ m)
    (hne : ∀ i, 0 < i → i ≤ m → z i ≠ 0)
    (hsum : ∀ i j, 0 < i → 0 < j → i + j ≤ m → SignedSum (z i) (z j) (z (i + j)))
    (h24 : ¬ SameLabel (z 2) (z 4)) :
    ∀ i, 0 < i → i ≤ m → SameLabel (z i) (i • z 1) := by
  let a := z 1
  have double (i : ℕ) (hi : 0 < i) (hib : i + i ≤ m) :
      SameLabel (z (i + i)) (z i + z i) := by
    rcases hsum i i hi hi hib with h | h
    · exact h
    · have hz : z (i + i) = 0 := by simpa [SameLabel] using h
      exact (hne _ (by omega) hib hz).elim
  have h1 : SameLabel (z 1) (1 • a) := by simp [SameLabel, a]
  have h2 : SameLabel (z 2) (2 • a) := by
    simpa [two_nsmul, a] using double 1 (by decide) (by omega)
  have h4 : SameLabel (z 4) (4 • a) := by
    have h := double 2 (by decide) (by omega)
    have e : (2 : ℕ) • a + (2 : ℕ) • a = 4 • a := by rw [← add_nsmul]
    rcases h2 with h2 | h2
    · simpa [h2, e] using h
    · have en : -((2 : ℕ) • a) + -((2 : ℕ) • a) = -((4 : ℕ) • a) := by
        rw [← neg_add, e]
      have h' : SameLabel (z 4) (-((4 : ℕ) • a)) := by simpa [h2, en] using h
      simpa [SameLabel, or_comm] using h'
  have nn (i : ℕ) (hi : 0 < i) (hib : i ≤ m) (h : SameLabel (z i) (i • a)) :
      i • a ≠ 0 := by
    intro hz
    apply hne i hi hib
    simpa [SameLabel, hz] using h
  have ha2 := nn 2 (by decide) (by omega) h2
  have ha4 := nn 4 (by decide) hm h4
  have difference (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (hij : i ≤ j) (hb : i + j ≤ m)
      (hzi : SameLabel (z i) (i • a)) (hzj : SameLabel (z j) (j • a))
      (hn : ¬ SameLabel (z (i + j)) ((i + j) • a)) :
      SameLabel (z (i + j)) ((j - i) • a) :=
    (eq_add_or_eq_sub hij (signedSum_replace hzi hzj (hsum i j hi hj hb))).resolve_left hn
  have h3 : SameLabel (z 3) (3 • a) := by
    by_contra hn
    have h3' : SameLabel (z 3) (1 • a) := difference 1 2 (by decide) (by decide)
      (by decide) (by omega) h1 h2 hn
    have hf := signedSum_replace h1 h3' (hsum 1 3 (by decide) (by decide) hm)
    rcases hf with hf | hf
    · apply h24
      exact sameLabel_trans h2 (sameLabel_symm (by simpa [two_nsmul] using hf))
    · have hz : z 4 = 0 := by simpa [SameLabel] using hf
      exact hne 4 (by decide) hm hz
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj hjm
    change SameLabel (z j) (j • a)
    by_cases hj4 : j ≤ 4
    · obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      all_goals assumption
    by_contra hn
    have prev (i : ℕ) (hi : 0 < i) (hij : i ≤ j - i) (hzi : SameLabel (z i) (i • a)) :
        SameLabel (z j) ((j - 2 * i) • a) := by
      have hii : i + (j - i) = j := by omega
      have hn' : ¬ SameLabel (z (i + (j - i))) ((i + (j - i)) • a) := by simpa [hii] using hn
      simpa only [hii, show j - i - i = j - 2 * i by omega] using
        difference i (j - i) hi (by omega) hij (by omega) hzi
          (ih _ (by omega) (by omega) (by omega)) hn'
    have h₂ : SameLabel ((j - 2) • a) ((j - 4) • a) :=
      sameLabel_trans (sameLabel_symm (prev 1 (by decide) (by omega) h1))
        (prev 2 (by decide) (by omega) h2)
    have next (i : ℕ) (hi : i + 2 ≤ j) : (j - i) • a = (j - (i + 2)) • a + 2 • a := by
      rw [← add_nsmul, show j - (i + 2) + 2 = j - i by omega]
    rw [next 2 (by omega)] at h₂
    have e₂ := sum_eq_zero_of_folded_step ha2 h₂
    by_cases hj5 : j = 5
    · subst j
      apply ha4
      simpa [show (5 : ℕ) - 4 = 1 by decide, ← two_nsmul, ← add_nsmul, ← mul_nsmul] using e₂
    have h₃ : SameLabel ((j - 4) • a) ((j - 6) • a) :=
      sameLabel_trans (sameLabel_symm (prev 2 (by decide) (by omega) h2))
        (prev 3 (by decide) (by omega) h3)
    rw [next 4 (by omega)] at h₃
    have e₃ := sum_eq_zero_of_folded_step ha2 h₃
    rw [next 4 (by omega)] at e₂
    apply ha4
    calc
      4 • a = ((j - 6) • a + 2 • a + ((j - 6) • a + 2 • a) + 2 • a) -
          ((j - 6) • a + (j - 6) • a + 2 • a) := by abel
      _ = 0 := by rw [e₂, e₃, sub_self]

end AddCommGroup

/-- For the length-161 pullback in the group of order 546, a signed-sum
map with distinct labels at 2 and 4 is a multiplier whose residues are
nonzero throughout the pullback interval. -/
theorem foldedMultiplier546 (z : ℕ → ZMod 546)
    (hne : ∀ i, 0 < i → i ≤ 161 → z i ≠ 0)
    (hsum : ∀ i j, 0 < i → 0 < j → i + j ≤ 161 → SignedSum (z i) (z j) (z (i + j)))
    (h24 : ¬ SameLabel (z 2) (z 4)) :
    ∃ u : ℕ, u < 546 ∧ Nat.gcd 546 u ≤ 3 ∧
      ∀ i, 0 < i → i ≤ 161 →
        0 < u * i % 546 ∧ MixedPairCore.rep 546 (z i).val = Reflection546.p u i := by
  have h := sameLabel_nsmul z (by decide) hne hsum h24
  let u := (z 1).val
  have hu : (u : ZMod 546) = z 1 := ZMod.natCast_zmod_val _
  have hord : 161 < addOrderOf (z 1) := by
    by_contra hn
    have hp := addOrderOf_pos (z 1)
    have hfold := h _ hp (by omega)
    exact hne _ hp (by omega) (by simpa only [SameLabel, addOrderOf_nsmul_eq_zero, neg_zero, or_self] using hfold)
  have hg : Nat.gcd 546 u ≤ 3 := by
    rw [← hu, ZMod.addOrderOf_coe u (by decide)] at hord
    have hd := Nat.mul_div_le 546 (Nat.gcd 546 u)
    by_contra hn
    have hle := Nat.mul_le_mul (show 4 ≤ Nat.gcd 546 u by omega)
      (show 162 ≤ 546 / Nat.gcd 546 u by omega)
    omega
  refine ⟨u, ZMod.val_lt _, hg, ?_⟩
  intro i hi hib
  have hcast : i • z 1 = ((u * i : ℕ) : ZMod 546) := by rw [← hu, nsmul_eq_mul, Nat.cast_mul, mul_comm]
  have hf := h i hi hib
  rw [hcast] at hf
  have hn : ((u * i : ℕ) : ZMod 546) ≠ 0 := by
    intro hz
    exact hne _ hi hib (by simpa [SameLabel, hz] using hf)
  have hp : 0 < u * i % 546 := by
    by_contra hh
    apply hn
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  refine ⟨hp, ?_⟩
  rcases hf with he | he
  · rw [he, ZMod.val_natCast]
    rfl
  · let : NeZero (((u * i : ℕ) : ZMod 546)) := ⟨hn⟩
    have hr := Nat.mod_lt (u * i) (by decide : 0 < 546)
    rw [he, ZMod.val_neg_of_ne_zero, ZMod.val_natCast]
    simp only [Reflection546.p, MixedPairCore.pull, MixedPairCore.rep]
    rw [show 546 - (546 - u * i % 546) = u * i % 546 by omega, Nat.min_comm]

end ClassicalSchur.FoldedPullback
