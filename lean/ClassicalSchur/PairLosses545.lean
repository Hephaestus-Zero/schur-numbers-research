/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.PairTrace545

/-!
# Pair-colour loss certificates

A cut records whether a site has a specified colour. To force a site into
the pair, the checker rules out each outside colour using a previous
decision or disjoint fixed-site blockers. A branch closes by a
two-colour trace or by a monochromatic sum on sites of known colour.
-/

namespace ClassicalSchur.Locked545

/-- In `force x bits next`, block `d` has `30 * q` bits and records the
charges for assigning colour `d` to `x`, in low-to-high order. -/
inductive PairCase where
  | done (t : PairTrace)
  | mono (x y : ℕ)
  | clash (x y : ℕ) (d : Fin 6)
  | force (x bits : ℕ) (next : PairCase)
  | cut (x : ℕ) (d : Fin 6) (yes no : PairCase)

private def addCaseSite (M : ℕ → ℕ) (d : Fin 6) (x : ℕ) (j : ℕ) : ℕ :=
  if j == d.val then M j ||| (1 <<< x) else M j

/-- A sum whose three sites are all marked, allowing repeated summands. -/
def checkSum (S x y : ℕ) : Bool :=
  decide (0 < x ∧ 0 < y ∧ x + y ≤ 546) &&
    S.testBit x && S.testBit y && S.testBit (x + y)

/-- S records sites forced into the pair. YES and NO record individual
colour decisions made on the current branch. -/
def checkPairCase (p a b q : ℕ) : PairCase → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Bool
  | .done t, S, _, _ => S.testBit 546 && checkPairTrace S t (1 <<< 546) 0
  | .mono x y, S, _, _ => a == b && checkSum S x y
  | .clash x y d, _, YES, _ => checkSum (YES d.val) x y
  | .force x bits next, S, YES, NO =>
    decide (1 ≤ x ∧ x ≤ 546) &&
      (((List.range 6).all fun d =>
        d == a || d == b || (NO d).testBit x ||
          lossPack p (YES d ||| (1 <<< x)) d q (bits >>> (30 * q * d)) 0) &&
        checkPairCase p a b q next (S ||| (1 <<< x)) YES NO)
  | .cut x d yes no, S, YES, NO =>
    decide (1 ≤ x ∧ x ≤ 546) &&
      (checkPairCase p a b q yes S (addCaseSite YES d x) NO &&
        checkPairCase p a b q no S YES (addCaseSite NO d x))

private theorem markedSite_add {P : ℕ → Prop} {S x : ℕ}
    (hS : ∀ i, S.testBit i = true → P i) (hx : P x) :
    ∀ i, (S ||| (1 <<< x)).testBit i = true → P i := by
  intro i hi
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq] at hi
  rcases hi with hi | rfl
  · exact hS i hi
  · exact hx

private theorem addCaseSite_sound {P : Fin 6 → ℕ → Prop} {M : ℕ → ℕ} {d : Fin 6} {x : ℕ}
    (hM : ∀ (j : Fin 6) i, (M j.val).testBit i = true → P j i) (hx : P d x) :
    ∀ (j : Fin 6) i, (addCaseSite M d x j.val).testBit i = true → P j i := by
  intro j
  unfold addCaseSite
  split
  · rename_i he
    have : j = d := Fin.ext (beq_iff_eq.mp he)
    subst j
    exact markedSite_add (hM d) hx
  · exact hM j

private theorem checkSum_sound {v : ℕ → Fin 6} {d : Fin 6} {S x y : ℕ}
    (hv : SchurColoring 546 v) (hS : ∀ i, S.testBit i = true → v i = d)
    (h : checkSum S x y = true) : False := by
  simp only [checkSum, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx, hy, hxy⟩, h₁⟩, h₂⟩, h₃⟩ := h
  exact hv x y hx hy hxy ((hS x h₁).trans (hS y h₂).symm)
    ((hS (x + y) h₃).trans (hS x h₁).symm)

private theorem checkPairCase_aux {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) {a b : Fin 6} {q : ℕ} {c : PairCase}
    (hsmall : ∀ d : Fin 6, d ≠ a → d ≠ b →
      (changedFixedSitesOf K (π ∘ w) v (π d)).card < q) :
    ∀ (S : ℕ) (YES NO : ℕ → ℕ),
      (∀ x, S.testBit x = true → v x = π a ∨ v x = π b) →
      (∀ (d : Fin 6) x, (YES d.val).testBit x = true → v x = π d) →
      (∀ (d : Fin 6) x, (NO d.val).testBit x = true → v x ≠ π d) →
      checkPairCase (pack K) a.val b.val q c S YES NO = true → False := by
  induction c with
  | done t =>
    intro S YES NO hS _ _ hc
    rw [checkPairCase, Bool.and_eq_true] at hc
    exact checkPairTrace_sound hv hc.1 hS hc.2
  | mono x y =>
    intro S _ _ hS _ _ hc
    rw [checkPairCase, Bool.and_eq_true, beq_iff_eq] at hc
    have he : a = b := Fin.ext hc.1
    subst b
    exact checkSum_sound hv (fun i hi ↦ (hS i hi).elim id id) hc.2
  | clash x y d =>
    intro _ YES _ _ hY _ hc
    exact checkSum_sound hv (hY d) hc
  | cut x d yes no ihy ihn =>
    intro S YES NO hS hY hN hc
    simp only [checkPairCase, Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    by_cases hd : v x = π d
    · exact ihy S _ NO hS (addCaseSite_sound hY hd) hN hc.1
    · exact ihn S YES _ hS hY (addCaseSite_sound hN hd) hc.2
  | force x bits next ih =>
    intro S YES NO hS hY hN hc
    simp only [checkPairCase, Bool.and_eq_true] at hc
    obtain ⟨_, hc⟩ := hc
    apply ih _ YES NO _ hY hN hc.2
    apply markedSite_add hS
    obtain ⟨d, hd⟩ := π.surjective (v x)
    have hx := List.all_eq_true.mp hc.1 d.val (List.mem_range.mpr d.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq] at hx
    rcases hx with ((ha | hb) | hn) | hp
    · exact Or.inl (hd.symm.trans (congrArg π (Fin.ext ha)))
    · exact Or.inr (hd.symm.trans (congrArg π (Fin.ext hb)))
    · exact (hN d x hn hd.symm).elim
    · by_cases ha : d = a
      · exact Or.inl (hd.symm.trans (congrArg π ha))
      by_cases hb : d = b
      · exact Or.inr (hd.symm.trans (congrArg π hb))
      have hl := lossPack_sound hk hw hv π (markedSite_add (hY d) hd.symm) hp
      exact (not_le_of_gt (hsmall d ha hb) hl).elim

theorem checkPairCase_sound {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) {a b : Fin 6} {q : ℕ} {c : PairCase}
    (hsmall : ∀ d : Fin 6, d ≠ a → d ≠ b →
      (changedFixedSitesOf K (π ∘ w) v (π d)).card < q)
    (h : checkPairCase (pack K) a.val b.val q c 0 (fun _ => 0) (fun _ => 0) = true) :
    False := by
  exact checkPairCase_aux hk hw hv π (c := c) hsmall 0 (fun _ => 0) (fun _ => 0)
    (by simp) (by simp) (by simp) h

/-- For a single exempt colour, the terminal site starts in the palette. -/
theorem checkTerminalCase_sound {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) {a : Fin 6} {q : ℕ} {c : PairCase}
    (ha : v 546 = π a)
    (hsmall : ∀ d : Fin 6, d ≠ a → (changedFixedSitesOf K (π ∘ w) v (π d)).card < q)
    (h : checkPairCase (pack K) a.val a.val q c (1 <<< 546) (fun _ => 0) (fun _ => 0) = true) :
    False := by
  refine checkPairCase_aux hk hw hv π (a := a) (b := a) (q := q) (c := c)
    (fun d hd _ ↦ hsmall d hd) (1 <<< 546) (fun _ => 0) (fun _ => 0) ?_ (by simp) (by simp) h
  have hseed := markedSite_add (P := fun i ↦ v i = π a) (S := 0) (x := 546) (by simp) ha
  rw [Nat.zero_or] at hseed
  exact fun i hi ↦ Or.inl (hseed i hi)

/-- Every pair is tested, even if a row omits an entry or repeats a key. -/
def checkPairRow (K : List ℕ) (q : ℕ) (row : List (ℕ × ℕ × PairCase)) : Bool :=
  (List.range 6).all fun a => (List.range 6).all fun b =>
    decide (b ≤ a) || row.any fun t =>
      t.1 == a && t.2.1 == b &&
      checkPairCase (pack K) a b q t.2.2 0 (fun _ => 0) (fun _ => 0)

def PairLossRow (K : List ℕ) (q : ℕ) : Prop :=
  ∀ a b : Fin 6, a < b → ∃ c,
    checkPairCase (pack K) a.val b.val q c 0 (fun _ => 0) (fun _ => 0) = true

theorem checkPairRow_sound {K : List ℕ} {q : ℕ} {row : List (ℕ × ℕ × PairCase)}
    (h : checkPairRow K q row = true) : PairLossRow K q := by
  intro a b hab
  have ha := List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hb
  obtain ⟨c, _, hc⟩ := hb.resolve_left (not_le.mpr hab)
  rw [Bool.and_eq_true] at hc
  exact ⟨c.2.2, hc.2⟩

/-- If no pair contains all source labels losing at least `q` fixed sites,
at least three distinct source labels reach that threshold. -/
theorem count_pair_losses {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (π : Equiv.Perm (Fin 6))
    (h : ∀ a b : Fin 6, a < b → (∀ d : Fin 6, d ≠ a → d ≠ b →
      (changedFixedSitesOf K (π ∘ w) v (π d)).card < q) → False) :
    3 ≤ (changedSourceLabelsAtLeast K q (π ∘ w) v).card := by
  by_contra! hcard
  obtain ⟨U, hsub, _, hU⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (changedSourceLabelsAtLeast K q (π ∘ w) v))
    (Nat.le_of_lt_succ hcard) (show 2 ≤ (Finset.univ : Finset (Fin 6)).card by simp)
  have hR : (U.image π.symm).card = 2 := by
    simpa only [Finset.card_image_of_injective _ π.symm.injective] using hU
  obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hR
  have hsmall (d : Fin 6) (ha : d ≠ a) (hb : d ≠ b) :
      (changedFixedSitesOf K (π ∘ w) v (π d)).card < q := by
    by_contra! hq
    have hd : d ∈ U.image π.symm := Finset.mem_image.mpr
      ⟨π d, hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩), π.symm_apply_apply d⟩
    simp [hpair, ha, hb] at hd
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact h a b hlt hsmall
  · exact h b a hgt fun d hb ha ↦ hsmall d ha hb

theorem PairLossRow.count {K : List ℕ} {q : ℕ} {w v : ℕ → Fin 6}
    (h : PairLossRow K q) (hk : K ∈ cores) (hw : Completes K w)
    (hv : SchurColoring 546 v) (π : Equiv.Perm (Fin 6)) :
    3 ≤ (changedSourceLabelsAtLeast K q (π ∘ w) v).card := by
  apply count_pair_losses π
  intro a b hab hsmall
  obtain ⟨c, hc⟩ := h a b hab
  exact checkPairCase_sound hk hw hv π hsmall hc

end ClassicalSchur.Locked545
