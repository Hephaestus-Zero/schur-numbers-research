/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-!
# Projection to multiples in a Schur colouring

Fix the colours off the multiples of `d`. For `0 < d`, filling the multiples
with a word on `[1, N / d]` preserves properness exactly when the word is
proper and avoids the colours forbidden by mixed triples. Such a triple has
one multiple and two nonmultiples. The same witnesses can force a pair of
multiples to block a colour at `N + 1`.

Adapted from `schur-numbers`, commit `4f1a4ff1e51f3f5c86051d636aa7433d3daa4157`.
The final section implements task 3 of `docs/classical-schur-s6/universal-obstruction.md`
and the independent pair rule in `docs/audits/s6-early-witness-2026-12-17/bans.md`
in that repository.
-/

namespace ClassicalSchur.MultipleProjection

variable {k N d : ℕ} {outside g f : ℕ → Fin k}

/-- The fixed sites within `[1, N]`. -/
def nonmultiples (N d : ℕ) : Set ℕ :=
  {x | 0 < x ∧ x ≤ N ∧ ¬ d ∣ x}

/-- Fill the multiples of `d` using the colour of their quotient. -/
def fill (d : ℕ) (outside g : ℕ → Fin k) (x : ℕ) : Fin k :=
  if d ∣ x then g (x / d) else outside x

@[simp] theorem fill_mul (hd : 0 < d) (i : ℕ) : fill d outside g (d * i) = g i := by
  simp [fill, Nat.mul_div_cancel_left i hd]

theorem fill_eqOn : Set.EqOn (fill d outside g) outside (nonmultiples N d) := by
  intro x hx
  exact ite_eq_right hx.2.2

/-- Two fixed sites of a colour with sum or difference `m` forbid that colour
at `m`. The sum case permits a repeated summand. -/
def PairWitness (S : Set ℕ) (outside : ℕ → Fin k) (m : ℕ) (c : Fin k) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S,
    outside x = c ∧ outside y = c ∧ (x + y = m ∨ x + m = y)

/-- A witness drawn from the fixed nonmultiples. -/
def OutsideWitness (N d : ℕ) (outside : ℕ → Fin k) (m : ℕ) (c : Fin k) : Prop :=
  PairWitness (nonmultiples N d) outside m c

/-- If any two entries of `x + y = z` are multiples of `d`, so is the third. -/
theorem two_multiples {x y : ℕ} :
    (d ∣ x → d ∣ y → d ∣ x + y) ∧
    (d ∣ x → d ∣ x + y → d ∣ y) ∧
    (d ∣ y → d ∣ x + y → d ∣ x) :=
  ⟨Nat.dvd_add, fun hx => (Nat.dvd_add_iff_right hx).mpr,
    fun hy => (Nat.dvd_add_iff_left hy).mpr⟩

/-- A proper filling cannot use a witnessed colour at an in-range site. -/
theorem not_pairWitness (hf : SchurColoring N f) {S : Set ℕ} (hS : S ⊆ Set.Icc 1 N)
    (hfixed : Set.EqOn f outside S) {m : ℕ}
    (hm : 0 < m) (hmN : m ≤ N) : ¬ PairWitness S outside m (f m) := by
  rintro ⟨x, hx, y, hy, hxc, hyc, heq⟩
  have hxf := (hfixed hx).trans hxc
  have hyf := (hfixed hy).trans hyc
  rcases heq with hsum | hdiff
  · exact hf x y (hS hx).1 (hS hy).1 (by simpa only [hsum] using hmN) (hxf.trans hyf.symm)
      ((congrArg f hsum).trans hxf.symm)
  · exact hf x m (hS hx).1 hm (by simpa only [hdiff] using (hS hy).2) hxf
      ((congrArg f hdiff).trans (hyf.trans hxf.symm))

/-- In particular a proper filling avoids all witnesses from fixed nonmultiples. -/
theorem not_outsideWitness (hf : SchurColoring N f)
    (hfixed : Set.EqOn f outside (nonmultiples N d)) {m : ℕ}
    (hm : 0 < m) (hmN : m ≤ N) : ¬ OutsideWitness N d outside m (f m) :=
  not_pairWitness (S := nonmultiples N d) hf (fun _ hx => ⟨hx.1, hx.2.1⟩) hfixed hm hmN

/-- Properness of the filled word is characterized by the Schur condition on
the quotient word and absence of monochromatic mixed triples. -/
theorem schurColoring_fill_iff (hd : 0 < d)
    (houtside : ∀ x ∈ nonmultiples N d, ∀ y ∈ nonmultiples N d,
      x + y ∈ nonmultiples N d → outside x = outside y → outside (x + y) ≠ outside x) :
    SchurColoring N (fill d outside g) ↔
      SchurColoring (N / d) g ∧
        ∀ i, 0 < i → i ≤ N / d → ¬ OutsideWitness N d outside (d * i) (g i) := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · simpa only [fill_mul hd] using hf.dilate hd
    · intro i hi hiN
      have hmN : d * i ≤ N := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd).mp hiN
      simpa only [fill_mul hd] using
        not_outsideWitness hf fill_eqOn (Nat.mul_pos hd hi) hmN
  · rintro ⟨hg, havoid⟩ x y hx hy hxy hsame hsum
    have noWitness (m : ℕ) (hm : 0 < m) (hmN : m ≤ N) (hdiv : d ∣ m) :
        ¬ OutsideWitness N d outside m (fill d outside g m) := by
      obtain ⟨i, rfl⟩ := hdiv
      have hiN : i ≤ N / d := by
        apply (Nat.le_div_iff_mul_le hd).mpr
        rwa [mul_comm]
      simpa only [fill_mul hd] using havoid i (Nat.pos_of_mul_pos_left hm) hiN
    have outside_of_not_dvd {a : ℕ} (ha : 0 < a) (haN : a ≤ N) (hdiv : ¬ d ∣ a) :
        a ∈ nonmultiples N d := ⟨ha, haN, hdiv⟩
    by_cases hdx : d ∣ x
    · by_cases hdy : d ∣ y
      · obtain ⟨i, rfl⟩ := hdx
        obtain ⟨j, rfl⟩ := hdy
        have hij : i + j ≤ N / d := by
          apply (Nat.le_div_iff_mul_le hd).mpr
          rwa [mul_comm, mul_add]
        rw [← mul_add] at hsum
        simp only [fill_mul hd] at hsame hsum
        exact hg i j (Nat.pos_of_mul_pos_left hx) (Nat.pos_of_mul_pos_left hy) hij hsame hsum
      · have hy' := outside_of_not_dvd hy (by omega) hdy
        have hs' := outside_of_not_dvd (by omega) hxy
          (fun hs => hdy (two_multiples.2.1 hdx hs))
        refine noWitness x hx (by omega) hdx ⟨y, hy', x + y, hs', ?_, ?_, Or.inr (add_comm y x)⟩
        · exact (fill_eqOn hy').symm.trans hsame.symm
        · exact (fill_eqOn hs').symm.trans hsum
    · have hx' := outside_of_not_dvd hx (by omega) hdx
      by_cases hdy : d ∣ y
      · have hs' := outside_of_not_dvd (by omega) hxy
          (fun hs => hdx (two_multiples.2.2 hdy hs))
        refine noWitness y hy (by omega) hdy ⟨x, hx', x + y, hs', ?_, ?_, Or.inr rfl⟩
        · exact (fill_eqOn hx').symm.trans hsame
        · exact (fill_eqOn hs').symm.trans (hsum.trans hsame)
      · have hy' := outside_of_not_dvd hy (by omega) hdy
        by_cases hds : d ∣ x + y
        · refine noWitness (x + y) (by omega) hxy hds ⟨x, hx', y, hy', ?_, ?_, Or.inl rfl⟩
          · exact (fill_eqOn hx').symm.trans hsum.symm
          · exact (fill_eqOn hy').symm.trans (hsame.symm.trans hsum.symm)
        · have hs' := outside_of_not_dvd (by omega) hxy hds
          exact houtside x hx' y hy' hs'
            ((fill_eqOn hx').symm.trans (hsame.trans (fill_eqOn hy')))
            ((fill_eqOn hs').symm.trans (hsum.trans (fill_eqOn hx')))

/-- If a partial colouring rules out all other colours at both terms of a
pair adding to `N + 1`, their common colour is absent at `N + 1`. -/
theorem forced_pair_blocks (hf : SchurColoring (N + 1) f) {S : Set ℕ}
    (hS : S ⊆ Set.Icc 1 N) (hfixed : Set.EqOn f outside S) {a b : ℕ} {c : Fin k}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = N + 1)
    (hforceA : ∀ c' ≠ c, PairWitness S outside a c')
    (hforceB : ∀ c' ≠ c, PairWitness S outside b c') : f (N + 1) ≠ c := by
  have hprefix : SchurColoring N f := hf.mono (Nat.le_succ N)
  have hfa : f a = c := by
    by_contra hne
    exact not_pairWitness hprefix hS hfixed ha (by omega) (hforceA _ hne)
  have hfb : f b = c := by
    by_contra hne
    exact not_pairWitness hprefix hS hfixed hb (by omega) (hforceB _ hne)
  intro hfc
  exact hf a b ha hb hsum.le (hfa.trans hfb.symm)
    ((congrArg f hsum).trans (hfc.trans hfa.symm))

/-- For a divisible target `N + 1`, complementary quotient indices form a
pair of multiples summing to the target. If each colour has such a forced
pair, the fixed sites cannot extend to a proper colouring of `[1, N + 1]`. -/
theorem no_extension_of_forced_pairs (hd : 0 < d) (hdiv : d ∣ N + 1)
    (hpairs : ∀ c : Fin k, ∃ i j, 0 < i ∧ 0 < j ∧ i + j = N / d + 1 ∧
      (∀ c' ≠ c, OutsideWitness N d outside (d * i) c') ∧
      (∀ c' ≠ c, OutsideWitness N d outside (d * j) c')) :
    ¬ ∃ f, SchurColoring (N + 1) f ∧ Set.EqOn f outside (nonmultiples N d) := by
  rintro ⟨f, hf, hfixed⟩
  obtain ⟨i, j, hi, hj, hij, hforceI, hforceJ⟩ := hpairs (f (N + 1))
  have hsum : d * i + d * j = N + 1 := by
    rw [← mul_add, hij, ← Nat.succ_div_of_dvd hdiv, mul_comm, Nat.div_mul_cancel hdiv]
  exact forced_pair_blocks (S := nonmultiples N d) hf (fun _ hx => ⟨hx.1, hx.2.1⟩) hfixed
    (Nat.mul_pos hd hi) (Nat.mul_pos hd hj)
    hsum hforceI hforceJ rfl

/-- If `x`, `M - x`, and a smaller positive `y` all use `c`, both `x - y`
and its reflection about `M / 2` avoid `c`. -/
theorem colour_ne_sub_and_reflection {M x y : ℕ} {c : Fin k}
    (hf : SchurColoring (M - 1) f) (hy : 0 < y) (hyx : y < x) (hxM : x < M)
    (hx : f x = c) (hr : f (M - x) = c) (hyc : f y = c) :
    f (x - y) ≠ c ∧ f (M - (x - y)) ≠ c := by
  constructor
  · intro hsub
    apply hf y (x - y) hy (by omega) (by omega) (hyc.trans hsub.symm)
    rw [show y + (x - y) = x by omega, hx, hyc]
  · intro hreflection
    apply hf y (M - x) hy (by omega) (by omega) (hyc.trans hr.symm)
    rw [show y + (M - x) = M - (x - y) by omega, hreflection, hyc]

/-! ## Independent blockers -/

/-- For each colour other than `c`, block the next site and both members of
a pair summing to it. The pairs witnessing the three bans can be unrelated.
The two members `a` and `b` may coincide. -/
theorem no_extension_of_three_witnesses {S : Set ℕ} (hS : S ⊆ Set.Icc 1 N)
    {a b : ℕ} {c : Fin k} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = N + 1)
    (hw : ∀ d ≠ c, PairWitness S outside (N + 1) d ∧
      PairWitness S outside a d ∧ PairWitness S outside b d) :
    ¬ ∃ f, SchurColoring (N + 1) f ∧ Set.EqOn f outside S := by
  rintro ⟨f, hf, hfixed⟩
  have hne := forced_pair_blocks (c := c) hf hS hfixed ha hb hsum
    (fun d hd => (hw d hd).2.1) (fun d hd => (hw d hd).2.2)
  have hS' : S ⊆ Set.Icc 1 (N + 1) :=
    fun _ hx => ⟨(hS hx).1, (hS hx).2.trans (Nat.le_succ N)⟩
  exact not_pairWitness hf hS' hfixed (Nat.succ_pos N) le_rfl (hw _ hne).1

/-- The target itself cannot be an input of its blocker. A difference
witness uses the smaller site first, so either order of the input pair
is available. A sum witness may use a site twice. -/
def IndependentBlocker (S : Set ℕ) (outside : ℕ → Fin k) (s : ℕ) (d : Fin k) : Prop :=
  PairWitness (S \ {s}) outside s d

theorem IndependentBlocker.pairWitness {S : Set ℕ} {s : ℕ} {d : Fin k}
    (h : IndependentBlocker S outside s d) : PairWitness S outside s d := by
  obtain ⟨x, hx, y, hy, hp⟩ := h
  exact ⟨x, hx.1, y, hy.1, hp⟩

/-- The six-colour rule for arbitrary pins in `[1,545]`. For each of the
five colours other than `c`, pin a complementary pair and independent
blockers of both gap sites. At `t = 273` the forced pair is `273 + 273`. -/
theorem no_extension_of_independent_blockers545 {S : Set ℕ} (hS : S ⊆ Set.Icc 1 545)
    {outside : ℕ → Fin 6} {c : Fin 6} {t : ℕ} (ht : t ∈ Set.Icc 1 273)
    (hw : ∀ d ≠ c, (∃ x ∈ S, 546 - x ∈ S ∧ outside x = d ∧ outside (546 - x) = d) ∧
      IndependentBlocker S outside t d ∧ IndependentBlocker S outside (546 - t) d) :
    ¬ ∃ f, SchurColoring 546 f ∧ Set.EqOn f outside S := by
  obtain ⟨ht₁, ht₂⟩ := ht
  refine no_extension_of_three_witnesses (c := c) (a := t) (b := 546 - t) hS
    ht₁ (by omega) (by omega) ?_
  intro d hd
  obtain ⟨⟨x, hx, hy, hxc, hyc⟩, hleft, hright⟩ := hw d hd
  have hxle := (hS hx).2
  exact ⟨⟨x, hx, 546 - x, hy, hxc, hyc, Or.inl (by omega)⟩,
    hleft.pairWitness, hright.pairWitness⟩

/-- The exterior version restricts just the complementary pair. Since
13 divides 546, excluding multiples of 13 at `x` suffices for both sites. -/
theorem no_extension_of_exterior_blockers545 {S : Set ℕ} (hS : S ⊆ Set.Icc 1 545)
    {outside : ℕ → Fin 6} {c : Fin 6} {t : ℕ} (ht : t ∈ Set.Icc 1 273)
    (hw : ∀ d ≠ c, (∃ x ∈ S, ¬ 13 ∣ x ∧ 546 - x ∈ S ∧ outside x = d ∧ outside (546 - x) = d) ∧
      IndependentBlocker S outside t d ∧ IndependentBlocker S outside (546 - t) d) :
    ¬ ∃ f, SchurColoring 546 f ∧ Set.EqOn f outside S := by
  refine no_extension_of_independent_blockers545 (c := c) hS ht ?_
  intro d hd
  obtain ⟨⟨x, hx, _, hp⟩, hblock⟩ := hw d hd
  exact ⟨⟨x, hx, hp⟩, hblock⟩

end ClassicalSchur.MultipleProjection
