/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.LockedCovers545
import ClassicalSchur.LockedDistance545
import ClassicalSchur.OneStepExtension
import ClassicalSchur.UnitImageCert545

/-!
# Multiplication by units on the 545-site prefix

Multiplication modulo 546 preserves complementary pairs, including the
double at 273. It can break ordinary Schur triples through wraparound.
The five local tests therefore transport without a properness hypothesis.
For membership in one of the 23 patterns we require properness only of
the word for which membership is concluded.
-/

namespace ClassicalSchur.Locked545

/-- Pull back a colouring on the positive prefix by multiplication modulo 546. -/
def unitImage (u : ℕ) (w : ℕ → Fin 6) (i : ℕ) : Fin 6 := w (u * i % 546)

/-- A completion of a tracked pattern after a global colour permutation. -/
def InPatterns (w : ℕ → Fin 6) : Prop :=
  ∃ K ∈ cores, ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ w)

private theorem unit_mul_mod_pos {u i : ℕ} (hu : u.Coprime 546)
    (hi : 1 ≤ i) (hsmall : i ≤ 545) : 0 < u * i % 546 := by
  by_contra! hzero
  have hdiv := Nat.dvd_of_mod_eq_zero (show u * i % 546 = 0 by omega)
  have hiDiv := hu.symm.dvd_of_dvd_mul_left hdiv
  have := Nat.le_of_dvd (show 0 < i by omega) hiDiv
  omega

private theorem unit_mul_mod_complement {u a : ℕ} (hu : u.Coprime 546)
    (ha : 1 ≤ a) (ha' : a ≤ 545) :
    u * a % 546 + u * (546 - a) % 546 = 546 := by
  have hb := unit_mul_mod_pos hu (i := 546 - a) (by omega) (by omega)
  have haPos := unit_mul_mod_pos hu ha ha'
  have haLt := Nat.mod_lt (u * a) (by decide : 0 < 546)
  have hbLt := Nat.mod_lt (u * (546 - a)) (by decide : 0 < 546)
  have hsum : (u * a % 546 + u * (546 - a) % 546) % 546 = 0 := by
    rw [← Nat.add_mod, ← Nat.mul_add, show a + (546 - a) = 546 by omega]
    simp
  omega

/-- Every unit fixes the midpoint of the positive prefix. -/
theorem unitImage_apply_midpoint {u : ℕ} {w : ℕ → Fin 6} (hu : u.Coprime 546) :
    unitImage u w 273 = w 273 := by
  have h := unit_mul_mod_complement hu (a := 273) (by decide) (by decide)
  change u * 273 % 546 + u * 273 % 546 = 546 at h
  unfold unitImage
  rw [show u * 273 % 546 = 273 by omega]

/-- A modular inverse recovers each value of the original positive prefix. -/
theorem unitImage_inverse_apply {u v i : ℕ} {w : ℕ → Fin 6}
    (huv : (u * v) % 546 = 1) (hi : i ≤ 545) :
    unitImage v (unitImage u w) i = w i := by
  unfold unitImage
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, huv, one_mul]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- A multiplicative inverse among the unit residues modulo 546. -/
theorem unit_inverse546 {u : ℕ} (hu : u.Coprime 546) :
    ∃ v : ℕ, u * v % 546 = 1 ∧ v.Coprime 546 := by
  let v := ((u : ZMod 546)⁻¹).val
  have huv : u * v % 546 = 1 := by
    have h := congrArg ZMod.val (ZMod.mul_val_inv hu)
    change ((u : ZMod 546) * (v : ZMod 546)).val = (1 : ZMod 546).val at h
    rw [← Nat.cast_mul, ZMod.val_natCast, ZMod.val_one'' (by decide : 546 ≠ 1)] at h
    exact h
  have hv : v.Coprime 546 := by
    apply Nat.coprime_of_mul_modEq_one u
    simpa [Nat.ModEq, Nat.mul_comm] using huv
  exact ⟨v, huv, hv⟩

/-- A unit has an inverse whose pullback recovers the original proper prefix. -/
private theorem exists_proper_inverse {u : ℕ} {w : ℕ → Fin 6}
    (hu : u.Coprime 546) (hw : SchurColoring 545 w) :
    ∃ v : ℕ, u * v % 546 = 1 ∧ v.Coprime 546 ∧ SchurColoring 545 (unitImage v (unitImage u w)) := by
  obtain ⟨v, huv, hv⟩ := unit_inverse546 hu
  have hback : SchurColoring 545 (unitImage v (unitImage u w)) := by
    intro x y hx hy hxy hcol
    rw [unitImage_inverse_apply huv (by omega : x ≤ 545),
      unitImage_inverse_apply huv (by omega : y ≤ 545)] at hcol
    rw [unitImage_inverse_apply huv hxy, unitImage_inverse_apply huv (by omega : x ≤ 545)]
    exact hw x y hx hy hxy hcol
  exact ⟨v, huv, hv, hback⟩

/-- A proper image prefix can append the terminal colour of any extension of the
original prefix. Multiplication sends every complementary pair to a complementary
pair, including the central double. -/
theorem schurColoring_update_unitImage {u : ℕ} {w d : ℕ → Fin 6}
    (hu : u.Coprime 546) (hd : SchurColoring 546 d)
    (hprefix : ∀ i, 1 ≤ i → i ≤ 545 → d i = w i)
    (himage : SchurColoring 545 (unitImage u w)) :
    SchurColoring 546 (Function.update (unitImage u w) 546 (d 546)) := by
  apply (schurColoring_update_iff (M := 546) himage (d 546)).2
  apply (OneStepExtension.blockerCount_eq_zero_iff _ _).2
  intro a ha hm hcol
  obtain ⟨hleft, hright⟩ := hcol
  change w (u * a % 546) = d 546 at hleft
  change w (u * (546 - a) % 546) = d 546 at hright
  have hsum := unit_mul_mod_complement hu ha (by omega)
  have hleftPos := unit_mul_mod_pos hu ha (by omega)
  have hrightPos := unit_mul_mod_pos hu (i := 546 - a) (by omega) (by omega)
  rw [← hprefix _ (by omega) (by omega)] at hleft
  rw [← hprefix _ (by omega) (by omega)] at hright
  apply hd _ _ hleftPos hrightPos hsum.le (hleft.trans hright.symm)
  rw [hsum, hleft]

/-- Transport a same-prefix extension with a prescribed terminal colour to a
proper unit image. -/
theorem exists_extension_unitImage {u : ℕ} {w : ℕ → Fin 6} {c : Fin 6}
    (hu : u.Coprime 546) (himage : SchurColoring 545 (unitImage u w))
    (he : ∃ d, SchurColoring 546 d ∧ d 546 = c ∧
      ∀ i, 1 ≤ i → i ≤ 545 → d i = w i) :
    ∃ e, SchurColoring 546 e ∧ e 546 = c ∧
      ∀ i, 1 ≤ i → i ≤ 545 → e i = unitImage u w i := by
  obtain ⟨d, hd, hc, hprefix⟩ := he
  refine ⟨Function.update (unitImage u w) 546 (d 546),
    schurColoring_update_unitImage hu hd hprefix himage, by simpa, ?_⟩
  intro i _ hi
  exact Function.update_of_ne (by omega) _ _

/-- Transport a same-prefix extension of the image back to a proper original
prefix while keeping its terminal colour. -/
theorem exists_extension_of_unitImage {u : ℕ} {w : ℕ → Fin 6} {c : Fin 6}
    (hu : u.Coprime 546) (hw : SchurColoring 545 w)
    (he : ∃ e, SchurColoring 546 e ∧ e 546 = c ∧
      ∀ i, 1 ≤ i → i ≤ 545 → e i = unitImage u w i) :
    ∃ d, SchurColoring 546 d ∧ d 546 = c ∧
      ∀ i, 1 ≤ i → i ≤ 545 → d i = w i := by
  obtain ⟨v, huv, hv, hback⟩ := exists_proper_inverse hu hw
  obtain ⟨d, hd, hc, hprefix⟩ := exists_extension_unitImage hv hback he
  exact ⟨d, hd, hc, fun i hi hi' => (hprefix i hi hi').trans (unitImage_inverse_apply huv hi')⟩

/-! ## Transport of the five nine-pair tests -/

private def liftsTest (u : Nat) (t s : List Nat) : Bool :=
  s.all fun y => t.any fun x =>
    let a := u * x % 546
    let b := u * (546 - x) % 546
    (a == y && b == 546 - y) || (a == 546 - y && b == y)

set_option maxRecDepth 4096 in
private theorem unitTests :
    ((List.range 546).all fun u =>
      !(u.gcd 546 == 1) || tests.all fun t => tests.any (liftsTest u t)) = true := by
  decide +kernel

/-- Each of the five tests witnesses every colour on a complementary pair
in every unit image of a locked completion, even without properness. -/
theorem covers_unitImage {u : Nat} (hu : Nat.Coprime u 546)
    {K t : List Nat} {w : Nat → Fin 6}
    (hK : K ∈ cores) (ht : t ∈ tests) (hw : Completes K w) (c : Fin 6) :
    ∃ x ∈ t, unitImage u w x = c ∧ unitImage u w (546 - x) = c := by
  have hg : (u % 546).gcd 546 = 1 := (Nat.gcd_rec 546 u).symm.trans hu.symm.gcd_eq_one
  have hr := List.all_eq_true.mp unitTests (u % 546)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [hg, beq_self_eq_true, Bool.not_true, Bool.false_or] at hr
  obtain ⟨s, hs, hts⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr t ht)
  obtain ⟨y, hy, hy₁, hy₂⟩ := covers hK hs hw c
  unfold liftsTest at hts
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp (List.all_eq_true.mp hts y hy)
  refine ⟨x, hx, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.mod_mul_mod] at hp
  rcases hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [unitImage, ha, hb, hy₁, hy₂, and_self]

/-- The tests survive renaming on the source. Neither prefix needs to be proper. -/
theorem InPatterns.covers_unitImage {u : ℕ} {w : ℕ → Fin 6} {t : List ℕ}
    (hw : InPatterns w) (hu : u.Coprime 546) (ht : t ∈ tests) (c : Fin 6) :
    ∃ x ∈ t, unitImage u w x = c ∧ unitImage u w (546 - x) = c := by
  obtain ⟨K, hK, π, hπ⟩ := hw
  obtain ⟨x, hx, h₁, h₂⟩ :=
    ClassicalSchur.Locked545.covers_unitImage hu hK ht hπ (π c)
  exact ⟨x, hx, π.injective h₁, π.injective h₂⟩

/-- No image of a tracked completion can be the whole prefix of a proper
six-colouring through 546. One nine-pair test already suffices. -/
theorem InPatterns.no_extension_unitImage {u : ℕ} {w : ℕ → Fin 6}
    (hw : InPatterns w) (hu : u.Coprime 546) {f : ℕ → Fin 6} (hf : SchurColoring 546 f) :
    ¬ ∀ i, 1 ≤ i → i ≤ 545 → f i = unitImage u w i := by
  intro h
  have h0 : 0 < tests.length := by rw [tests_size.1]; decide
  have ht := List.getElem_mem h0
  obtain ⟨x, hx, ha, hb⟩ := hw.covers_unitImage hu ht (f 546)
  obtain ⟨hx₁, hx₂⟩ := (tests_size.2.2 _ ht).2.2 x hx
  have h₁ := (h x hx₁ (by omega)).trans ha
  have h₂ := (h (546 - x) (by omega) (by omega)).trans hb
  apply hf x (546 - x) hx₁ (by omega) (by omega) (h₁.trans h₂.symm)
  rw [show x + (546 - x) = 546 by omega, h₁]

/-! ## Soundness of the finite membership certificates -/

namespace ImageCheck

private theorem checkPermDigits_sound {ds : List Nat} (h : checkPermDigits ds = true) :
    ds.Nodup ∧ ∀ d ∈ ds, d < 6 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
      simp only [checkPermDigits, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
      obtain ⟨⟨hd, hnot⟩, hds⟩ := h
      obtain ⟨hnodup, hbound⟩ := ih hds
      refine ⟨List.nodup_cons.mpr ⟨hnot, hnodup⟩, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hd
      · exact hbound e he

private theorem checkPins_pin {u m ρ i k c : Nat} {K : List Nat}
    (h : checkPins u m ρ i K = true) (hk : K[k]? = some c) (hc : c < 6) :
    m.testBit (6 * (u * (i + k) % 546) + permDigit ρ c) = true := by
  induction K generalizing i k with
  | nil => simp at hk
  | cons d ds ih =>
      simp only [checkPins, Bool.and_eq_true] at h
      cases k with
      | zero =>
          have hd : d = c := by simpa using hk
          simpa [hd, show c ≠ 6 by omega] using h.1
      | succ k =>
          rw [show i + (k + 1) = (i + 1) + k by omega]
          exact ih h.2 (by simpa using hk)

theorem checkTarget_sound {u m j ρ : Nat} {w : Nat → Fin 6}
    (hm : Known m w) (ht : checkTarget u m j ρ = true) :
    InPatterns (unitImage u w) := by
  unfold checkTarget at ht
  split at ht
  · simp at ht
  next K hK =>
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hperm, hpins⟩ := ht
    obtain ⟨hnodup, hbounds⟩ := checkPermDigits_sound hperm
    have hbound (c : Fin 6) : permDigit ρ c.val < 6 :=
      hbounds _ (List.mem_map.mpr ⟨c.val, List.mem_range.mpr c.isLt, rfl⟩)
    let f : Fin 6 → Fin 6 := fun c => ⟨permDigit ρ c.val, hbound c⟩
    have hf : Function.Injective f := by
      intro c d hcd
      have hvalues : permDigit ρ c.val = permDigit ρ d.val := congrArg Fin.val hcd
      have hc : c.val < ((List.range 6).map (permDigit ρ)).length := by
        simpa only [List.length_map, List.length_range] using c.isLt
      have hd : d.val < ((List.range 6).map (permDigit ρ)).length := by
        simpa only [List.length_map, List.length_range] using d.isLt
      exact Fin.ext ((hnodup.getElem_inj_iff (hi := hc) (hj := hd)).mp (by simpa using hvalues))
    let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
    refine ⟨K, List.mem_of_getElem? hK, π.symm, ?_⟩
    intro i c hi _ hk hc
    have hbit := checkPins_pin hpins hk hc
    rw [show 1 + (i - 1) = i by omega] at hbit
    have hw := hm _ _ (hbound ⟨c, hc⟩) hbit
    have hvalue : unitImage u w i = π ⟨c, hc⟩ := Fin.ext hw
    change (π.symm (unitImage u w i)).val = c
    rw [hvalue, π.symm_apply_apply]

theorem clash_false {u m a b d : Nat} {w : Nat → Fin 6}
    (hm : Known m w) (hp : SchurColoring 545 (unitImage u w))
    (ht : check u m (.clash a b d) = true) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨ha, hb⟩, hab⟩, hd⟩, h₁⟩, h₂⟩, h₃⟩ := ht
  have e₁ := hm _ _ hd h₁
  have e₂ := hm _ _ hd h₂
  have e₃ := hm _ _ hd h₃
  exact hp a b ha hb hab (Fin.ext (e₁.trans e₂.symm)) (Fin.ext (e₃.trans e₁.symm))

theorem Known.cases_addPin {m : Nat} {w : Nat → Fin 6} (hm : Known m w) (i : Nat) :
    Known (ImageCheck.addPin m i 0) w ∨ Known (ImageCheck.addPin m i 1) w ∨
    Known (ImageCheck.addPin m i 2) w ∨ Known (ImageCheck.addPin m i 3) w ∨
    Known (ImageCheck.addPin m i 4) w ∨ Known (ImageCheck.addPin m i 5) w := by
  have hd : (w i).val = 0 ∨ (w i).val = 1 ∨ (w i).val = 2 ∨
      (w i).val = 3 ∨ (w i).val = 4 ∨ (w i).val = 5 := by omega
  have he := hm.addPin i
  rcases hd with h|h|h|h|h|h <;> rw [h] at he <;> simp only [he, or_true, true_or]

theorem check_sound {u m : Nat} {w : Nat → Fin 6} {t : Tree}
    (hm : Known m w) (hp : SchurColoring 545 (unitImage u w))
    (ht : check u m t = true) : InPatterns (unitImage u w) := by
  induction t generalizing m with
  | clash a b d => exact (clash_false hm hp ht).elim
  | target j ρ =>
    exact checkTarget_sound hm ht
  | branch i t0 t1 t2 t3 t4 t5 ih0 ih1 ih2 ih3 ih4 ih5 =>
    simp only [check, Bool.and_eq_true] at ht
    obtain ⟨⟨⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := ht
    rcases hm.cases_addPin (u * i % 546) with h|h|h|h|h|h
    · exact ih0 h h0
    · exact ih1 h h1
    · exact ih2 h h2
    · exact ih3 h h3
    · exact ih4 h h4
    · exact ih5 h h5


private theorem checkTrees_lookup {m u : Nat} {us : List Nat} {ts : List Tree}
    (h : checkTrees m us ts = true) (hu : u ∈ us) : ∃ t, check u m t = true := by
  induction us generalizing ts with
  | nil => simp at hu
  | cons v vs ih =>
      cases ts with
      | nil => simp [checkTrees] at h
      | cons t ts =>
          simp only [checkTrees, Bool.and_eq_true] at h
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨t, h.1⟩
          · exact ih h.2 hu


theorem image_of_rows (h : ∀ K ∈ cores, HasRow K) {u : ℕ} (hu : u.Coprime 546)
    {K : List ℕ} {w : ℕ → Fin 6} (hK : K ∈ cores) (hw : Completes K w)
    (hp : SchurColoring 545 (unitImage u w)) : InPatterns (unitImage u w) := by
  let r := u % 546
  have hr : r ∈ units := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.mod_lt u (by decide)), ?_⟩
    rw [beq_iff_eq]
    change (u % 546).gcd 546 = 1
    rw [← Nat.gcd_rec 546 u, Nat.gcd_comm]
    exact hu
  have himage : unitImage r w = unitImage u w := by
    funext i
    exact congrArg w (Nat.mod_mul_mod u i 546)
  obtain ⟨ts, ht⟩ := h K hK
  obtain ⟨t, hcheck⟩ := checkTrees_lookup ht hr
  rw [← himage] at hp ⊢
  exact check_sound (known_pinMask hw) hp hcheck

end ImageCheck

/-- A fixed source pattern suffices, even for a source with monochromatic sums. -/
theorem image_of_completion {u : ℕ} (hu : u.Coprime 546) {K : List ℕ} {w : ℕ → Fin 6}
    (hK : K ∈ cores) (hw : Completes K w) (hp : SchurColoring 545 (unitImage u w)) :
    InPatterns (unitImage u w) :=
  ImageCheck.image_of_rows ImageCheck.allRows hu hK hw hp

/-- Every proper image of a tracked completion lies in a tracked pattern up to renaming. -/
theorem inPatterns_unitImage {u : ℕ} {w : ℕ → Fin 6}
    (hw : InPatterns w) (hu : u.Coprime 546) (hp : SchurColoring 545 (unitImage u w)) :
    InPatterns (unitImage u w) := by
  obtain ⟨K, hK, π, hπ⟩ := hw
  obtain ⟨L, hL, σ, hσ⟩ := image_of_completion hu hK hπ (hp.comp_perm π)
  exact ⟨L, hL, π.trans σ, hσ⟩

/-- Pull back by an inverse. Only the original prefix must be proper. -/
theorem inPatterns_of_unitImage {u : ℕ} {w : ℕ → Fin 6}
    (hu : u.Coprime 546) (hw : SchurColoring 545 w)
    (hp : InPatterns (unitImage u w)) : InPatterns w := by
  obtain ⟨v, huv, hv, hback⟩ := exists_proper_inverse hu hw
  obtain ⟨K, hK, π, hπ⟩ := inPatterns_unitImage hp hv hback
  refine ⟨K, hK, π, ?_⟩
  intro i c hi hi' hpin hc
  simpa only [Function.comp_apply, unitImage_inverse_apply huv hi'] using hπ i c hi hi' hpin hc

/-- One choice of destination and normalizer works simultaneously for every
candidate through 546 and every relabelling of that candidate. Only fixed
sites count. The bound is 52 except at core five and normalized colour 3. -/
theorem InPatterns.fixed_distance_by_colour {v : ℕ → Fin 6} (hv : InPatterns v) :
    ∃ K ∈ cores, ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ v) ∧
      ∀ f : ℕ → Fin 6, SchurColoring 546 f → ∀ σ : Equiv.Perm (Fin 6),
        editBound K (π (σ (f 546))).val ≤ ((Finset.Icc 1 545).filter fun i =>
          (K[i-1]?).getD 6 < 6 ∧ v i ≠ σ (f i)).card := by
  obtain ⟨K, hK, π, hp⟩ := hv
  refine ⟨K, hK, π, hp, ?_⟩
  intro f hf σ
  simpa only [Function.comp_apply, Equiv.trans_apply, ne_eq, Equiv.apply_eq_iff_eq] using
    ClassicalSchur.Locked545.fixed_distance_by_colour hK hp hf (σ.trans π)

/-- The weakest of the fixed-site bounds is 51. -/
theorem InPatterns.fixed_distance {v : ℕ → Fin 6} (hv : InPatterns v) :
    ∃ K ∈ cores, ∃ π : Equiv.Perm (Fin 6), Completes K (π ∘ v) ∧
      ∀ f : ℕ → Fin 6, SchurColoring 546 f → ∀ σ : Equiv.Perm (Fin 6),
        51 ≤ ((Finset.Icc 1 545).filter fun i =>
          (K[i-1]?).getD 6 < 6 ∧ v i ≠ σ (f i)).card := by
  obtain ⟨K, hK, π, hp, hd⟩ := hv.fixed_distance_by_colour
  refine ⟨K, hK, π, hp, ?_⟩
  intro f hf σ
  refine le_trans ?_ (hd f hf σ)
  unfold editBound
  split <;> decide

end ClassicalSchur.Locked545
