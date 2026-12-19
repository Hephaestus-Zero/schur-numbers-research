/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.UnitOrbit545

/-!
# Gaps in the number of proper unit images

For a row with twelve feasible units, store each with its inverse. A
monochromatic modular sum rules out every unit for which that sum lifts
to an ordinary positive sum. Its weight counts those units. With fewer
than k failures, every such sum has weight less than k.

For each colour we first exclude sites using pinned sites and repeated
summands. We then check that every modular sum on the remaining sites
has weight zero or at least k. This leaves no ordinary violation in any
of the twelve images.
-/

namespace ClassicalSchur.Locked545.ImageCheck

/-- Check a predicate on the set bits, visiting the highest remaining bit first. -/
private def checkSetBits (ok : Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | fuel + 1, m =>
      if m == 0 then true else
        let i := m.log2
        ok i && checkSetBits ok fuel (m ^^^ (1 <<< i))

private theorem checkSetBits_sound {ok : Nat → Bool} {fuel m i : Nat}
    (h : checkSetBits ok fuel m = true) (hi : m.testBit i = true) : ok i = true := by
  induction fuel generalizing m with
  | zero =>
      simp [checkSetBits] at h
      simp [h] at hi
  | succ fuel ih =>
      by_cases hm : m = 0
      · simp [hm] at hi
      simp only [checkSetBits, beq_iff_eq, hm, ite_false, Bool.and_eq_true] at h
      by_cases hj : i = m.log2
      · simpa only [hj] using h.1
      · apply ih h.2
        rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (Ne.symm hj), hi]
        rfl

private def rotateSites (m a : Nat) : Nat :=
  (m <<< a) ||| (m >>> (546 - a))

private def lowSites (m : Nat) : Nat := m &&& (2 ^ 546 - 1)

/-- A single rotation and intersection finds the possible result sites for
each first addend. Only set bits of the intersection need a predicate check. -/
def checkModularSums (m : Nat) (ok : Nat → Nat → Bool) : Bool :=
  let bits := lowSites m
  (List.range 546).all fun a =>
    !(bits.testBit a) ||
      checkSetBits (fun c => ok a ((c + 546 - a) % 546)) 546 (rotateSites bits a &&& bits)

private theorem lowSites_bit {m i : Nat} (hi : i < 546) (h : m.testBit i = true) :
    (lowSites m).testBit i = true := by
  simp only [lowSites, Nat.testBit_and, Nat.testBit_two_pow_sub_one, h, hi, decide_true,
    Bool.and_self]

private theorem rotateSites_bit {m a b : Nat} (ha : a < 546) (hb : b < 546)
    (h : m.testBit b = true) : (rotateSites m a).testBit ((a + b) % 546) = true := by
  rw [rotateSites, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hsum : a + b < 546
  · rw [Nat.mod_eq_of_lt hsum, Nat.add_sub_cancel_left]
    simp [show a ≤ a + b by omega, h]
  · rw [show (a + b) % 546 = a + b - 546 by omega]
    rw [show 546 - a + (a + b - 546) = b by omega, h]
    simp

theorem checkModularSums_sound {m : Nat} {ok : Nat → Nat → Bool} {a b : Nat}
    (h : checkModularSums m ok = true) (ha : a < 546) (hb : b < 546)
    (h₁ : m.testBit a = true) (h₂ : m.testBit b = true)
    (h₃ : m.testBit ((a + b) % 546) = true) : ok a b = true := by
  have hc : (a + b) % 546 < 546 := Nat.mod_lt _ (by decide)
  have hbits := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  simp only [lowSites_bit ha h₁, Bool.not_true, Bool.false_or] at hbits
  have hhits : (rotateSites (lowSites m) a &&& lowSites m).testBit ((a + b) % 546) = true := by
    simp only [Nat.testBit_and, rotateSites_bit ha hb (lowSites_bit hb h₂), lowSites_bit hc h₃,
      Bool.and_self]
  have hok := checkSetBits_sound hbits hhits
  simpa only [show ((a + b) % 546 + 546 - a) % 546 = b by omega] using hok

/-- An inverse takes the modular sum to positive summands without wrap. -/
def lifts (a b : Nat) (p : Nat × Nat) : Bool :=
  let x := p.2 * a % 546
  let y := p.2 * b % 546
  p.1 * p.2 % 546 == 1 && 0 < x && 0 < y && x + y < 546

def weight (ps : List (Nat × Nat)) (a b : Nat) : Nat :=
  (ps.filter (lifts a b)).length

private theorem bad_of_lifts {w : Nat → Fin 6} {a b : Nat} {p : Nat × Nat}
    (ha : a < 546) (hb : b < 546) (hab : w a = w b) (hac : w a = w ((a+b)%546))
    (hl : lifts a b p) : p.1 ∉ goodUnits w := by
  intro hu
  have h := (mem_goodUnits.mp hu).2.2
  simp only [lifts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨hinv, hx⟩, hy⟩, hs⟩ := hl
  have hxa := mul_mod_cancel hinv ha
  have hyb := mul_mod_cancel hinv hb
  apply h _ _ hx hy (Nat.le_of_lt_succ hs)
  · rwa [unitImage, unitImage, hxa, hyb]
  · rw [unitImage, unitImage, Nat.mul_add, Nat.add_mod, hxa, hyb]
    exact hac.symm

theorem weight_lt {ps : List (Nat × Nat)} {w : Nat → Fin 6} {k a b : Nat}
    (hnd : (ps.map Prod.fst).Nodup) (hsub : goodUnits w ⊆ (ps.map Prod.fst).toFinset)
    (hbig : ps.length < (goodUnits w).card + k) (ha : a < 546) (hb : b < 546)
    (hab : w a = w b) (hac : w a = w ((a+b)%546)) : weight ps a b < k := by
  have hfiltered : ((ps.filter (lifts a b)).map Prod.fst).Nodup :=
    (List.filter_sublist.map Prod.fst).nodup hnd
  have hs : ((ps.filter (lifts a b)).map Prod.fst).toFinset ⊆
      (ps.map Prod.fst).toFinset \ goodUnits w := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
    obtain ⟨hps, hl⟩ := List.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hps, rfl⟩),
      bad_of_lifts ha hb hab hac hl⟩
  have hcount := Finset.card_le_card hs
  have hle := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at hle
  rw [Finset.card_sdiff_of_subset hsub, List.toFinset_card_of_nodup hnd,
    List.toFinset_card_of_nodup hfiltered, List.length_map, List.length_map] at hcount
  unfold weight
  omega

theorem weight_pos {ps : List (Nat × Nat)} {u x y : Nat}
    (hinv : ∀ p ∈ ps, p.1 * p.2 % 546 = 1) (hu : u ∈ ps.map Prod.fst)
    (hx : 0 < x) (hy : 0 < y) (hs : x + y < 546) :
    0 < weight ps (u*x%546) (u*y%546) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
  have h := hinv p hp
  have h' : p.2 * p.1 % 546 = 1 := by rwa [Nat.mul_comm]
  apply List.length_pos_of_mem (a := p)
  apply List.mem_filter.mpr
  exact ⟨hp, by simp [lifts, h, mul_mod_cancel h' (by omega : x < 546),
    mul_mod_cancel h' (by omega : y < 546), hx, hy, hs]⟩

/-- The list covers all good units for every completion of this row. -/
structure Pool (K : List Nat) (ps : List (Nat × Nat)) : Prop where
  size : ps.length = 12
  nodup : (ps.map Prod.fst).Nodup
  units : ∀ u ∈ ps.map Prod.fst, u ∈ ImageCheck.units
  inverse : ∀ p ∈ ps, p.1 * p.2 % 546 = 1
  covers : ∀ w : Nat → Fin 6, Completes K w → goodUnits w ⊆ (ps.map Prod.fst).toFinset

/-- One completion suffices to exhibit all twelve feasible multipliers. -/
def checkPool (K : List Nat) (ps : List (Nat × Nat)) (p : Nat) : Prop :=
  ps.length = 12 ∧ (ps.map Prod.fst).Nodup ∧ checkFixed (readWord p) 1 K = true ∧
    (ps.all fun q => units.contains q.1 && q.1 * q.2 % 546 == 1 &&
      checkProper (unitImage q.1 (readWord p))) = true

theorem checkPool_sound {K : List Nat} {ps : List (Nat × Nat)} {p : Nat}
    (hK : K ∈ cores) (hne : K ≠ cores[3]!) (h : checkPool K ps p) : Pool K ps := by
  classical
  obtain ⟨hlen, hnd, hfix, hcheck⟩ := h
  have ht (q : Nat × Nat) (hq : q ∈ ps) :
      q.1 ∈ units ∧ q.1 * q.2 % 546 = 1 ∧ SchurColoring 545 (unitImage q.1 (readWord p)) := by
    have hs := List.all_eq_true.mp hcheck q hq
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hs
    exact ⟨hs.1.1, hs.1.2, checkProper_sound hs.2⟩
  refine ⟨hlen, hnd, ?_, fun q hq => (ht q hq).2.1, ?_⟩
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
    exact (ht q hq).1
  have he : (ps.map Prod.fst).toFinset = (feasibleUnits K false).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(ht q hq).1,
        decide_eq_true ⟨readWord p, checkFixed_sound hfix, (ht q hq).2.2, by simp⟩⟩)
    · rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen]
      apply (List.toFinset_card_le _).trans
      rw [(feasible_units_per_pattern hK).1, ite_eq_right hne]
  intro w hw u hu
  rw [he]
  obtain ⟨hlt, hcop, hp⟩ := mem_goodUnits.mp hu
  exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_units.mpr ⟨hlt, hcop⟩,
    decide_eq_true ⟨w, hw, hp, by simp⟩⟩)

/-- Missing sites are listed in increasing order. For each, a hint
provides the summands of a modular triple whose only unpinned site
can be the proposed new site. -/
private def need (m d sites : Nat) : List Nat :=
  ((List.range 545).map (· + 1)).filter fun i =>
    !sites.testBit i && (6 ≤ corePin m i || corePin m i == d)

private def checkHint (ps : List (Nat × Nat)) (k m d i : Nat) (ab : Nat × Nat) : Bool :=
  let holds := fun j => j == i || m.testBit (6 * j + d)
  ab.1 < 546 && ab.2 < 546 && holds ab.1 && holds ab.2 &&
    holds ((ab.1 + ab.2) % 546) && k ≤ weight ps ab.1 ab.2

private def checkHints (f : Nat → Nat × Nat → Bool) : List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | i :: is, ab :: tail => f i ab && checkHints f is tail
  | _, _ => false

private theorem hint_of_checkHints {f : Nat → Nat × Nat → Bool} {is : List Nat}
    {ts : List (Nat × Nat)} {i : Nat} (h : checkHints f is ts = true) (hi : i ∈ is) :
    ∃ ab, f i ab = true := by
  induction is generalizing ts with
  | nil => simp at hi
  | cons a is ih =>
    cases ts with
    | nil => simp [checkHints] at h
    | cons ab ts =>
      simp only [checkHints, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hi with rfl | ht
      · exact ⟨ab, h.1⟩
      · exact ih h.2 ht

/-- A bit mask of sites and the reasons for dropping free sites. -/
abbrev Domain := Nat × List (Nat × Nat)

def checkDomain (ps : List (Nat × Nat)) (k m d : Nat) (dom : Domain) : Bool :=
  checkHints (checkHint ps k m d) (need m d dom.1) dom.2 &&
    checkModularSums dom.1 (fun a b => weight ps a b == 0 || k ≤ weight ps a b)

def checkDomains (K : List Nat) (ps : List (Nat × Nat)) (k : Nat) (ds : List Domain) : Bool :=
  (List.range 6).all fun d =>
    checkDomain ps k (pinMask K) d ((ds[d]?).getD (0, []))

private theorem domain_bit {K : List Nat} {ps : List (Nat × Nat)} {k : Nat} {dom : Domain}
    {w : Nat → Fin 6} {i d : Nat} (hp : Pool K ps) (hw : Completes K w)
    (hbig : ps.length < (goodUnits w).card + k)
    (hc : checkDomain ps k (pinMask K) d dom = true)
    (hi : 0 < i) (hi' : i < 546) (hd : (w i).val = d) : dom.1.testBit i = true := by
  have hm := known_pinMask hw
  by_contra hb
  have hn : i ∈ need (pinMask K) d dom.1 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨i-1, List.mem_range.mpr (by omega), by omega⟩, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq]
    refine ⟨by simpa using hb, ?_⟩
    rcases Nat.lt_or_ge (corePin (pinMask K) i) 6 with h | h
    · exact Or.inr ((corePin_eq hm h).symm.trans hd)
    · exact Or.inl h
  simp only [checkDomain, Bool.and_eq_true] at hc
  obtain ⟨⟨a, b⟩, ht⟩ := hint_of_checkHints hc.1 hn
  simp only [checkHint, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨ha, hb'⟩, h₁⟩, h₂⟩, h₃⟩, hk⟩ := ht
  have he (x : Nat) (h : x = i ∨ (pinMask K).testBit (6*x+d) = true) : w x = w i := by
    rcases h with rfl | h
    · rfl
    · exact Fin.ext ((hm x d (hd ▸ (w i).isLt) h).trans hd.symm)
  exact Nat.not_lt.mpr hk (weight_lt hp.nodup (hp.covers w hw) hbig ha hb'
    ((he a h₁).trans (he b h₂).symm) ((he a h₁).trans (he _ h₃).symm))

private theorem all_proper {K : List Nat} {ps : List (Nat × Nat)} {k u : Nat}
    {ds : List Domain} {w : Nat → Fin 6} (hp : Pool K ps) (hw : Completes K w)
    (hbig : ps.length < (goodUnits w).card + k)
    (hc : checkDomains K ps k ds = true) (hu : u ∈ ps.map Prod.fst) :
    SchurColoring 545 (unitImage u w) := by
  intro x y hx hy hxy h₁ h₂
  let a := u * x % 546
  let b := u * y % 546
  have ha : a < 546 := Nat.mod_lt _ (by decide)
  have hb : b < 546 := Nat.mod_lt _ (by decide)
  have hab : w a = w b := h₁
  have hs : (a + b) % 546 = u * (x + y) % 546 := by
    rw [Nat.mul_add, Nat.add_mod (u * x)]
  have hac : w a = w ((a + b) % 546) := by rw [hs]; exact h₂.symm
  let d := (w a).val
  let dom := (ds[d]?).getD (0, [])
  have htest : checkDomain ps k (pinMask K) d dom = true :=
    List.all_eq_true.mp hc d (List.mem_range.mpr (w a).isLt)
  have hcop := (mem_units.mp (hp.units _ hu)).2
  have hbit (i : Nat) (hi : 0 < i) (hi' : i < 546) (he : w i = w a) :
      dom.1.testBit i = true :=
    domain_bit hp hw hbig htest hi hi' (congrArg Fin.val he)
  have ba := hbit a (unit_mul_mod_pos hcop hx (by omega)) ha rfl
  have bb := hbit b (unit_mul_mod_pos hcop hy (by omega)) hb hab.symm
  have bc := hbit ((a + b) % 546) (by rw [hs]; exact unit_mul_mod_pos hcop (by omega) hxy)
    (Nat.mod_lt _ (by decide)) hac.symm
  simp only [checkDomain, Bool.and_eq_true] at htest
  have ht := checkModularSums_sound htest.2 ha hb ba bb bc
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  have hpos : 0 < weight ps a b := weight_pos hp.inverse hu hx hy (by omega)
  have hlt := weight_lt hp.nodup (hp.covers w hw) hbig ha hb hab hac
  omega

/-- The size of the good set is invariant under a global renaming. -/
theorem goodUnits_perm (π : Equiv.Perm (Fin 6)) (w : Nat → Fin 6) :
    goodUnits (π ∘ w) = goodUnits w := by
  ext u
  simp only [mem_goodUnits]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    have h' : SchurColoring 545 (π ∘ unitImage u w) := h
    simpa only [← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp] using
      h'.comp_perm π.symm
  · exact fun h => h.comp_perm π

/-- For a fixed word in this pattern, fewer than k failures imply
that all twelve feasible units give proper images. -/
def Gap (K : List Nat) (k : Nat) : Prop :=
  ∀ w : Nat → Fin 6, Fits K w →
    (goodUnits w).card + k ≤ 12 ∨ (goodUnits w).card = 12

theorem gap_of_domains {K : List Nat} {ps : List (Nat × Nat)} {k : Nat}
    {ds : List Domain} (hp : Pool K ps) (hc : checkDomains K ps k ds = true) :
    Gap K k := by
  rintro w ⟨π, hw⟩
  rw [← goodUnits_perm π w]
  by_cases h : (goodUnits (π ∘ w)).card + k ≤ 12
  · exact Or.inl h
  right
  have hbig : ps.length < (goodUnits (π ∘ w)).card + k := by
    rw [hp.size]
    exact Nat.lt_of_not_ge h
  have he : goodUnits (π ∘ w) = (ps.map Prod.fst).toFinset := by
    refine Finset.Subset.antisymm (hp.covers _ hw) ?_
    intro u hu
    have hu' := List.mem_toFinset.mp hu
    obtain ⟨ha, hb⟩ := mem_units.mp (hp.units _ hu')
    exact mem_goodUnits.mpr ⟨ha, hb, all_proper hp hw hbig hc hu'⟩
  rw [he, List.toFinset_card_of_nodup hp.nodup, List.length_map, hp.size]

/-- One row per candidate unit, in order. A zero pair certifies a proper image.
Every other row must exhibit a monochromatic Schur triple in that image. -/
def checkExactRows (w : Nat → Fin 6) : List Nat → List (Nat × Nat) → Nat → Bool
  | [], [], n => n == 0
  | u :: us, (a, b) :: xs, n =>
    let f := unitImage u w
    if a == 0 && b == 0 then
      0 < n && checkProper f && checkExactRows w us xs (n - 1)
    else
      0 < a && 0 < b && a + b ≤ 545 && f a == f b && f (a + b) == f a &&
        checkExactRows w us xs n
  | _, _, _ => false

def checkExact (K us : List Nat) (w : Nat → Fin 6) (n : Nat) (xs : List (Nat × Nat)) : Bool :=
  checkFixed w 1 K && (n == 0 || checkProper w) && checkExactRows w us xs n

private theorem checkExactRows_sound {w : Nat → Fin 6} {us : List Nat} {n : Nat}
    {xs : List (Nat × Nat)} (hnd : us.Nodup) (hu : ∀ u ∈ us, u ∈ units)
    (h : checkExactRows w us xs n = true) : (us.toFinset ∩ goodUnits w).card = n := by
  induction us generalizing xs n with
  | nil =>
    cases xs with
    | nil => simp [checkExactRows] at h; simp [h]
    | cons => simp [checkExactRows] at h
  | cons u us ih =>
    cases xs with
    | nil => simp [checkExactRows] at h
    | cons x xs =>
      obtain ⟨a, b⟩ := x
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
      have hrest : ∀ v ∈ us, v ∈ units := fun v hv ↦ hu v (List.mem_cons_of_mem _ hv)
      rw [List.toFinset_cons]
      simp only [checkExactRows] at h
      split at h
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hn, hproper⟩, hrows⟩ := h
        obtain ⟨hub, hcop⟩ := mem_units.mp (hu u (by simp))
        have hg := mem_goodUnits.mpr ⟨hub, hcop, checkProper_sound hproper⟩
        rw [Finset.insert_inter_of_mem hg, Finset.card_insert_of_notMem (by simp [hnot]),
          ih htail hrest hrows]
        omega
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨⟨ha, hb⟩, hs⟩, hab⟩, hac⟩, hrows⟩ := h
        have hg : u ∉ goodUnits w := fun hgood ↦
          (mem_goodUnits.mp hgood).2.2 a b ha hb hs hab hac
        rw [Finset.insert_inter_of_notMem hg]
        exact ih htail hrest hrows

theorem checkExact_sound {K us : List Nat} {w : Nat → Fin 6} {n : Nat} {xs : List (Nat × Nat)}
    (hsub : ∀ w : Nat → Fin 6, Completes K w → goodUnits w ⊆ us.toFinset)
    (hnd : us.Nodup) (hu : ∀ u ∈ us, u ∈ units)
    (h : checkExact K us w n xs = true) :
    Completes K w ∧ (0 < n → SchurColoring 545 w) ∧ (goodUnits w).card = n := by
  simp only [checkExact, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hfixed, hproper⟩, hrows⟩ := h
  have hw := checkFixed_sound hfixed
  refine ⟨hw, fun hn ↦ checkProper_sound (hproper.resolve_left (Nat.ne_of_gt hn)), ?_⟩
  have hcard := checkExactRows_sound hnd hu hrows
  rwa [Finset.inter_eq_right.mpr (hsub _ hw)] at hcard

/-- The number of sites on the positive prefix where two words differ. -/
def prefixEdits (w v : Nat → Fin 6) : Nat :=
  ((List.range 545).filter fun i => w (i+1) != v (i+1)).length

/-- One proper completion with twelve good units can realize all the
specified counts by changing at most two of its sites. -/
def Nearby (K : List Nat) (top : Nat) : Prop :=
  ∃ w : Nat → Fin 6, Completes K w ∧ SchurColoring 545 w ∧ (goodUnits w).card = 12 ∧
    ∀ n ≤ top, ∃ v : Nat → Fin 6, Completes K v ∧ (0 < n → SchurColoring 545 v) ∧
      (goodUnits v).card = n ∧ prefixEdits w v ≤ 2

/-- A list of edits and an ordinary-sum certificate for each unit. -/
abbrev Trial := List (Nat × Nat) × List (Nat × Nat)

private def changed (w : Nat → Fin 6) (edits : List (Nat × Nat)) (i : Nat) : Fin 6 :=
  match edits.lookup i with
  | none => w i
  | some d => ⟨d % 6, Nat.mod_lt _ (by decide)⟩

def checkNearby (K us : List Nat) (p top : Nat) (rs : List Trial) : Bool :=
  let w := readWord p
  checkExact K us w 12 (List.replicate 12 (0, 0)) &&
    (List.range (top+1)).all fun n =>
      let trial := (rs[n]?).getD ([], [])
      let v := changed w trial.1
      checkExact K us v n trial.2 && prefixEdits w v ≤ 2

theorem checkNearby_sound {K : List Nat} {ps : List (Nat × Nat)} {p top : Nat}
    {rs : List Trial} (hp : Pool K ps)
    (hc : checkNearby K (ps.map Prod.fst) p top rs = true) : Nearby K top := by
  simp only [checkNearby, Bool.and_eq_true] at hc
  obtain ⟨hfix, hproper, hfull⟩ := checkExact_sound hp.covers hp.nodup hp.units hc.1
  refine ⟨readWord p, hfix, hproper (by decide), hfull, ?_⟩
  intro n hn
  have ht := List.all_eq_true.mp hc.2 n (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨hv, hpos, hsize⟩ := checkExact_sound hp.covers hp.nodup hp.units ht.1
  exact ⟨_, hv, hpos, hsize, ht.2⟩

end ClassicalSchur.Locked545.ImageCheck
