/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.FreeSetMarks

/-!
# Decidable checks for capacity certificates

Fix a proper colouring `c` of `[1, 546]` whose mixed differences all lie in
a finite list `E` closed under `t ↦ 546 - t`, and a list `K` of colours known
at finitely many sites, including every site of `E` and 546. Each check below
is a decidable statement about `K` and `E` alone. Its soundness lemma turns
it into the corresponding semantic hypothesis of `cap_pivot`, `cap_pivot_div`
or `cap_marks`.

* `Impossible K u b`: the sites `u`, `546 - u` and the known sites of colour
  `b` contain a Schur triple, so a matched `u` does not have colour `b`.
* `RLCheck`, `CoverCheck`, `PackCheck`, `MarkedCheck`: the reserved
  differences of colour `c 546`, the covers of conflict pairs, the packing
  pairs and the marked shapes.
* `leaf_false`: the matched sites split by colour. Each colour class is
  bounded by its capacity, a cover and its known endpoints, and has the
  parity fixed by the colour of 273. `CountCheck` compares the sum with
  the number of matched sites.
-/

namespace ClassicalSchur.FreeSetCapacity

open MixedPairCore

/-- Colours known at finitely many sites. -/
abbrev Known := List (ℕ × Fin 6)

/-- The known colour of a site. -/
def colOf (K : Known) (t : ℕ) : Option (Fin 6) := (K.find? fun p => p.1 == t).map Prod.snd

/-- `c` has the known colours. -/
def Agrees (c : ℕ → Fin 6) (K : Known) : Prop := ∀ p ∈ K, c p.1 = p.2

theorem colOf_sound {c : ℕ → Fin 6} {K : Known} (hK : Agrees c K) {t : ℕ} {b : Fin 6}
    (h : colOf K t = some b) : c t = b := by
  unfold colOf at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have ht := List.find?_some hp
  rw [beq_iff_eq] at ht
  rw [← ht]
  exact hK p (List.mem_of_find?_eq_some hp)

/-- The semantic facts about `c`. -/
structure Setup (c : ℕ → Fin 6) (K : Known) (E : List ℕ) : Prop where
  proper : Proper 546 c
  agrees : Agrees c K
  matched : ∀ t, 0 < t → t < 546 → t ∉ E → c t = c (546 - t)

/-- The decidable facts about `K` and `E`. -/
def WellFormed (K : Known) (E : List ℕ) : Prop :=
  (∀ t ∈ E, 0 < t ∧ t < 546 ∧ 546 - t ∈ E ∧ (colOf K t).isSome) ∧ (colOf K 546).isSome

instance (K : Known) (E : List ℕ) : Decidable (WellFormed K E) := by
  unfold WellFormed; infer_instance

section

variable {c : ℕ → Fin 6} {K : Known} {E : List ℕ}

theorem known_of_isSome (hK : Agrees c K) {t : ℕ} (h : (colOf K t).isSome) :
    colOf K t = some (c t) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  rw [hb, colOf_sound hK hb]

theorem Setup.known (hs : Setup c K E) (hw : WellFormed K E) {t : ℕ} (ht : t ∈ E) :
    colOf K t = some (c t) :=
  known_of_isSome hs.agrees (hw.1 t ht).2.2.2

theorem Setup.last (hs : Setup c K E) (hw : WellFormed K E) : colOf K 546 = some (c 546) :=
  known_of_isSome hs.agrees hw.2

theorem Setup.mem_of_mixed (hs : Setup c K E) {t : ℕ} (h0 : 0 < t) (h1 : t < 546)
    (hm : c t ≠ c (546 - t)) : t ∈ E := by
  by_contra h
  exact hm (hs.matched t h0 h1 h)

/-- A matched site does not have the colour of 546. -/
theorem ne_last_of_matched (hc : Proper 546 c) {t : ℕ} (h0 : 0 < t) (h1 : t < 546)
    (hm : c t = c (546 - t)) : c t ≠ c 546 := by
  intro h
  exact hc t (546 - t) (by omega) (by omega) (by omega)
    ⟨hm, by rw [show t + (546 - t) = 546 by omega]; exact hm.symm.trans h⟩

theorem not_mem_of_known {A : Finset (Fin 6)} {t : ℕ} (hk : colOf K t = some (c t))
    (hA : c t ∉ A) : ∀ a, colOf K t = some a → a ∉ A := by
  intro a ha
  rw [hk] at ha
  cases Option.some.inj ha
  exact hA

end

/-- Sites that would all have colour `b`. -/
def sitesWith (K : Known) (u : ℕ) (b : Fin 6) : List ℕ :=
  u :: (546 - u) :: (K.filter fun p => p.2 == b).map Prod.fst

/-- The sites `u`, `546 - u` and the known sites of colour `b` contain a
Schur triple. -/
def Impossible (K : Known) (u : ℕ) (b : Fin 6) : Prop :=
  ∃ x ∈ sitesWith K u b, ∃ y ∈ sitesWith K u b, 0 < x ∧ 0 < y ∧ x + y ≤ 546 ∧
    x + y ∈ sitesWith K u b

instance (K : Known) (u : ℕ) (b : Fin 6) : Decidable (Impossible K u b) := by
  unfold Impossible; infer_instance

theorem impossible_sound {c : ℕ → Fin 6} (hc : Proper 546 c) {K : Known} (hK : Agrees c K)
    {u : ℕ} {b : Fin 6} (hu : c u = b) (hu' : c (546 - u) = b) (h : Impossible K u b) :
    False := by
  have hall : ∀ z ∈ sitesWith K u b, c z = b := by
    intro z hz
    simp only [sitesWith, List.mem_cons, List.mem_map, List.mem_filter] at hz
    rcases hz with rfl | rfl | ⟨p, ⟨hp, hpb⟩, rfl⟩
    · exact hu
    · exact hu'
    · rw [hK p hp]
      exact beq_iff_eq.mp hpb
  obtain ⟨x, hx, y, hy, h0, h1, h2, h3⟩ := h
  exact hc x y h0 h1 h2 ⟨(hall x hx).trans (hall y hy).symm, (hall y hy).trans (hall _ h3).symm⟩

/-- The selected colour of a known mixed difference. -/
def kEdge (K : Known) (t : ℕ) : Option (Fin 6) :=
  if colOf K (min t (546 - t)) = colOf K 546 then colOf K (546 - min t (546 - t))
  else colOf K (min t (546 - t))

section

variable {c : ℕ → Fin 6} {K : Known} {E : List ℕ}

theorem Setup.kEdge_eq (hs : Setup c K E) (hw : WellFormed K E) {t : ℕ} (ht : t ∈ E) :
    kEdge K t = some (edgeCol c t) := by
  have htc := (hw.1 t ht).2.2.1
  have hr : min t (546 - t) ∈ E := by
    rcases le_total t (546 - t) with h | h
    · rw [min_eq_left h]; exact ht
    · rw [min_eq_right h]; exact htc
  have hr' : 546 - min t (546 - t) ∈ E := (hw.1 _ hr).2.2.1
  unfold kEdge edgeCol selected rep
  rw [hs.known hw hr, hs.known hw hr', hs.last hw]
  by_cases h : c (min t (546 - t)) = c 546
  · simp [h]
  · simp [h]

theorem edgeCol_matched {t : ℕ} (ht : t ≤ 546) (hm : c t = c (546 - t)) :
    edgeCol c t = c t := by
  unfold edgeCol selected rep
  rcases le_total t (546 - t) with h | h
  · rw [min_eq_left h]
    split_ifs
    · exact hm.symm
    · rfl
  · rw [min_eq_right h, show 546 - (546 - t) = t by omega]
    split_ifs
    · rfl
    · exact hm.symm

end

/-- Every difference of colour `c 546` whose complement avoids `A` is
reserved. -/
def RLCheck (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (R : Finset ℕ) : Prop :=
  ∀ t ∈ E, colOf K t = colOf K 546 → (∀ a, colOf K (546 - t) = some a → a ∉ A) → t ∈ R

instance (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (R : Finset ℕ) :
    Decidable (RLCheck K E A R) := by
  unfold RLCheck; infer_instance

/-- One conflict pair, given by its larger difference `v` and the
difference `w = v - u`. -/
def CoverPair (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (b : Fin 6) (Cb : Finset ℕ)
    (v w : ℕ) : Prop :=
  w < v → colOf K v = some b → colOf K (546 - w) = some b →
    (∀ a, colOf K (546 - v) = some a → a ∉ A ∧ a ≠ b) →
    (∀ a, colOf K w = some a → a ∉ A ∧ a ≠ b) →
    (v - w ∈ E → colOf K (v - w) = some b →
      (∀ a, colOf K (546 - (v - w)) = some a → a ∉ A) → v - w ∈ Cb ∨ v ∈ Cb) ∧
    (v - w ∉ E → Impossible K (v - w) b ∨ v - w ∈ Cb ∨ v ∈ Cb)

set_option synthInstance.maxSize 2048 in
instance (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (b : Fin 6) (Cb : Finset ℕ) (v w : ℕ) :
    Decidable (CoverPair K E A b Cb v w) := by
  unfold CoverPair; infer_instance

/-- Every conflict pair `u < v` of colour `b` meets `Cb`. The larger
difference `v` and the difference `w = v - u` are mixed, so both lie in
`E`. -/
def CoverCheck (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (b : Fin 6) (Cb : Finset ℕ) :
    Prop :=
  ∀ v ∈ E, ∀ w ∈ E, CoverPair K E A b Cb v w

instance (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (b : Fin 6) (Cb : Finset ℕ) :
    Decidable (CoverCheck K E A b Cb) := by
  unfold CoverCheck; infer_instance

/-- Every packing pair has a forbidden difference. -/
def PackCheck (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (P : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, p.1 < p.2 ∧ p.2 < 546 ∧
    (p.2 - p.1 ∈ E → (∃ a ∈ A, colOf K (p.2 - p.1) = some a) ∨
      (∃ a ∈ A, colOf K (546 - (p.2 - p.1)) = some a)) ∧
    (p.2 - p.1 ∉ E → ∀ b : Fin 6, b ∉ A → colOf K 546 ≠ some b → Impossible K (p.2 - p.1) b)

instance (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (P : List (ℕ × ℕ)) :
    Decidable (PackCheck K E A P) := by
  unfold PackCheck; infer_instance

/-- The conclusion of `Marked` for one shape. -/
def MarkConcl (g n : ℕ) (T0 : Finset ℕ) (t₁ t₂ : ℕ) : Prop :=
  g ∣ t₁ ∧ g ∣ t₂ ∧ ∀ a ∈ T0, (a + t₁ / g) % n ∈ T0 → (a + t₂ / g) % n ∉ T0

instance (g n : ℕ) (T0 : Finset ℕ) (t₁ t₂ : ℕ) : Decidable (MarkConcl g n T0 t₁ t₂) := by
  unfold MarkConcl; infer_instance

/-- One pair of mixed differences from an apex. -/
def MarkPair (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (g n : ℕ) (T0 : Finset ℕ)
    (t₁ t₂ : ℕ) : Prop :=
  t₁ ≠ t₂ →
    (∀ a, colOf K t₁ = some a → a ∉ A) → (∀ a, colOf K (546 - t₁) = some a → a ∉ A) →
    (∀ a, colOf K t₂ = some a → a ∉ A) → (∀ a, colOf K (546 - t₂) = some a → a ∉ A) →
    kEdge K t₁ = kEdge K t₂ →
    ((t₂ + 546 - t₁) % 546 ∈ E → kEdge K t₁ = kEdge K ((t₂ + 546 - t₁) % 546) →
      MarkConcl g n T0 t₁ t₂) ∧
    ((t₂ + 546 - t₁) % 546 ∉ E → ∀ C, kEdge K t₁ = some C → C ∉ A →
      Impossible K ((t₂ + 546 - t₁) % 546) C ∨ MarkConcl g n T0 t₁ t₂)

set_option synthInstance.maxSize 2048 in
instance (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (g n : ℕ) (T0 : Finset ℕ) (t₁ t₂ : ℕ) :
    Decidable (MarkPair K E A g n T0 t₁ t₂) := by
  unfold MarkPair; infer_instance

/-- Every shape satisfies `MarkConcl`. -/
def MarkedCheck (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (g n : ℕ) (T0 : Finset ℕ) :
    Prop :=
  ∀ t₁ ∈ E, ∀ t₂ ∈ E, MarkPair K E A g n T0 t₁ t₂

instance (K : Known) (E : List ℕ) (A : Finset (Fin 6)) (g n : ℕ) (T0 : Finset ℕ) :
    Decidable (MarkedCheck K E A g n T0) := by
  unfold MarkedCheck; infer_instance

section

variable {c : ℕ → Fin 6} {K : Known} {E : List ℕ}

theorem Setup.rl (hs : Setup c K E) (hw : WellFormed K E) {A : Finset (Fin 6)}
    {R : Finset ℕ} (h : RLCheck K E A R) :
    ∀ t, 0 < t → t < 546 → c t = c 546 → c (546 - t) ∉ A → t ∈ R := by
  intro t h0 h1 hL hA
  have hE := hs.mem_of_mixed h0 h1 (fun e => ne_last_of_matched hs.proper h0 h1 e hL)
  exact h t hE (by rw [hs.known hw hE, hs.last hw, hL])
    (not_mem_of_known (hs.known hw (hw.1 t hE).2.2.1) hA)

theorem Setup.cover (hs : Setup c K E) (hw : WellFormed K E) {A : Finset (Fin 6)} {b : Fin 6}
    {Cb : Finset ℕ} (h : CoverCheck K E A b Cb) : Cover c A b Cb := by
  intro u v hu huv hv hcu hcv hAu hAv hAw hwb hvb hw'
  have hvE : v ∈ E := hs.mem_of_mixed (by omega) hv (fun e => hvb (e.symm.trans hcv))
  have hwE : v - u ∈ E := hs.mem_of_mixed (by omega) (by omega) (fun e => hwb (e.trans hw'))
  have hvc := (hw.1 v hvE).2.2.1
  have hwc := (hw.1 _ hwE).2.2.1
  have hk := h v hvE (v - u) hwE (by omega) (by rw [hs.known hw hvE, hcv])
    (by rw [hs.known hw hwc, hw'])
    (by
      intro a ha
      rw [hs.known hw hvc] at ha
      cases Option.some.inj ha
      exact ⟨hAv, hvb⟩)
    (by
      intro a ha
      rw [hs.known hw hwE] at ha
      cases Option.some.inj ha
      exact ⟨hAw, hwb⟩)
  rw [show v - (v - u) = u by omega] at hk
  by_cases huE : u ∈ E
  · exact hk.1 huE (by rw [hs.known hw huE, hcu])
      (not_mem_of_known (hs.known hw (hw.1 u huE).2.2.1) hAu)
  · rcases hk.2 huE with hi | h'
    · exact (impossible_sound hs.proper hs.agrees hcu
        ((hs.matched u hu (by omega) huE).symm.trans hcu) hi).elim
    · exact h'

theorem Setup.pack (hs : Setup c K E) (hw : WellFormed K E) {A : Finset (Fin 6)}
    {P : List (ℕ × ℕ)} (h : PackCheck K E A P) :
    ∀ p ∈ P, p.1 < p.2 ∧ (c (p.2 - p.1) ∈ A ∨ c (546 - (p.2 - p.1)) ∈ A) := by
  intro p hp
  obtain ⟨h1, h2, hE, hM⟩ := h p hp
  refine ⟨h1, ?_⟩
  by_cases hdE : p.2 - p.1 ∈ E
  · rcases hE hdE with ⟨a, ha, hk⟩ | ⟨a, ha, hk⟩
    · left
      rw [hs.known hw hdE] at hk
      rw [Option.some.inj hk]
      exact ha
    · right
      rw [hs.known hw (hw.1 _ hdE).2.2.1] at hk
      rw [Option.some.inj hk]
      exact ha
  · left
    by_contra hA
    have hm := hs.matched _ (by omega) (by omega) hdE
    have hne := ne_last_of_matched hs.proper (by omega) (by omega) hm
    refine impossible_sound hs.proper hs.agrees rfl hm.symm (hM hdE _ hA ?_)
    rw [hs.last hw]
    intro e
    exact hne (Option.some.inj e).symm

theorem Setup.marked (hs : Setup c K E) (hw : WellFormed K E) {A : Finset (Fin 6)}
    {g n : ℕ} {T0 : Finset ℕ} (h : MarkedCheck K E A g n T0) : Marked c A g n T0 := by
  intro t₁ t₂ hS
  obtain ⟨h01, h11, h02, h12, hne, m1, m2, a1, a1', a2, a2', _, _, e1, e2⟩ := hS
  have hE1 := hs.mem_of_mixed h01 h11 m1
  have hE2 := hs.mem_of_mixed h02 h12 m2
  have hk := h t₁ hE1 t₂ hE2 hne (not_mem_of_known (hs.known hw hE1) a1)
    (not_mem_of_known (hs.known hw (hw.1 _ hE1).2.2.1) a1')
    (not_mem_of_known (hs.known hw hE2) a2)
    (not_mem_of_known (hs.known hw (hw.1 _ hE2).2.2.1) a2')
    (by rw [hs.kEdge_eq hw hE1, hs.kEdge_eq hw hE2, e1])
  by_cases h3 : (t₂ + 546 - t₁) % 546 ∈ E
  · exact hk.1 h3 (by rw [hs.kEdge_eq hw hE1, hs.kEdge_eq hw h3, e2])
  · have h30 : 0 < (t₂ + 546 - t₁) % 546 := by omega
    have h31 : (t₂ + 546 - t₁) % 546 < 546 := Nat.mod_lt _ (by decide)
    have hm := hs.matched _ h30 h31 h3
    have hav := edgeCol_available hs.proper h01 h11
    have hnA : edgeCol c t₁ ∉ A := by
      rcases hav.2 with e | e
      · rw [← e]; exact a1
      · rw [← e]; exact a1'
    rcases hk.2 h3 _ (hs.kEdge_eq hw hE1) hnA with hi | hc
    · have hc3 : c ((t₂ + 546 - t₁) % 546) = edgeCol c t₁ := by
        rw [e2, edgeCol_matched h31.le hm]
      exact (impossible_sound hs.proper hs.agrees hc3 (hm.symm.trans hc3) hi).elim
    · exact hc

end

/-- The matched sites in `[1, 545]`. -/
def matchedSites (E : List ℕ) : Finset ℕ :=
  (Finset.range 546).filter fun t => 0 < t ∧ t ∉ E

/-- The largest number at most `cap` with the parity of `odd`. -/
def parityCap (cap : ℕ) (odd : Bool) : ℕ :=
  if cap % 2 = (if odd then 1 else 0) then cap else cap - 1

theorem le_parityCap {x cap : ℕ} {odd : Bool} (h : x ≤ cap)
    (hx : x % 2 = if odd then 1 else 0) : x ≤ parityCap cap odd := by
  unfold parityCap
  cases odd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;> split_ifs <;> omega

/-- The parity-adjusted caps sum to fewer than the matched sites, whatever
colour 273 has. -/
def CountCheck (K : Known) (E : List ℕ) (L : Fin 6) (cap : Fin 6 → ℕ) : Prop :=
  273 ∉ E ∧ ∀ m : Fin 6, m ≠ L → ¬ Impossible K 273 m →
    ∑ d ∈ Finset.univ.erase L, parityCap (cap d) (decide (d = m)) < (matchedSites E).card

instance (K : Known) (E : List ℕ) (L : Fin 6) (cap : Fin 6 → ℕ) :
    Decidable (CountCheck K E L cap) := by
  unfold CountCheck; infer_instance

section

variable {c : ℕ → Fin 6} {K : Known} {E : List ℕ}

/-- The matched sites of colour `d`, together with the known endpoints of
colour `d`, fit in the capacity and the cover. -/
theorem Setup.matched_colour_card (hs : Setup c K E) (hw : WellFormed K E) {d : Fin 6}
    {Fd : ℕ} {Cd : Finset ℕ} (hF : Cap c {d} Fd) (hcov : Cover c ∅ d Cd) :
    ((matchedSites E).filter fun t => c t = d).card +
      (E.toFinset.filter fun t => colOf K t = some d).card ≤ Fd + Cd.card := by
  classical
  have hsites := colour_sites_card hs.proper hF hcov
  have hdisj : Disjoint ((matchedSites E).filter fun t => c t = d)
      (E.toFinset.filter fun t => colOf K t = some d) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    simp only [matchedSites, Finset.mem_filter] at ht
    simp only [Finset.mem_filter, List.mem_toFinset] at ht'
    exact ht.1.2.2 ht'.1
  have hsub : ((matchedSites E).filter fun t => c t = d) ∪
      (E.toFinset.filter fun t => colOf K t = some d) ⊆
      (Finset.range 546).filter fun t => 0 < t ∧ c t = d := by
    intro t ht
    simp only [Finset.mem_union, matchedSites, Finset.mem_filter, List.mem_toFinset] at ht
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases ht with ⟨⟨h1, h2, _⟩, h3⟩ | ⟨h1, h2⟩
    · exact ⟨Finset.mem_range.mp h1, h2, h3⟩
    · have hb := hw.1 t h1
      rw [hs.known hw h1] at h2
      exact ⟨hb.2.1, hb.1, Option.some.inj h2⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card hsub).trans hsites

theorem Setup.matched_colour_parity (hs : Setup c K E) (hw : WellFormed K E) (h273 : 273 ∉ E)
    (d : Fin 6) : ((matchedSites E).filter fun t => c t = d).card % 2 =
      if decide (d = c 273) then 1 else 0 := by
  classical
  rw [card_mod_two_of_symm]
  · simp only [matchedSites, Finset.mem_filter, Finset.mem_range]
    by_cases h : d = c 273
    · simp [h, h273]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, ite_eq_right_iff]
      intro h'
      exact absurd h'.2.symm h
  · intro t ht
    simp only [matchedSites, Finset.mem_filter, Finset.mem_range] at ht
    exact ⟨ht.1.2.1, ht.1.1⟩
  · intro t ht
    simp only [matchedSites, Finset.mem_filter, Finset.mem_range] at ht ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := ht
    have hc : 546 - t ∉ E := by
      intro e
      have := (hw.1 _ e).2.2.1
      rw [show 546 - (546 - t) = t by omega] at this
      exact h3 this
    exact ⟨⟨by omega, by omega, hc⟩, (hs.matched t h2 h1 h3).symm.trans h4⟩

/-- The final count of a leaf. -/
theorem Setup.leaf_false (hs : Setup c K E) (hw : WellFormed K E) {L : Fin 6}
    (hL : colOf K 546 = some L) (F : Fin 6 → ℕ) (C : Fin 6 → Finset ℕ)
    (hF : ∀ d, d ≠ L → Cap c {d} (F d)) (hcov : ∀ d, d ≠ L → CoverCheck K E ∅ d (C d))
    (hcount : CountCheck K E L fun d =>
      F d + (C d).card - (E.toFinset.filter fun t => colOf K t = some d).card) : False := by
  classical
  have hL' : c 546 = L := by
    rw [hs.last hw] at hL
    exact Option.some.inj hL
  obtain ⟨h273, hsum⟩ := hcount
  have h273m := hs.matched 273 (by decide) (by decide) h273
  have hmL : c 273 ≠ L := hL' ▸ ne_last_of_matched hs.proper (by decide) (by decide) h273m
  have hmi : ¬ Impossible K 273 (c 273) := fun hi =>
    impossible_sound hs.proper hs.agrees rfl h273m.symm hi
  have hlt := hsum (c 273) hmL hmi
  simp only at hlt
  have hfib := Finset.card_eq_sum_card_fiberwise (f := c) (s := matchedSites E)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ L)] at hfib
  have hLz : ((matchedSites E).filter fun t => c t = L).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht e
    simp only [matchedSites, Finset.mem_filter, Finset.mem_range] at ht
    exact ne_last_of_matched hs.proper ht.2.1 ht.1 (hs.matched t ht.2.1 ht.1 ht.2.2)
      (e.trans hL'.symm)
  have hle : ∑ d ∈ Finset.univ.erase L, ((matchedSites E).filter fun t => c t = d).card ≤
      ∑ d ∈ Finset.univ.erase L, parityCap (F d + (C d).card -
        (E.toFinset.filter fun t => colOf K t = some d).card) (decide (d = c 273)) := by
    apply Finset.sum_le_sum
    intro d hd
    have hdL := (Finset.mem_erase.mp hd).1
    have hb := hs.matched_colour_card hw (hF d hdL) (hs.cover hw (hcov d hdL))
    exact le_parityCap (by omega) (hs.matched_colour_parity hw h273 d)
  omega

end

section

variable {c : ℕ → Fin 6} {K : Known} {E : List ℕ}

theorem Setup.lastL (hs : Setup c K E) (hw : WellFormed K E) {L : Fin 6}
    (hL : colOf K 546 = some L) : c 546 = L := by
  rw [hs.last hw] at hL
  exact Option.some.inj hL

/-- `cap_all` for a known colour of 546. -/
theorem Setup.all (hs : Setup c K E) (hw : WellFormed K E) {L : Fin 6}
    (hL : colOf K 546 = some L) : Cap c (Finset.univ.erase L) 1 := by
  rw [← hs.lastL hw hL]
  exact cap_all hs.proper

/-- `cap_pivot` with decidable hypotheses. -/
theorem Setup.pivot (hs : Setup c K E) (hw : WellFormed K E) {L : Fin 6}
    (hL : colOf K 546 = some L) {A : Finset (Fin 6)}
    (R : Finset ℕ) (C : Fin 6 → Finset ℕ) (P : List (ℕ × ℕ)) (F : Fin 6 → ℕ)
    (hF : ∀ b, b ∉ A → b ≠ L → Cap c (insert b A) (F b))
    (hRL : RLCheck K E A R) (hCR : ∀ b, C b ⊆ R)
    (hcov : ∀ b, b ∉ A → b ≠ L → CoverCheck K E A b (C b))
    (hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R) (hPf : PackCheck K E A P)
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup) {n : ℕ}
    (hn : 1 + (∑ b ∈ (Finset.univ \ A).erase L, F b) + R.card ≤ n + P.length) :
    Cap c A n := by
  have hL' := hs.lastL hw hL
  subst hL'
  exact cap_pivot hs.proper R C P F hF (hs.rl hw hRL) hCR
    (fun b hb hbL => hs.cover hw (hcov b hb hbL)) hPR (hs.pack hw hPf) hnd hn

/-- `cap_pivot_div` with decidable hypotheses. -/
theorem Setup.pivotDiv (hs : Setup c K E) (hw : WellFormed K E) {L : Fin 6}
    (hL : colOf K 546 = some L) {A : Finset (Fin 6)}
    (R : Finset ℕ) (C : Fin 6 → Finset ℕ) (P : List (ℕ × ℕ)) (F : Fin 6 → ℕ)
    (hF : ∀ b, b ∉ A → b ≠ L → Cap c (insert b A) (F b))
    (hRL : RLCheck K E A R) (hCR : ∀ b, C b ⊆ R)
    (hcov : ∀ b, b ∉ A → b ≠ L → CoverCheck K E A b (C b))
    (hPR : ∀ p ∈ P, p.1 ∈ R ∧ p.2 ∈ R) (hPf : PackCheck K E A P)
    (hnd : (P.flatMap fun p => [p.1, p.2]).Nodup)
    (gen : List ℕ) (hgen : ∀ t ∈ gen, t ∈ R ∧ t ∉ P.flatMap fun p => [p.1, p.2])
    {g size : ℕ} (hg : 0 < g) (hgd : g ∣ 546) (hgs : gen.sum % 546 = g % 546)
    (hsize : 1 + (∑ b ∈ (Finset.univ \ A).erase L, F b) + R.card = size + P.length)
    (hndvd : ¬ 546 / g ∣ size) : Cap c A (size - 1) := by
  have hL' := hs.lastL hw hL
  subst hL'
  exact cap_pivot_div hs.proper R C P F hF (hs.rl hw hRL) hCR
    (fun b hb hbL => hs.cover hw (hcov b hb hbL)) hPR (hs.pack hw hPf) hnd gen hgen hg hgd
    hgs hsize hndvd

/-- `cap_marks` with decidable hypotheses. -/
theorem Setup.marks (hs : Setup c K E) (hw : WellFormed K E) {L : Fin 6}
    (hL : colOf K 546 = some L) {A : Finset (Fin 6)} {r : ℕ}
    (hK : ((Finset.univ \ A).erase L).card ≤ r) {g n : ℕ} (hgn : g * n = 546)
    {T0 : Finset ℕ} (hT0 : ∀ a ∈ T0, a < n) (hM : MarkedCheck K E A g n T0) {m : ℕ}
    (hm : n * (ramseyBound r - 1) < (m + 1) * T0.card) : Cap c A m := by
  have hL' := hs.lastL hw hL
  subst hL'
  exact cap_marks hs.proper hK hgn hT0 (hs.marked hw hM) hm

end

end ClassicalSchur.FreeSetCapacity
