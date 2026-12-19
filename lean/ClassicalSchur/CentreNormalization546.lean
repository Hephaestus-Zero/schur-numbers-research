/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.Reflection546Force
import ClassicalSchur.ObstructionClosureProducers546

/-!
# Choosing the terminal colour at a central site

Keep the mixed labels fixed. If neither central site has the terminal
colour and adding one would preserve sum-freeness, give it that colour.
This produces a representative and need not preserve the original word.
-/

namespace ClassicalSchur.Reflection546.Centre
open ObstructionClosure546

/-- Every mixed label except the central label has the terminal colour
on the low side. -/
def Low (c : Nat → Fin 6) : Prop :=
  ∀ a ∈ mixedLabels c, a ≠ 182 → c a = c 546

def sites (S : List Nat) (z : Nat) : List Nat :=
  546 :: z :: S.filter (fun a => decide (a ≠ 182))

def allowed (S : List Nat) (z : Nat) : Bool :=
  let T := sites S z
  T.all fun x => T.all fun y => decide (x+y ∉ T)

/-- Zero records that neither centre site is terminal. Retain it only
when adding either centre site creates a terminal-coloured triple. -/
def choices (S : List Nat) : List Nat :=
  if allowed S 182 then
    if allowed S 364 then [182,364] else [182]
  else if allowed S 364 then [364] else [0]

def position (c : Nat → Fin 6) : Nat :=
  if c 182 = c 546 then 182 else if c 364 = c 546 then 364 else 0

def put (c : Nat → Fin 6) (z : Nat) (i : Nat) : Fin 6 :=
  if i = z then c 546 else c i

private theorem mem_sites {S : List Nat} {z i : Nat} :
    i ∈ sites S z ↔ i = 546 ∨ i = z ∨ (i ∈ S ∧ i ≠ 182) := by
  simp [sites]

private theorem allowed_of_terminal {c : Nat → Fin 6} (hc : Proper c)
    (hl : Low c) {z : Nat} (hz : z = 182 ∨ z = 364) (he : c z = c 546) :
    allowed (mixedLabels c) z = true := by
  have bound (i : Nat) (hi : i ∈ sites (mixedLabels c) z) :
      0 < i ∧ i ≤ 546 ∧ c i = c 546 := by
    rcases mem_sites.mp hi with rfl | rfl | ⟨ha,hn⟩
    · exact ⟨by decide,by decide,rfl⟩
    · exact ⟨by omega,by omega,he⟩
    · obtain ⟨hp,hb,_⟩ := mem_mixedLabels.mp ha
      exact ⟨hp,by omega,hl i ha hn⟩
  unfold allowed
  apply List.all_eq_true.mpr
  intro x hx
  apply List.all_eq_true.mpr
  intro y hy
  apply decide_eq_true
  intro hxy
  obtain ⟨px,_,ex⟩ := bound x hx
  obtain ⟨py,_,ey⟩ := bound y hy
  obtain ⟨_,hb,ez⟩ := bound _ hxy
  exact hc x y px py hb ⟨ex.trans ey.symm,ey.trans ez.symm⟩

private theorem terminal_location {c : Nat → Fin 6} (hc : Proper c)
    (hl : Low c) {t : Nat} (ht : 0 < t) (ht' : t ≤ 546) (he : c t = c 546) :
    t = 546 ∨ t = 182 ∨ t = 364 ∨ (t ∈ mixedLabels c ∧ t ≠ 182) := by
  by_cases h546 : t = 546
  · exact Or.inl h546
  have hm : MixedPairCore.rep 546 t ∈ mixedLabels c :=
    endpoint_colour_is_mixed hc ht (by omega) he
  by_cases h : MixedPairCore.rep 546 t = 182
  · unfold MixedPairCore.rep at h
    omega
  have hv := hl _ hm h
  have hr := (mem_mixedLabels.mp hm).2.2
  unfold MixedPairCore.rep at hm h hv hr
  rcases Nat.le_total t (546-t) with hle | hle
  · rw [Nat.min_eq_left hle] at hm h
    exact .inr (.inr (.inr ⟨hm,h⟩))
  · rw [Nat.min_eq_right hle] at hv hr
    rw [show 546-(546-t)=t by omega] at hr
    exact False.elim (hr (hv.trans he.symm))

/-- Changing a single central site preserves properness when the new
terminal class is sum-free and the opposite site is nonterminal. -/
theorem proper_put {c : Nat → Fin 6} (hc : Proper c) (hl : Low c) {z : Nat}
    (hz : z = 182 ∨ z = 364) (ho : c (546-z) ≠ c 546)
    (ha : allowed (mixedLabels c) z = true) : Proper (put c z) := by
  have inside {t : Nat} (ht : 0 < t) (hb : t ≤ 546) (he : put c z t = c 546) :
      t ∈ sites (mixedLabels c) z := by
    apply mem_sites.mpr
    by_cases h : t = z
    · exact .inr (.inl h)
    have e : c t = c 546 := by simpa [put,h] using he
    have hd : t ≠ 546-z := fun eq => ho (eq ▸ e)
    rcases terminal_location hc hl ht hb e with h1 | h2 | h3 | h4
    · exact .inl h1
    · omega
    · omega
    · exact .inr (.inr h4)
  have old {t : Nat} (hne : put c z t ≠ c 546) : put c z t = c t := by
    by_cases h : t = z
    · exact False.elim (hne (by simp [put,h]))
    · simp [put,h]
  intro x y hx hy hxy h
  obtain ⟨e,f⟩ := h
  by_cases he : put c z y = c 546
  · have h1 := inside hx (by omega) (e.trans he)
    have h2 := inside hy (by omega) he
    have h3 := inside (by omega) hxy (f.symm.trans he)
    have h4 := List.all_eq_true.mp (List.all_eq_true.mp ha x h1) y h2
    exact of_decide_eq_true h4 h3
  · have ex := old (t := x) (fun h => he (e.symm.trans h))
    have ey := old he
    have ez := old (t := x+y) (fun h => he (f.trans h))
    exact hc x y hx hy hxy
      ⟨ex.symm.trans (e.trans ey),ey.symm.trans (f.trans ez)⟩

/-- The central pair is mixed before and after the edit. -/
theorem mixedLabels_put {c : Nat → Fin 6} (hc : Proper c) {z : Nat}
    (hz : z = 182 ∨ z = 364) (ho : c (546-z) ≠ c 546) :
    mixedLabels (put c z) = mixedLabels c := by
  have hm : c 182 ≠ c 364 := MixedPair546.mixed182 hc
  unfold mixedLabels
  apply List.filter_congr
  intro a ha
  obtain ⟨i,hi,he⟩ := List.mem_range'.mp ha
  by_cases h : a = 182
  · rw [h]
    change decide (put c z 182 ≠ put c z 364) = decide (c 182 ≠ c 364)
    rcases hz with rfl | rfl
    · have hn : c 546 ≠ c 364 := ho.symm
      simp [put,hn,hm]
    · have hn : c 182 ≠ c 546 := ho
      simp [put,hn,hm]
  · have h1 : a ≠ z := by omega
    have h2 : 546-a ≠ z := by omega
    simp [put,h1,h2]

private theorem choose182 {S : List Nat} (h : allowed S 182 = true) :
    182 ∈ choices S := by
  cases ha : allowed S 364 <;> simp [choices,h,ha]

private theorem choose364 {S : List Nat} (h : allowed S 364 = true) :
    364 ∈ choices S := by
  cases ha : allowed S 182 <;> simp [choices,h,ha]

/-- Some proper representative has a retained position, with the same
support and the same colours at every site outside the central pair. -/
theorem normalize {c : Nat → Fin 6} (hc : Proper c) (hl : Low c) :
    ∃ d, Proper d ∧ mixedLabels d = mixedLabels c ∧
      (∀ i, i ≠ 182 → i ≠ 364 → d i = c i) ∧ position d ∈ choices (mixedLabels c) := by
  by_cases he : c 182 = c 546
  · refine ⟨c,hc,rfl,fun _ _ _ => rfl,?_⟩
    rw [position,ite_eq_left he]
    exact choose182 (allowed_of_terminal hc hl (.inl rfl) he)
  by_cases hf : c 364 = c 546
  · refine ⟨c,hc,rfl,fun _ _ _ => rfl,?_⟩
    rw [position,ite_eq_right he,ite_eq_left hf]
    exact choose364 (allowed_of_terminal hc hl (.inr rfl) hf)
  by_cases ha : allowed (mixedLabels c) 182 = true
  · refine ⟨put c 182,proper_put hc hl (.inl rfl) hf ha,
      mixedLabels_put hc (.inl rfl) hf,?_,?_⟩
    · intro i hi _
      simp [put,hi]
    · simpa [position,put] using choose182 ha
  by_cases hb : allowed (mixedLabels c) 364 = true
  · refine ⟨put c 364,proper_put hc hl (.inr rfl) he hb,
      mixedLabels_put hc (.inr rfl) he,?_,?_⟩
    · intro i _ hi
      simp [put,hi]
    · simpa [position,put,he] using choose364 hb
  exact ⟨c,hc,rfl,fun _ _ _ => rfl,by simp [position,he,hf,choices,ha,hb]⟩

/-- For all groups outside the initial thirteen, only position 364
remains after normalization. -/
theorem allowed_noninitial {g : Group} (hg : g ≠ .initial13)
    {S : List Nat} (hS : S ∈ supports g) :
    allowed S 182 = false ∧ allowed S 364 = true := by
  have table : (supports g).all (fun D => !allowed D 182 && allowed D 364) = true := by
    cases g with
    | initial13 => exact False.elim (hg rfl)
    | _ => decide +kernel
  simpa only [Bool.and_eq_true,Bool.not_eq_true'] using List.all_eq_true.mp table S hS

/-- Reduce any of the five noninitial supports to a representative with
terminal site 364. The only site that might change is 364. -/
theorem at364 {c : Nat → Fin 6} (hc : Proper c) (hf : MixedPairCore.NoFive)
    {g : Group} (hg : g ≠ .initial13) (hr : InRow c (.listed g)) :
    ∃ d, Proper d ∧ InRow d (.listed g) ∧ d 364 = d 546 ∧
      mixedLabels d = mixedLabels c ∧ ∀ i, i ≠ 364 → d i = c i := by
  have hl : Low c := listed_row_low_endpoint18 hc hf hr
  have ha := allowed_noninitial hg hr.2
  have h182 : c 182 ≠ c 546 := fun he =>
    Bool.false_ne_true (ha.1.symm.trans (allowed_of_terminal hc hl (.inl rfl) he))
  have hlabels := mixedLabels_put hc (.inr rfl) h182
  refine ⟨put c 364,proper_put hc hl (.inr rfl) h182 ha.2,?_,?_,hlabels,?_⟩
  · unfold InRow
    rw [hlabels]
    exact hr
  · simp [put]
  · intro i hi
    simp [put,hi]

/-- The finite census counts support and central position together. -/
def census (g : Group) : List (List Nat × Nat) :=
  (supports g).flatMap fun S => (choices S).map fun z => (S,z)

theorem representative {c : Nat → Fin 6} (hc : Proper c) (hf : MixedPairCore.NoFive)
    {g : Group} (hr : InRow c (.listed g)) :
    ∃ d, Proper d ∧ mixedLabels d = mixedLabels c ∧
      (∀ i, i ≠ 182 → i ≠ 364 → d i = c i) ∧ (mixedLabels d,position d) ∈ census g := by
  obtain ⟨d,hd,he,hs,hm⟩ := normalize hc (listed_row_low_endpoint18 hc hf hr)
  refine ⟨d,hd,he,hs,?_⟩
  rw [he]
  exact List.mem_flatMap.mpr ⟨_,hr.2,List.mem_map.mpr ⟨_,hm,rfl⟩⟩

/-- The position and support specify the entire terminal class. -/
theorem terminal_sites {c : Nat → Fin 6} (hc : Proper c) (hl : Low c)
    {t : Nat} (ht : 0 < t) (hb : t ≤ 546) :
    c t = c 546 ↔ t ∈ sites (mixedLabels c) (position c) := by
  rw [mem_sites]
  constructor
  · intro he
    rcases terminal_location hc hl ht hb he with h | h | h | h
    · exact .inl h
    · subst t
      exact .inr (.inl (by simp [position,he]))
    · subst t
      have hn : c 182 ≠ c 546 := fun e => MixedPair546.mixed182 hc (e.trans he.symm)
      exact .inr (.inl (by simp [position,hn,he]))
    · exact .inr (.inr h)
  · rintro (rfl | hp | ⟨ha,hn⟩)
    · rfl
    · unfold position at hp
      split at hp
      · subst t
        assumption
      · split at hp
        · subst t
          assumption
        · omega
    · exact hl t ha hn

def groups : List Group := [.initial13,.sevenPair,.sevenLast,.signature905,.otherSignatures]

/-- Every proper word with four splits has a representative in the
22-entry census. Its terminal sites in the interval are exactly the
ones prescribed by the support and position, with zero ignored. -/
theorem normalized_four {c : Nat → Fin 6} (hc : Proper c) (hf : MixedPairCore.NoFive)
    (h4 : (mixedLabels c).length = 4) :
    ∃ d, Proper d ∧ mixedLabels d = mixedLabels c ∧
      (∀ i, i ≠ 182 → i ≠ 364 → d i = c i) ∧
      (mixedLabels d,position d) ∈ groups.flatMap census ∧
      ∀ t, 0 < t → t ≤ 546 → (d t = d 546 ↔ t ∈ sites (mixedLabels d) (position d)) := by
  obtain ⟨g,hr⟩ : ∃ g, InRow c (.listed g) := by
    rcases remaining_rows_of_noFive hc hf with h | h | h
    · exact h
    · change (mixedLabels c).length = 5 at h
      omega
    · have : 6 ≤ (mixedLabels c).length := h.1
      omega
  obtain ⟨d,hd,he,hs,hm⟩ := representative hc hf hr
  have hg : g ∈ groups := by cases g <;> decide
  have hdrow : InRow d (.listed g) := by
    unfold InRow
    rw [he]
    exact hr
  exact ⟨d,hd,he,hs,List.mem_flatMap.mpr ⟨g,hg,hm⟩,
    fun _ ht hb => terminal_sites hd (listed_row_low_endpoint18 hd hf hdrow) ht hb⟩

/-- The raw list always includes the option of using neither central site.
There are 37 candidates before the edit and 22 after it. -/
theorem census_counts :
    (groups.flatMap fun g => (supports g).flatMap fun S =>
      0 :: [182,364].filter (allowed S)).length = 37 ∧
    (groups.flatMap census).length = 22 ∧ (groups.flatMap census).Nodup ∧
    (census .initial13).length = 17 ∧ (census .sevenPair).length = 2 ∧
    (census .sevenLast).length = 1 ∧ (census .signature905).length = 1 ∧
    (census .otherSignatures).length = 1 := by
  decide +kernel

/-- Exactly three supports retain the zero marker. -/
theorem neither_cases :
    ((groups.flatMap census).filter (fun e => e.2 == 0)).map Prod.fst =
      [[26,156,182,208],[52,130,182,234],[78,104,182,260]] := by
  decide +kernel

end ClassicalSchur.Reflection546.Centre
