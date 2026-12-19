/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SevenPullback
import ClassicalSchur.ObstructionClosure546

/-!
# Two pullbacks for the last multiples-of-seven support

In each pullback only the positions 105 and 140 may be mixed. The two
mixed occurrences in a monochromatic triple therefore have to occur in
35 + 105 = 140, allowing the two summands to be interchanged.
-/

namespace ClassicalSchur.Reflection546.SevenLastEndpoints
open MixedPairCore

/-- Only these two indices may give mixed pairs in the first 161 positions.
There is no restriction here on labels outside this pullback. -/
def Sparse (c : Nat → Fin 6) (u : Nat) : Prop :=
  ∀ i, 0 < i → i ≤ 161 → Mixed 546 c (p u i) → i = 105 ∨ i = 140

private theorem force35 {c : Nat → Fin 6} {u v : Nat} (hc : Proper 546 c)
    (hf : NoFive) (hu : u * v % 546 = 1) (hs : Sparse c u) :
    c (p u 35) = c (546 - p u 35) ∧
    c (p u 35) = c (selected (n := 546) c (p u 105)) ∧
    c (p u 35) = c (selected (n := 546) c (p u 140)) := by
  let D := labels.filter fun r => c r ≠ c (546-r)
  have hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D :=
    fun _ ha hm => List.mem_filter.mpr ⟨ha, decide_eq_true hm⟩
  have hpos (i : Nat) (hi : 0 < i) (hb : i ≤ 161) : 0 < u*i%546 :=
    positive hu hi (by omega)
  let d (i : Nat) := c (selected (n := 546) c (p u i))
  have hd (i : Nat) (hi : 0 < i) (hb : i ≤ 161) : Available 546 c (p u i) (d i) := by
    have hp := rep_bounds (hpos i hi hb) (Nat.mod_lt (u*i) (by decide))
    exact selected_available hc hp.1 hp.2
  have index {i : Nat} (hi : 0 < i) (hb : i ≤ 161) (hm : p u i ∈ D) :
      i = 105 ∨ i = 140 :=
    hs i hi hb (show c (p u i) ≠ c (546 - p u i) from
      of_decide_eq_true (List.mem_filter.mp hm).2)
  obtain ⟨x,y,hx,hy,hxy,exy,eyz,hm⟩ := mono_two_support hc hf hD hpos hd
  have pair : (x = 35 ∧ y = 105) ∨ (x = 105 ∧ y = 35) := by
    rcases hm with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
    · have := index hx (by omega) a
      have := index hy (by omega) b
      omega
    · have := index hx (by omega) a
      have := index (by omega) hxy b
      omega
    · have := index hy (by omega) a
      have := index (by omega) hxy b
      omega
  have h35 : c (p u 35) = c (546 - p u 35) := by
    apply Classical.byContradiction
    intro h
    have := hs 35 (by decide) (by decide) h
    omega
  have he : c (p u 35) = d 35 := by
    rcases (hd 35 (by decide) (by decide)).2 with h | h
    · exact h
    · exact h35.trans h
  refine ⟨h35, ?_⟩
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨he.trans exy, he.trans (exy.trans eyz)⟩
  · exact ⟨he.trans exy.symm, he.trans eyz⟩

private theorem sparse_of_test {c : Nat → Fin 6} {u v : Nat}
    (hu : u * v % 546 = 1)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ [56,182,231,238])
    (check : (List.range' 1 161).all (fun i =>
      !(decide (p u i ∈ [56,182,231,238])) || decide (i = 105 ∨ i = 140)) = true) :
    Sparse c u := by
  intro i hi hb hm
  have hr := rep_bounds (positive hu hi (by omega)) (Nat.mod_lt (u*i) (by decide))
  have hmem : p u i ∈ [56,182,231,238] := hD _ (mem_labels.mpr ⟨hr.1,p_le u i⟩) hm
  have hi' := List.all_eq_true.mp check i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
  simpa only [hmem, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] using hi'

set_option maxRecDepth 10000 in
theorem sparse_of_support {c : Nat → Fin 6}
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ [56,182,231,238]) :
    Sparse c 23 ∧ Sparse c 29 :=
  ⟨sparse_of_test (v := 95) (by decide) hD (by decide +kernel),
   sparse_of_test (v := 113) (by decide) hD (by decide +kernel)⟩

/-- The high endpoints of 56, 231 and 238 have colour `c 315`. The remaining
choice at 364 is the terminal colour or a colour outside the three
distinct colours at 546, 315 and 182. -/
structure Profile (c : Nat → Fin 6) : Prop where
  low56 : c 56 = c 546
  low231 : c 231 = c 546
  low238 : c 238 = c 546
  high490 : c 490 = c 315
  high308 : c 308 = c 315
  match259 : c 259 = c 315
  match287 : c 287 = c 315
  match77 : c 77 = c 315
  match469 : c 469 = c 315
  high_ne_last : c 315 ≠ c 546
  left_ne_last : c 182 ≠ c 546
  left_ne_high : c 182 ≠ c 315
  right_ne_high : c 364 ≠ c 315
  left_ne_right : c 182 ≠ c 364

/-- The centre has at most two equality patterns. At 364 one sees the
terminal colour or a fourth colour. -/
theorem Profile.centre_cases {c : Nat → Fin 6} (h : Profile c) :
    c 364 = c 546 ∨ (c 364 ≠ c 546 ∧ c 364 ≠ c 315 ∧ c 364 ≠ c 182) := by
  by_cases e : c 364 = c 546
  · exact Or.inl e
  · exact Or.inr ⟨e, h.right_ne_high, h.left_ne_right.symm⟩

/-- The colour profile forces all four labels to be mixed. This direction
does not require an upper bound on the mixed support. -/
theorem Profile.forced_labels {c : Nat → Fin 6} (h : Profile c)
    (a : Nat) (ha : a ∈ [56,182,231,238]) : Mixed 546 c a := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact fun e => h.high_ne_last (h.high490.symm.trans (e.symm.trans h.low56))
  · exact h.left_ne_right
  · exact fun e => h.high_ne_last (e.symm.trans h.low231)
  · exact fun e => h.high_ne_last (h.high308.symm.trans (e.symm.trans h.low238))

/-- Under support containment the only optional terminal-coloured site
below 546 is 364. -/
theorem Profile.terminal_sites {c : Nat → Fin 6} (h : Profile c) (hc : Proper 546 c)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ [56,182,231,238])
    {t : Nat} (ht : 0 < t) (hb : t < 546) :
    c t = c 546 ↔ t = 56 ∨ t = 231 ∨ t = 238 ∨ (t = 364 ∧ c 364 = c 546) := by
  constructor
  · intro he
    have hm : Mixed 546 c t := by
      intro hm
      apply hc t (546-t) ht (by omega) (by omega)
      rw [show t + (546-t) = 546 by omega]
      exact ⟨hm,hm.symm.trans he⟩
    have ha := hD (rep 546 t) (mem_labels.mpr (by unfold rep; omega)) ((mixed_rep hb).mpr hm)
    simp only [rep, List.mem_cons, List.not_mem_nil, or_false] at ha
    have n182 : t ≠ 182 := by rintro rfl; exact h.left_ne_last he
    have n315 : t ≠ 315 := by rintro rfl; exact h.high_ne_last he
    have n490 : t ≠ 490 := by rintro rfl; exact h.high_ne_last (h.high490.symm.trans he)
    have n308 : t ≠ 308 := by rintro rfl; exact h.high_ne_last (h.high308.symm.trans he)
    by_cases h364 : t = 364
    · exact .inr (.inr (.inr ⟨h364,h364 ▸ he⟩))
    · omega
  · rintro (rfl | rfl | rfl | ⟨rfl,he⟩)
    · exact h.low56
    · exact h.low231
    · exact h.low238
    · exact he

private theorem orientation {c : Nat → Fin 6} {r : Nat} {a : Fin 6}
    (hs : c (selected (n := 546) c r) = a) (hne : c r ≠ a) :
    c r = c 546 ∧ c (546-r) = a := by
  unfold selected at hs
  split at hs
  · exact ⟨by assumption, hs⟩
  · exact False.elim (hne hs)

/-- The two pullbacks suffice, with no premise on the orientation of
any pair and no need to know the number of mixed labels. -/
theorem of_sparse {c : Nat → Fin 6} (hc : Proper 546 c) (hf : NoFive)
    (h23 : Sparse c 23) (h29 : Sparse c 29) : Profile c := by
  obtain ⟨h287,s231,s56⟩ := force35 (v := 95) hc hf (by decide) h23
  obtain ⟨h469,s231',s238⟩ := force35 (v := 113) hc hf (by decide) h29
  change c 259 = c 287 at h287
  change c 77 = c 469 at h469
  change c 259 = c (selected (n := 546) c 231) at s231
  change c 77 = c (selected (n := 546) c 231) at s231'
  change c 259 = c (selected (n := 546) c 56) at s56
  change c 77 = c (selected (n := 546) c 238) at s238
  have h77 : c 77 = c 259 := s231'.trans s231.symm
  have no231 : c 231 ≠ c 259 := by
    intro e
    rcases (selected_available (r := 56) hc (by decide) (by decide)).2 with h | h
    · exact hc 56 231 (by decide) (by decide) (by decide)
        ⟨(h.trans s56.symm).trans e.symm, e.trans h287⟩
    · exact hc 231 259 (by decide) (by decide) (by decide)
        ⟨e, s56.trans h.symm⟩
  obtain ⟨l231,h315⟩ := orientation s231.symm no231
  change c 315 = c 259 at h315
  have no56 : c 56 ≠ c 259 := fun h =>
    hc 56 259 (by decide) (by decide) (by decide) ⟨h, h315.symm⟩
  have no238 : c 238 ≠ c 259 := fun h =>
    hc 238 77 (by decide) (by decide) (by decide) ⟨h.trans h77.symm, h77.trans h315.symm⟩
  obtain ⟨l56,h490⟩ := orientation s56.symm no56
  obtain ⟨l238,h308⟩ := orientation (s238.symm.trans h77) no238
  have h259 := h315.symm
  have h77' := h77.trans h259
  have h287' := h287.symm.trans h259
  refine ⟨l56,l231,l238,h490.trans h259,h308.trans h259,h259,h287',h77',
    h469.symm.trans h77',?_,?_,?_,?_,?_⟩
  · exact fun h => no231 ((l231.trans h.symm).trans h315)
  · exact fun h => hc 56 182 (by decide) (by decide) (by decide)
      ⟨l56.trans h.symm, h.trans l238.symm⟩
  · exact fun h => hc 77 182 (by decide) (by decide) (by decide)
      ⟨h77'.trans h.symm, h.trans h315⟩
  · exact fun h => hc 287 77 (by decide) (by decide) (by decide)
      ⟨h287'.trans h77'.symm, h77'.trans h.symm⟩
  · exact fun h => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,h⟩

/-- The bound on the mixed support can be used directly. -/
theorem of_support {c : Nat → Fin 6} (hc : Proper 546 c) (hf : NoFive)
    (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ [56,182,231,238]) : Profile c :=
  let h := sparse_of_support hD
  of_sparse hc hf h.1 h.2

open ObstructionClosure546

/-- Translate the closure row to the folded labels used in the pullbacks. -/
theorem support_of_row {c : Nat → Fin 6} (hr : InRow c (.listed .sevenLast)) :
    ∀ a ∈ labels, Mixed 546 c a → a ∈ [56,182,231,238] := by
  have hs : mixedLabels c ∈ [[56,182,231,238]] := hr.2
  have he := List.mem_singleton.mp hs
  intro a ha hm
  obtain ⟨lo,hi⟩ := mem_labels.mp ha
  have hne : a ≠ 273 := by
    rintro rfl
    exact hm rfl
  rw [← he]
  exact mem_mixedLabels.mpr ⟨lo,by omega,hm⟩

/-- Specialization to the public closure row. -/
theorem of_row {c : Nat → Fin 6} (hc : Proper 546 c) (hf : NoFive)
    (hr : InRow c (.listed .sevenLast)) : Profile c :=
  of_support hc hf (support_of_row hr)

end ClassicalSchur.Reflection546.SevenLastEndpoints
