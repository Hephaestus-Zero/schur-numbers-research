/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.SevenPullback
import ClassicalSchur.Reflection546Force

/-! A repeated folded label in a pullback fixes a colour at its double. -/

namespace ClassicalSchur.Reflection546
open MixedPairCore

private theorem fold_add {a b z r : Nat} (ha : 0 < a) (ha' : a < 546)
    (hb : 0 < b) (hb' : b < 546) (hz : 0 < z) (hz' : z < 546)
    (hs : (a + b) % 546 = z) :
    (rep 546 a = r → rep 546 b = r → rep 546 z = rep 546 (2*r%546)) ∧
    (rep 546 a = r → rep 546 z = r → rep 546 b = rep 546 (2*r%546)) ∧
    (rep 546 b = r → rep 546 z = r → rep 546 a = rep 546 (2*r%546)) := by
  unfold rep
  refine ⟨?_,?_,?_⟩ <;> intro h₁ h₂ <;> omega

/-- If a pullback to 161 sites sees at most one mixed label, it sees that
label and forces agreement with its folded double. The label may occur at
more than one position. -/
theorem force_double {c : Nat → Fin 6} {u r : Nat} (hc : Proper 546 c) (hf : NoFive)
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    (hs : ∀ i, 0 < i → i ≤ 161 → Mixed 546 c (p u i) → p u i = r) :
    Mixed 546 c r ∧
      c (selected (n := 546) c r) = c (selected (n := 546) c (rep 546 (2*r%546))) := by
  let D := labels.filter fun a => c a ≠ c (546-a)
  have hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D :=
    fun _ ha hm => List.mem_filter.mpr ⟨ha,decide_eq_true hm⟩
  let d (i : Nat) := c (selected (n := 546) c (p u i))
  have hd (i : Nat) (hi : 0 < i) (hb : i ≤ 161) : Available 546 c (p u i) (d i) := by
    have hp := rep_bounds (hpos i hi hb) (Nat.mod_lt (u*i) (by decide))
    exact selected_available hc hp.1 hp.2
  have forced {i : Nat} (hi : 0 < i) (hb : i ≤ 161) (h : p u i ∈ D) :
      Mixed 546 c r ∧ p u i = r := by
    have hm : c (p u i) ≠ c (546 - p u i) := of_decide_eq_true (List.mem_filter.mp h).2
    have hr := hs i hi hb hm
    exact ⟨hr ▸ (show Mixed 546 c (p u i) from hm),hr⟩
  obtain ⟨x,y,hx,hy,hxy,exy,eyz,hm⟩ := mono_two_support hc hf hD hpos hd
  have hz : 0 < x+y := by omega
  have hx' : x ≤ 161 := by omega
  have hy' : y ≤ 161 := by omega
  have add : (u*x%546 + u*y%546) % 546 = u*(x+y)%546 := by
    rw [Nat.mul_add, ← Nat.add_mod]
  have rule := fold_add (r := r) (hpos x hx hx') (Nat.mod_lt _ (by decide))
    (hpos y hy hy') (Nat.mod_lt _ (by decide)) (hpos _ hz hxy) (Nat.mod_lt _ (by decide)) add
  have link {i j : Nat} (a : p u i = r) (b : p u j = rep 546 (2*r%546)) (h : d i = d j) :
      c (selected (n := 546) c r) = c (selected (n := 546) c (rep 546 (2*r%546))) := by
    unfold d at h
    rwa [a,b] at h
  rcases hm with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · obtain ⟨hr,ha⟩ := forced hx hx' a
    have hb := (forced hy hy' b).2
    exact ⟨hr,link ha (rule.1 ha hb) (exy.trans eyz)⟩
  · obtain ⟨hr,ha⟩ := forced hx hx' a
    have hb := (forced hz hxy b).2
    exact ⟨hr,link ha (rule.2.1 ha hb) exy⟩
  · obtain ⟨hr,ha⟩ := forced hy hy' a
    have hb := (forced hz hxy b).2
    exact ⟨hr,link ha (rule.2.2 ha hb) exy.symm⟩

namespace OtherSignatureEndpoints

/-- The mixed labels lie in the singleton support of the otherSignatures
row. A priori some of the four labels may be matched. -/
def Support (c : Nat → Fin 6) : Prop :=
  ∀ a ∈ labels, Mixed 546 c a → a ∈ [26,182,195,208]

private theorem matched {c : Nat → Fin 6} (hD : Support c) {a : Nat} (ha : a ∈ labels)
    (hs : a ∉ [26,182,195,208]) : c a = c (546-a) :=
  Classical.byContradiction fun hm => hs (hD a ha hm)

private theorem double_colour {c : Nat → Fin 6} (hc : Proper 546 c) (hf : NoFive)
    (hD : Support c) (u a : Nat) (hl : c a = c 546)
    (check : (List.range' 1 161).all (fun i =>
      decide (0 < u*i%546) && (!(decide (p u i ∈ [26,182,195,208])) || decide (p u i = a))) = true)
    (ha : rep 546 (2*a%546) ∈ labels)
    (hclear : rep 546 (2*a%546) ∉ [26,182,195,208]) :
    c (rep 546 (2*a%546)) = c (546-a) ∧ c (546-rep 546 (2*a%546)) = c (546-a) := by
  have clean (i : Nat) (hi : 0 < i) (hb : i ≤ 161) :
      0 < u*i%546 ∧ (p u i ∈ [26,182,195,208] → p u i = a) := by
    have hh := List.all_eq_true.mp check i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hh
    exact ⟨hh.1,fun hm => hh.2.resolve_left (not_not_intro hm)⟩
  have pos (i : Nat) (hi : 0 < i) (hb : i ≤ 161) := (clean i hi hb).1
  have only (i : Nat) (hi : 0 < i) (hb : i ≤ 161) (hm : Mixed 546 c (p u i)) : p u i = a := by
    have hr := rep_bounds (pos i hi hb) (Nat.mod_lt (u*i) (by decide))
    exact (clean i hi hb).2 (hD _ (mem_labels.mpr ⟨hr.1,p_le u i⟩) hm)
  have he := (force_double hc hf pos only).2
  have hp := matched hD ha hclear
  have hleft : selected (n := 546) c a = 546-a := by simp [selected,hl]
  rw [hleft] at he
  unfold selected at he
  split at he
  · exact ⟨hp.trans he.symm, he.symm⟩
  · exact ⟨he.symm,hp.symm.trans he.symm⟩

/-- The pullbacks pin three reflected pairs. The pair at 78 avoids
the colours at 546, 338, 351 and 520. -/
structure Profile (c : Nat → Fin 6) : Prop where
  low26 : c 26 = c 546
  low195 : c 195 = c 546
  low208 : c 208 = c 546
  left_ne_last : c 182 ≠ c 546
  left_ne_right : c 182 ≠ c 364
  at52 : c 52 = c 520
  at494 : c 494 = c 520
  at156 : c 156 = c 351
  at390 : c 390 = c 351
  at130 : c 130 = c 338
  at416 : c 416 = c 338
  at78 : c 78 = c 468
  ne_last78 : c 78 ≠ c 546
  no338 : c 78 ≠ c 338
  no351 : c 78 ≠ c 351
  no520 : c 78 ≠ c 520

variable {c : Nat → Fin 6}

/-- Containment in this support already forces the low endpoints and the
three pullback equalities. -/
theorem of_support (hc : Proper 546 c) (hf : NoFive) (hD : Support c) : Profile c := by
  have hsub : MixedPair546.mixedLabels c ⊆ [182,26,195,208] := by
    intro x hx
    obtain ⟨lo,hi,hm⟩ := ObstructionClosure546.mem_mixedLabels.mp hx
    have hs := hD x (mem_labels.mpr ⟨lo,by omega⟩) hm
    simp only [List.mem_cons] at hs ⊢
    exact or_left_comm.mp hs
  obtain ⟨l26,l195,l208⟩ :=
    listed_low_endpoints18 hc hf (a := 26) (b := 195) (d := 208) (by decide) hsub
  have h52 := double_colour hc hf hD 1 26 l26 (by decide) (by decide) (by decide)
  have h156 := double_colour hc hf hD 3 195 l195 (by decide) (by decide) (by decide)
  have h130 := double_colour hc hf hD 29 208 l208 (by decide) (by decide) (by decide)
  have m78 : c 78 = c 468 := matched hD (a := 78) (by decide) (by decide)
  refine ⟨l26,l195,l208,?_,?_,h52.1,h52.2,h156.1,h156.2,h130.1,h130.2,m78,?_,?_,?_,?_⟩
  · intro h
    exact hc 26 182 (by decide) (by decide) (by decide)
      ⟨l26.trans h.symm, h.trans l208.symm⟩
  · intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,h⟩
  · intro h
    exact hc 78 468 (by decide) (by decide) (by decide) ⟨m78,m78.symm.trans h⟩
  · intro h
    exact hc 78 338 (by decide) (by decide) (by decide) ⟨h,h130.2.symm⟩
  · intro h
    exact hc 78 78 (by decide) (by decide) (by decide) ⟨rfl,h.trans h156.1.symm⟩
  · intro h
    exact hc 52 468 (by decide) (by decide) (by decide)
      ⟨h52.1.trans (m78.symm.trans h).symm,m78.symm.trans h⟩

/-- Ordinary sums among the pinned sites exclude four endpoint coincidences. -/
theorem Profile.exclusions (h : Profile c) (hc : Proper 546 c) :
    ¬ (c 520 = c 338 ∧ c 338 = c 351) ∧
    ¬ (c 520 = c 364 ∧ c 364 = c 338) ∧
    ¬ (c 351 = c 182 ∧ c 182 = c 338) ∧
    ¬ (c 351 = c 364 ∧ c 364 = c 520) := by
  refine ⟨?_,?_,?_,?_⟩ <;> rintro ⟨a,b⟩
  · exact hc 52 338 (by decide) (by decide) (by decide)
      ⟨h.at52.trans a,b.trans h.at390.symm⟩
  · exact hc 52 364 (by decide) (by decide) (by decide)
      ⟨h.at52.trans a,b.trans h.at416.symm⟩
  · exact hc 156 182 (by decide) (by decide) (by decide) ⟨h.at156.trans a,b⟩
  · exact hc 156 364 (by decide) (by decide) (by decide) ⟨h.at156.trans a,b⟩

/-- If 182 uses a high colour and 364 is terminal, the pair at 78
avoids every endpoint colour and the terminal colour. -/
theorem Profile.fresh78 (h : Profile c)
    (he : c 182 = c 520 ∨ c 182 = c 351 ∨ c 182 = c 338) (h364 : c 364 = c 546) :
    ∀ x ∈ [26,182,195,208,520,364,351,338,546], c 78 ≠ c x := by
  have h182 : c 78 ≠ c 182 := by
    rcases he with e | e | e
    · exact fun f => h.no520 (f.trans e)
    · exact fun f => h.no351 (f.trans e)
    · exact fun f => h.no338 (f.trans e)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun e => h.ne_last78 (e.trans h.low26)
  · exact h182
  · exact fun e => h.ne_last78 (e.trans h.low195)
  · exact fun e => h.ne_last78 (e.trans h.low208)
  · exact h.no520
  · exact fun e => h.ne_last78 (e.trans h364)
  · exact h.no351
  · exact h.no338
  · exact h.ne_last78

/-- Apply the endpoint result directly to the public matrix row. -/
theorem of_row (hc : Proper 546 c) (hf : NoFive)
    (hr : ObstructionClosure546.InRow c (.listed .otherSignatures)) : Profile c := by
  have hlist : ObstructionClosure546.mixedLabels c ∈ [[26,182,195,208]] := hr.2
  have he := List.mem_singleton.mp hlist
  apply of_support hc hf
  intro x hx hm
  have hne : x ≠ 273 := by
    rintro rfl
    exact hm rfl
  have hb := mem_labels.mp hx
  rw [← he]
  exact ObstructionClosure546.mem_mixedLabels.mpr ⟨hb.1,by omega,hm⟩

end OtherSignatureEndpoints
end ClassicalSchur.Reflection546
