/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ThreeSplitCore
import ClassicalSchur.GreedyEndpoint546
import ClassicalSchur.TwoExceptionGeometry
import ClassicalSchur.TwoException

/-! The folded edge labels of the cyclic projection satisfy the triangle
coverage condition for the support of a proper colouring. -/

namespace ClassicalSchur.TwoExceptionBridge

open MixedPairCore ThreeSplit

def folded (x : ZMod 546) : Nat := rep 546 x.val

theorem folded_neg (x : ZMod 546) : folded (-x) = folded x := by
  by_cases hx : x = 0
  · simp [hx, folded, rep]
  let : NeZero x := ⟨hx⟩
  have h := x.val_lt
  rw [folded, ZMod.val_neg_of_ne_zero, folded]
  unfold rep
  omega

theorem folded_eq (x : ZMod 546) (k : Nat) (hk : 0 < k) (hk' : k < 546)
    (h : folded x = k) : x = (k : ZMod 546) ∨ x = -(k : ZMod 546) := by
  have hx := x.val_lt
  have hv : x.val = k ∨ x.val = 546-k := by unfold folded rep at h; omega
  rcases hv with hv | hv
  · left
    apply ZMod.val_injective 546
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hk'] using hv
  · right
    have hnz : (k : ZMod 546) ≠ 0 := by
      intro he
      have hh := congrArg ZMod.val he
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hk'] at hh
      omega
    let : NeZero (k : ZMod 546) := ⟨hnz⟩
    apply ZMod.val_injective 546
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hk']
    exact hv

/-- Membership of a folded label in a two-element support gives membership
of the corresponding directed difference in its exceptional offsets. -/
theorem folded_mem_offsets (x : ZMod 546) (k : Nat) (hk : 0 < k) (hk' : k < 546)
    (h : folded x ∈ [182,k]) : x ∈ TwoException.offsets (k : ZMod 546) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · rcases folded_eq x 182 (by decide) (by decide) h with h | h <;>
      exact TwoException.offsets_mem.mpr (by tauto)
  · rcases folded_eq x k hk hk' h with h | h <;>
      exact TwoException.offsets_mem.mpr (by tauto)

/-- The labels of a cyclic triangle form an unsigned Schur triple. -/
theorem folded_triangle (x y : ZMod 546) (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x ≠ y) :
    Label (folded x) ∧ Label (folded y) ∧ Label (folded (y-x)) ∧
      Tri (folded x) (folded y) (folded (y-x)) := by
  have hxv : 0 < x.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero x).mp hx)
  have hyv : 0 < y.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero y).mp hy)
  have hzv : 0 < (y-x).val :=
    Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero (y-x)).mp (sub_ne_zero.mpr hxy.symm))
  have hxlt := ZMod.val_lt x
  have hylt := ZMod.val_lt y
  have hzlt := ZMod.val_lt (y-x)
  let : NeZero x := ⟨hx⟩
  have hz : (y-x).val = (y.val + 546 - x.val) % 546 := by
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    congr 1
    omega
  unfold folded Label Tri rep
  omega

/-- The five-colour projection induced by the greedy endpoint selection. -/
def projected (w : Nat → Fin 6) (x : ZMod 546) : Fin 5 :=
  GreedyEndpoint.colour w (folded x)

theorem projected_neg (w : Nat → Fin 6) (x : ZMod 546) :
    projected w (-x) = projected w x := by simp [projected, folded_neg]

/-- Every monochromatic projected triangle has one of the first two directed
edges in the specified two-label support. -/
theorem projected_triangle_condition {w : Nat → Fin 6}
    (hc : ObstructionClosure546.Proper w) (k : Nat) (hk : 0 < k) (hk' : k < 546)
    (hs : ObstructionClosure546.mixedLabels w ⊆ [182,k])
    (x y : ZMod 546) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y)
    (hcol : projected w x = projected w y)
    (hcol' : projected w (y-x) = projected w x) :
    x ∈ TwoException.offsets (k : ZMod 546) ∨
      y ∈ TwoException.offsets (k : ZMod 546) := by
  obtain ⟨lx, ly, lz, ht⟩ := folded_triangle x y hx hy hxy
  have eqxy := GreedyEndpoint.greedy_eq_of_colour_eq hc lx.1 (by rcases lx with ⟨_,h⟩; omega)
    ly.1 (by rcases ly with ⟨_,h⟩; omega) hcol
  have eqxz := GreedyEndpoint.greedy_eq_of_colour_eq hc lx.1 (by rcases lx with ⟨_,h⟩; omega)
    lz.1 (by rcases lz with ⟨_,h⟩; omega) hcol'.symm
  have eqxy' : w (selected (n := 546) w (folded x)) =
      w (selected (n := 546) w (folded y)) := by
    simpa only [GreedyEndpoint.selected_eq_greedy] using eqxy
  have eqyz' : w (selected (n := 546) w (folded y)) =
      w (selected (n := 546) w (folded (y-x))) := by
    simpa only [GreedyEndpoint.selected_eq_greedy] using eqxy.symm.trans eqxz
  have avail : ∀ a, Label a → Available 546 w a (w (selected (n := 546) w a)) := by
    intro a ha
    exact selected_available hc ha.1 (by rcases ha with ⟨_,h⟩; omega)
  have cover := covers_of_available hc avail hs
  rcases cover (folded x) (folded y) (folded (y-x)) lx ly lz eqxy' eqyz' ht with h | h
  · exact Or.inl (folded_mem_offsets x k hk hk' h)
  · exact Or.inr (folded_mem_offsets y k hk hk' h)

/-- Pad a support of at most two distinct labels containing 182 to two
distinct ordinary labels. -/
theorem pad_support (l : List Nat) (hlen : l.length ≤ 2) (h182 : 182 ∈ l)
    (hnd : l.Nodup) (hlabel : ∀ x ∈ l, 1 ≤ x ∧ x ≤ 272) :
    ∃ k, 1 ≤ k ∧ k ≤ 272 ∧ k ≠ 182 ∧ l ⊆ [182,k] := by
  cases l with
  | nil => simp at h182
  | cons a t =>
    cases t with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h182
      subst a
      exact ⟨1, by decide, by decide, by decide, by simp⟩
    | cons b t =>
      cases t with
      | cons c t => simp at hlen
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h182
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
        rcases h182 with h | h
        · subst a
          have hb := hlabel b (by simp)
          refine ⟨b, hb.1, hb.2, ?_, ?_⟩
          · exact Ne.symm hnd.1
          · simp
        · subst b
          have ha := hlabel a (by simp)
          refine ⟨a, ha.1, ha.2, hnd.1, ?_⟩
          simp

/-- The graph statement needed by the bridge, isolated for reuse. -/
def TwoExceptionExclusion : Prop :=
  ∀ (d : ZMod 546), 0 < d.val → d.val < 273 → d ≠ 182 →
    ∀ c : ZMod 546 → Fin 5, (∀ x, c (-x) = c x) →
      (∀ x y, x ≠ 0 → y ≠ 0 → x ≠ y → c x = c y → c (y-x) = c x →
        x ∈ TwoException.offsets d ∨ y ∈ TwoException.offsets d) → False

/-- Conditional only on the stated cyclic-graph exclusion, every proper
six-colouring through 546 has at least three split pairs. -/
theorem three_le_of_two_exception_exclusion (hgraph : TwoExceptionExclusion)
    {w : Nat → Fin 6} (hc : ObstructionClosure546.Proper w) :
    3 ≤ (ObstructionClosure546.mixedLabels w).length := by
  by_contra hn
  have h182 : 182 ∈ ObstructionClosure546.mixedLabels w := by
    apply ObstructionClosure546.mem_mixedLabels.mpr
    refine ⟨by decide, by decide, ?_⟩
    intro h
    exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, h⟩
  have hnd : (ObstructionClosure546.mixedLabels w).Nodup := by
    unfold ObstructionClosure546.mixedLabels
    exact List.Nodup.filter _ (List.nodup_range')
  have hlabels : ∀ x ∈ ObstructionClosure546.mixedLabels w, 1 ≤ x ∧ x ≤ 272 := by
    intro x hx
    exact ⟨(ObstructionClosure546.mem_mixedLabels.mp hx).1,
      (ObstructionClosure546.mem_mixedLabels.mp hx).2.1⟩
  obtain ⟨k, hk, hk', hkne, hs⟩ := pad_support _ (by omega) h182 hnd hlabels
  have hval : (k : ZMod 546).val = k := by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < 546)]
  have hne : (k : ZMod 546) ≠ 182 := by
    intro he
    have hv := congrArg ZMod.val he
    simp [hval] at hv
    exact hkne hv
  exact hgraph (k : ZMod 546) (by rw [hval]; omega) (by rw [hval]; omega) hne
    (projected w) (projected_neg w) (fun x y hx hy hxy hcol hcol' =>
      projected_triangle_condition hc k hk (by omega) hs x y hx hy hxy hcol hcol')

/-- Every proper six-colouring of 1,…,546 has at least three split pairs.
This requires no external Schur-number bound. -/
theorem three_le_mixedLabels {w : Nat → Fin 6} (hc : ObstructionClosure546.Proper w) :
    3 ≤ (ObstructionClosure546.mixedLabels w).length := by
  apply three_le_of_two_exception_exclusion _ hc
  intro d hd hd' hne c hsym htri
  exact TwoException.no_two hd hd' hne hsym htri

/-- The same unconditional split bound for finite 546-site words. -/
theorem three_le_word {w : Fin 546 → Fin 6} (hc : ObstructionClosure546.ProperWord w) :
    3 ≤ (ObstructionClosure546.mixedLabels (ObstructionClosure546.extendWord w)).length :=
  three_le_mixedLabels ((ObstructionClosure546.proper_extendWord w).mpr hc)

end ClassicalSchur.TwoExceptionBridge
