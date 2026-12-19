/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.SevenLastCertificate
import ClassicalSchur.SixClosure

/-!
# The support (56, 182, 231, 238) from its endpoint colours

Let `c` be a proper colouring of `[1, 546]` whose mixed labels are exactly
56, 182, 231 and 238. Suppose 56, 231 and 238 have the colour of 546, and
490 and 308 have the colour of 315. Then `capacity_false` derives a
contradiction from the capacity certificate in `SevenLastCertificate`.
It uses no Ramsey bound beyond `ramseyBound`.

The three leaves of the certificate are the colours of 364: the colour of
546, the colour of 315, or a fourth colour. A permutation of the colours
moves each case to the normalized colours of its leaf.
-/

namespace ClassicalSchur.SevenLastCapacity

open MixedPairCore FreeSetCapacity SevenLastCertificate

/-- Swaps sending `a`, `b`, `d` to 5, 1, 0. -/
def relabel3 (a b d : Fin 6) : Equiv.Perm (Fin 6) :=
  let s1 := Equiv.swap a 5
  let s2 := Equiv.swap (s1 b) 1
  let s3 := Equiv.swap (s2 (s1 d)) 0
  s1.trans (s2.trans s3)

/-- A further swap sending `e` to 2. -/
def relabel4 (a b d e : Fin 6) : Equiv.Perm (Fin 6) :=
  (relabel3 a b d).trans (Equiv.swap (relabel3 a b d e) 2)

theorem relabel3_spec : ∀ a b d : Fin 6, a ≠ b → a ≠ d → b ≠ d →
    relabel3 a b d a = 5 ∧ relabel3 a b d b = 1 ∧ relabel3 a b d d = 0 := by
  decide

theorem relabel4_spec : ∀ a b d e : Fin 6, a ≠ b → a ≠ d → b ≠ d → a ≠ e → b ≠ e → d ≠ e →
    relabel4 a b d e a = 5 ∧ relabel4 a b d e b = 1 ∧ relabel4 a b d e d = 0 ∧
      relabel4 a b d e e = 2 := by
  decide

theorem proper_comp {c : ℕ → Fin 6} (hc : Proper 546 c) (σ : Equiv.Perm (Fin 6)) :
    Proper 546 fun t => σ (c t) :=
  fun x y hx hy hxy h => hc x y hx hy hxy ⟨σ.injective h.1, σ.injective h.2⟩

/-- The setup of a relabelled colouring. -/
theorem setup_comp {c : ℕ → Fin 6} (hc : Proper 546 c)
    (hm : ∀ t, 0 < t → t < 546 → t ∉ ends → c t = c (546 - t)) (σ : Equiv.Perm (Fin 6))
    {K : Known} (hK : Agrees (fun t => σ (c t)) K) : Setup (fun t => σ (c t)) K ends :=
  ⟨proper_comp hc σ, hK, fun t h0 h1 hE => congrArg σ (hm t h0 h1 hE)⟩

/-- The certificate excludes every proper colouring with these endpoint
colours and no other mixed labels. -/
theorem capacity_false {c : ℕ → Fin 6} (hc : Proper 546 c)
    (hm : ∀ t, 0 < t → t < 546 → t ∉ ends → c t = c (546 - t))
    (h56 : c 56 = c 546) (h231 : c 231 = c 546) (h238 : c 238 = c 546)
    (h490 : c 490 = c 315) (h308 : c 308 = c 315) : False := by
  have hCL : c 546 ≠ c 315 := fun e =>
    hc 56 490 (by decide) (by decide) (by decide) ⟨h56.trans (e.trans h490.symm), h490.trans e.symm⟩
  have hEL : c 546 ≠ c 182 := fun e =>
    hc 56 182 (by decide) (by decide) (by decide) ⟨h56.trans e, e.symm.trans h238.symm⟩
  have hEC : c 315 ≠ c 182 := fun e =>
    hc 182 308 (by decide) (by decide) (by decide) ⟨e.symm.trans h308.symm, h308.trans h490.symm⟩
  have hDE : c 364 ≠ c 182 := fun e =>
    hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, e.symm⟩
  by_cases hD1 : c 364 = c 546
  · obtain ⟨s5, s1, s0⟩ := relabel3_spec _ _ _ hCL hEL hEC
    set σ := relabel3 (c 546) (c 315) (c 182)
    apply Leaf1.no_colouring (c := fun t => σ (c t)) (setup_comp hc hm σ ?_) (by decide)
      (by decide)
    simp only [Agrees, Leaf1.known, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    simp only [h56, h231, h238, h490, h308, hD1, s5, s1, s0, and_self]
  by_cases hD3 : c 364 = c 315
  · obtain ⟨s5, s1, s0⟩ := relabel3_spec _ _ _ hCL hEL hEC
    set σ := relabel3 (c 546) (c 315) (c 182)
    apply Leaf3.no_colouring (c := fun t => σ (c t)) (setup_comp hc hm σ ?_) (by decide)
      (by decide)
    simp only [Agrees, Leaf3.known, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    simp only [h56, h231, h238, h490, h308, hD3, s5, s1, s0, and_self]
  · obtain ⟨s5, s1, s0, s2⟩ := relabel4_spec _ _ _ _ hCL hEL hEC (Ne.symm hD1) (Ne.symm hD3)
      (Ne.symm hDE)
    set σ := relabel4 (c 546) (c 315) (c 182) (c 364)
    apply Leaf2.no_colouring (c := fun t => σ (c t)) (setup_comp hc hm σ ?_) (by decide)
      (by decide)
    simp only [Agrees, Leaf2.known, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    simp only [h56, h231, h238, h490, h308, s5, s1, s0, s2, and_self]

open ObstructionClosure546 in
/-- In the row of this support, every label outside it is matched. -/
theorem matched_of_row {c : ℕ → Fin 6} (hr : InRow c (.listed .sevenLast)) :
    ∀ t, 0 < t → t < 546 → t ∉ ends → c t = c (546 - t) := by
  have he : mixedLabels c = [56, 182, 231, 238] := by
    have h := hr.2
    simpa [supports, extras, support] using h
  intro t h0 h1 hE
  have key : ∀ s, 1 ≤ s → s ≤ 272 → s ∉ ends → c s = c (546 - s) := by
    intro s hs1 hs2 hsE
    by_contra hne
    have hmem : s ∈ mixedLabels c := mem_mixedLabels.mpr ⟨hs1, hs2, hne⟩
    rw [he] at hmem
    apply hsE
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false]
    omega
  by_cases hlo : t ≤ 272
  · exact key t h0 hlo hE
  by_cases hmid : t = 273
  · subst hmid; rfl
  · have hc := key (546 - t) (by omega) (by omega) (by
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hE ⊢
      omega)
    rw [show 546 - (546 - t) = t by omega] at hc
    exact hc.symm

open ObstructionClosure546 BlueprintS6 in
/-- The row of this support has no proper colouring once 490 and 308
have the colour of 315. -/
theorem no_sevenLast_of_highs {c : ℕ → Fin 6} (hc : ObstructionClosure546.Proper c)
    (hlow : LowEndpoints c) (hr : InRow c (.listed .sevenLast))
    (h490 : c 490 = c 315) (h308 : c 308 = c 315) : False := by
  have he : mixedLabels c = [56, 182, 231, 238] := by
    have h := hr.2
    simpa [supports, extras, support] using h
  have hl (x : ℕ) (hx : x ∈ [56, 182, 231, 238]) (hne : x ≠ 182) : c x = c 546 :=
    hlow x (he ▸ hx) hne
  exact capacity_false hc (matched_of_row hr) (hl 56 (by decide) (by decide))
    (hl 231 (by decide) (by decide)) (hl 238 (by decide) (by decide)) h490 h308

end ClassicalSchur.SevenLastCapacity
