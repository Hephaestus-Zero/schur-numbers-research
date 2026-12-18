/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.ThreeSplitCore
import ClassicalSchur.GreedyEndpoint546

/-!
# From a proper word to the finite list of core choices

The supports here include *all* pairs of extra labels, before quotienting by
multiplication by units. Colour names are retained. See the enumeration in
`research/five-split-strengthening/README.md`, steps 1–4.
-/
namespace ClassicalSchur.ThreeSplit
open ObstructionClosure546 GreedyEndpoint

/-- Unreduced support enumeration. The order-three label comes first. -/
def supports : List (List Nat) :=
  (List.range' 1 272).flatMap fun a =>
    ((List.range' 1 272).filter fun b =>
      decide (a < b ∧ a ≠ 182 ∧ b ≠ 182)).map (fun b => [182,a,b])

private theorem support_mem {a b : Nat} (ha : 1 ≤ a) (hb : b ≤ 272)
    (hab : a < b) (na : a ≠ 182) (nb : b ≠ 182) : [182,a,b] ∈ supports := by
  apply List.mem_flatMap.mpr
  exact ⟨a, List.mem_range'.mpr ⟨a-1, by omega, by omega⟩, List.mem_map.mpr ⟨b,
    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨b-1, by omega, by omega⟩,
      decide_eq_true ⟨hab, na, nb⟩⟩, rfl⟩⟩

theorem labels_of_support {S : List Nat} (hs : S ∈ supports) : ∀ x ∈ S, Label x := by
  obtain ⟨a, ha, hbs⟩ := List.mem_flatMap.mp hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbs
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_range'.mp (List.mem_filter.mp hb).1
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold Label
  omega

private theorem pad {L : List Nat} (hn : L.length ≤ 2) (nd : L.Nodup)
    (hl : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272 ∧ x ≠ 182) :
    ∃ S ∈ supports, 182 ∈ S ∧ L ⊆ S := by
  have padPair {a b : Nat} (ha : 1 ≤ a ∧ a ≤ 272 ∧ a ≠ 182)
      (hb : 1 ≤ b ∧ b ≤ 272 ∧ b ≠ 182) (h : a ≠ b) :
      ∃ S ∈ supports, 182 ∈ S ∧ [a,b] ⊆ S := by
    by_cases hab : a < b
    · exact ⟨_, support_mem ha.1 hb.2.1 hab ha.2.2 hb.2.2, by simp, by simp⟩
    · refine ⟨_, support_mem hb.1 ha.2.1 (by omega) hb.2.2 ha.2.2, by simp, ?_⟩
      intro x hx
      simp at hx ⊢
      exact .inr hx.symm
  match L with
  | [] => exact ⟨[182,1,2], by apply support_mem <;> decide, by simp, by simp⟩
  | [a] =>
    have ha := hl a (by simp)
    obtain ⟨S, hS, hs, hh⟩ := padPair (b := if a = 1 then 2 else 1) ha
      (by split <;> decide) (by split <;> omega)
    exact ⟨S, hS, hs, fun {_} hx => hh (by simp at hx; simp [hx])⟩
  | [a,b] =>
    exact padPair (hl _ (by simp)) (hl _ (by simp)) (by simpa using nd)
  | _ :: _ :: _ :: _ => simp at hn

/-- The support may be enlarged even when only the compulsory label is mixed. -/
theorem supports_complete {w : Nat → Fin 6} (hc : Proper w)
    (hn : (mixedLabels w).length ≤ 3) : ∃ S ∈ supports, mixedLabels w ⊆ S := by
  have hm : 182 ∈ mixedLabels w :=
    mem_mixedLabels.mpr ⟨by decide, by decide,
      fun h => hc 182 182 (by decide) (by decide) (by decide) ⟨rfl, h⟩⟩
  have nd : (mixedLabels w).Nodup :=
    List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)
  have hn' : ((mixedLabels w).erase 182).length ≤ 2 := by
    rw [List.length_erase_of_mem hm]
    omega
  have hl : ∀ x ∈ (mixedLabels w).erase 182, 1 ≤ x ∧ x ≤ 272 ∧ x ≠ 182 := by
    intro x hx
    have h := mem_mixedLabels.mp (List.mem_of_mem_erase hx)
    exact ⟨h.1, h.2.1, fun e => nd.not_mem_erase (a := 182) (e ▸ hx)⟩
  obtain ⟨S, hS, h182, h⟩ := pad hn' (nd.erase 182) hl
  refine ⟨S, hS, ?_⟩
  intro a ha
  by_cases he : a = 182
  · exact he.symm ▸ h182
  · exact h ((List.mem_erase_of_ne he).mpr ha)

theorem greedy_covers {w : Nat → Fin 6} (hc : Proper w)
    {S : List Nat} (hs : mixedLabels w ⊆ S) : Covers (colour w) S := by
  intro x y z hx hy hz hxy hyz ht
  have hd (a : Nat) (ha : Label a) :
      MixedPairCore.Available 546 w a (greedy 546 w a) := by
    rw [← selected_eq_greedy]
    exact MixedPairCore.selected_available hc ha.1 (by have := ha.2; omega)
  unfold Label at hx hy hz
  exact covers_of_available hc hd hs x y z hx hy hz
    (greedy_eq_of_colour_eq hc hx.1 (by omega) hy.1 (by omega) hxy)
    (greedy_eq_of_colour_eq hc hy.1 (by omega) hz.1 (by omega) hyz) ht

/-- A five-tuple retained by the enumeration, indexed by the actual colours.
The disjointness test is included even for empty colours. -/
def Row (S : List Nat) (d : Nat → Fin 5) (C : Fin 5 → List Nat) : Prop :=
  (∀ i, C i ∈ candidates S (block S d i)) ∧
  (∀ i j x, x ∈ C i → x ∈ C j → i = j)

def Exact (d : Nat → Fin 5) (C : Fin 5 → List Nat) : Prop :=
  ∀ i x, x ∈ C i ↔ InCore d i x

theorem coverage {w : Nat → Fin 6} (hc : Proper w) (hn : (mixedLabels w).length ≤ 3) :
    ∃ S ∈ supports, mixedLabels w ⊆ S ∧
      ∃ C, Row S (colour w) C ∧ Exact (colour w) C := by
  obtain ⟨S, hS, hs⟩ := supports_complete hc hn
  obtain ⟨C, hC⟩ := Classical.axiomOfChoice (fun i =>
    candidates_complete i (labels_of_support hS) (greedy_covers hc hs))
  refine ⟨S, hS, hs, C, ⟨fun i => (hC i).1, ?_⟩, fun i => (hC i).2⟩
  intro i j x hi hj
  exact (((hC i).2 x).mp hi).2.1.symm.trans (((hC j).2 x).mp hj).2.1

end ClassicalSchur.ThreeSplit
