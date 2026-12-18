/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Clauses

/-! A finite colour-consistency test for four monochromatic site sets. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

def overlaps (A B : List Nat) : Bool := A.any fun x => B.contains x

def selectedSites (A B C D : List Nat) (a b c d q : Fin 6) : List Nat :=
  (if a=q then A else []) ++ (if b=q then B else []) ++
    (if c=q then C else []) ++ (if d=q then D else [])

def validColouring (A B C D : List Nat) (a b c d : Fin 6) : Bool :=
  (!overlaps A B || (a==b)) && (!overlaps A C || (a==c)) &&
  (!overlaps A D || (a==d)) && (!overlaps B C || (b==c)) &&
  (!overlaps B D || (b==d)) && (!overlaps C D || (c==d)) &&
  (List.finRange 6).all fun q => !(containsSum (selectedSites A B C D a b c d q))

def colourImpossible (A B C D : List Nat) : Bool :=
  (List.finRange 6).all fun a => (List.finRange 6).all fun b =>
    (List.finRange 6).all fun c => (List.finRange 6).all fun d =>
      !(validColouring A B C D a b c d)

private theorem noSum_mono {c : Nat → Fin 6} (hc : Proper 546 c) {W : List Nat}
    (hb : ∀ x ∈ W, 0 < x ∧ x < 546) (hm : Mono c W) : containsSum W = false := by
  obtain ⟨q,hq⟩ := hm
  cases h : containsSum W with
  | false => rfl
  | true =>
    simp only [containsSum,List.any_eq_true,List.contains_iff_mem] at h
    obtain ⟨x,hx,y,hy,hxy⟩ := h
    have hx' := hb x hx
    have hy' := hb y hy
    have hz' := hb (x+y) hxy
    exact (hc x y hx'.1 hy'.1 (by omega)
      ⟨(hq x hx).trans (hq y hy).symm,(hq y hy).trans (hq (x+y) hxy).symm⟩).elim

private theorem overlap_colours {c : Nat → Fin 6} {A B : List Nat} {a b : Fin 6}
    (ha : ∀ x∈A, c x=a) (hb : ∀ x∈B, c x=b) :
    (!overlaps A B || (a==b)) = true := by
  by_cases he : a=b
  · simp [he]
  · have hn : overlaps A B=false := by
      cases h : overlaps A B with
      | false => rfl
      | true =>
        simp only [overlaps,List.any_eq_true,List.contains_iff_mem] at h
        obtain ⟨x,hx,hy⟩ := h
        exact (he ((ha x hx).symm.trans (hb x hy))).elim
    simp [hn]

/-- A valid colouring supplies a satisfying assignment to the four-set
colour test. -/
theorem colourImpossible_false {c : Nat → Fin 6} (hc : Proper 546 c)
    {A B C D : List Nat}
    (hA : Mono c A) (hB : Mono c B) (hC : Mono c C) (hD : Mono c D)
    (bA : ∀ x∈A, 0 < x ∧ x < 546) (bB : ∀ x∈B, 0 < x ∧ x < 546)
    (bC : ∀ x∈C, 0 < x ∧ x < 546) (bD : ∀ x∈D, 0 < x ∧ x < 546) :
    colourImpossible A B C D = false := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  obtain ⟨d,hd⟩ := hC
  obtain ⟨e,he⟩ := hD
  have hAB := overlap_colours ha hb
  have hAC := overlap_colours ha hd
  have hAD := overlap_colours ha he
  have hBC := overlap_colours hb hd
  have hBD := overlap_colours hb he
  have hCD := overlap_colours hd he
  have hsum : (List.finRange 6).all (fun q => !(containsSum (selectedSites A B C D a b d e q))) = true := by
    apply List.all_eq_true.mpr
    intro q _
    have hsel {W : List Nat} {v : Fin 6} (hm : ∀ x∈W, c x=v)
        (hbound : ∀ x∈W, 0<x ∧ x<546) :
        (∀ x ∈ (if v=q then W else []), c x=q) ∧
        (∀ x ∈ (if v=q then W else []), 0<x ∧ x<546) := by
      by_cases hv : v=q
      · simp only [hv,↓reduceIte]
        exact ⟨fun x hx => (hm x hx).trans hv,hbound⟩
      · simp [hv]
    have h1 := hsel ha bA
    have h2 := hsel hb bB
    have h3 := hsel hd bC
    have h4 := hsel he bD
    have hzero : containsSum (selectedSites A B C D a b d e q) = false := by
      apply noSum_mono hc
      · intro x hx
        simp only [selectedSites,List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact h1.2 x hx
        · exact h2.2 x hx
        · exact h3.2 x hx
        · exact h4.2 x hx
      · refine ⟨q,?_⟩
        intro x hx
        simp only [selectedSites,List.mem_append] at hx
        rcases hx with ((hx | hx) | hx) | hx
        · exact h1.1 x hx
        · exact h2.1 x hx
        · exact h3.1 x hx
        · exact h4.1 x hx
    simp [hzero]
  have hv : validColouring A B C D a b d e = true := by
    simp only [validColouring,hAB,hAC,hAD,hBC,hBD,hCD,hsum,Bool.true_and]
  cases h : colourImpossible A B C D with
  | false => rfl
  | true =>
    simp only [colourImpossible,List.all_eq_true] at h
    have bad := h a (by simp) b (by simp) d (by simp) e (by simp)
    rw [hv] at bad
    contradiction

end ClassicalSchur.Reflection546
