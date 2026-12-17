/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.DisjointSites

/-!
# Separating families by their induced partitions

Two sites can certify separation when every selection from one family
assigns them the same colour and every selection from the other assigns
them different colours. The witnesses allow different anchors and
different family sizes.
-/

namespace ClassicalSchur.IndependentSites

open Finset
open scoped BigOperators

/-- Two sites are fixed to one colour in `L`, while the colour fixed at
the first site in `R` is unavailable at the second. -/
def Clash {k : ℕ} (N : ℕ) (L R : ℕ → Finset (Fin k)) : Prop :=
  ∃ a ∈ Icc 1 N, ∃ b ∈ Icc 1 N, ∃ c d,
    L a = {c} ∧ L b = {c} ∧ R a = {d} ∧ d ∉ R b

/-- A clash certifies separation of the two sets of same-colour relations. -/
theorem Clash.disjoint {k N : ℕ} {L R : ℕ → Finset (Fin k)} (h : Clash N L R) :
    Disjoint (partitions N L) (partitions N R) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hpL hpR
  obtain ⟨a, ha, b, hb, c, d, hLa, hLb, hRa, hRb⟩ := h
  obtain ⟨f, hf, hfp⟩ := mem_image.mp hpL
  obtain ⟨g, hg, hgp⟩ := mem_image.mp hpR
  let u : (Icc 1 N : Finset ℕ) := ⟨a, ha⟩
  let v : (Icc 1 N : Finset ℕ) := ⟨b, hb⟩
  have hfu : f u ∈ L a := Fintype.mem_piFinset.mp hf u
  have hfv : f v ∈ L b := Fintype.mem_piFinset.mp hf v
  rw [hLa, mem_singleton] at hfu
  rw [hLb, mem_singleton] at hfv
  have hp : (u, v) ∈ p := by
    rw [← hfp]
    exact hfu.trans hfv.symm
  rw [← hgp] at hp
  have hgu : g u ∈ R a := Fintype.mem_piFinset.mp hg u
  have hgv : g v ∈ R b := Fintype.mem_piFinset.mp hg v
  rw [hRa, mem_singleton] at hgu
  have heq : g v = d := (show g u = g v from hp).symm.trans hgu
  exact hRb (heq ▸ hgv)

/-- The partition counts add when each pair of families has a clash in
one direction. Each proper representative uses every colour. -/
theorem sum_disjoint_bound {k N m : ℕ} (L : Fin m → ℕ → Finset (Fin k))
    (ha : ∀ j, Anchored N (L j))
    (hsep : ∀ j l, j < l → Clash N (L j) (L l) ∨ Clash N (L l) (L j))
    (hproper : ∀ j, TripleTest N (L j)) (b : Fin m → ℕ)
    (hsize : ∀ j, (∏ i ∈ Finset.Icc 1 N, (L j i).card) = b j) (fallback : Fin k) :
    ∃ P : Finset (Set ((Finset.Icc 1 N : Finset ℕ) × (Finset.Icc 1 N : Finset ℕ))),
      P.card = ∑ j, b j ∧ ∀ p ∈ P, ∃ f : ℕ → Fin k, SchurColoring N f ∧
        (∀ c, ∃ i ∈ Icc 1 N, f i = c) ∧ partition (N := N) (fun i => f i.val) = p := by
  classical
  let F (j : Fin m) := partitions N (L j)
  have hcard (j : Fin m) : (F j).card = b j := (ha j).card_partitions.trans (hsize j)
  have ordered {j l : Fin m} (hjl : j < l) : Disjoint (F j) (F l) := by
    rcases hsep j l hjl with h | h
    · exact h.disjoint
    · exact h.disjoint.symm
  have hd : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint F := by
    intro j _ l _ hjl
    rcases lt_or_gt_of_ne hjl with h | h
    · exact ordered h
    · exact (ordered h).symm
  refine ⟨univ.biUnion F, ?_, ?_⟩
  · rw [card_biUnion hd]
    simp only [hcard]
  · intro p hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    obtain ⟨f, hf, hfp, he⟩ := (hproper j).proper_of_mem_partitions fallback hj
    refine ⟨f, hfp, ?_, he⟩
    intro c
    obtain ⟨i, hi, hlist⟩ := ha j c
    have hm := hf i hi
    rw [hlist, mem_singleton] at hm
    exact ⟨i, hi, hm⟩

end ClassicalSchur.IndependentSites
