/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.IndependentSites

/-!
# Combining disjoint families of independent Schur choices

Common singleton anchors distinguish named colourings even across different
families. A site with disjoint lists therefore separates the partitions
obtained from two families.
-/

namespace ClassicalSchur.IndependentSites

open Finset
open scoped BigOperators

/-- The union of separated families of equal size contains the sum of their
partition counts when all families have the same singleton anchors. -/
theorem disjoint_family_bound {k N m : ℕ} (L : Fin m → ℕ → Finset (Fin k))
    (a : Fin k → ℕ) (ha : ∀ c, a c ∈ Finset.Icc 1 N)
    (hfix : ∀ j c, L j (a c) = {c})
    (hsep : ∀ j l, j ≠ l → ∃ i ∈ Finset.Icc 1 N, Disjoint (L j i) (L l i))
    (hproper : ∀ j, TripleTest N (L j)) (b : ℕ)
    (hsize : ∀ j, (∏ i ∈ Finset.Icc 1 N, (L j i).card) = b) (fallback : Fin k) :
    ∃ P : Finset (Set ((Finset.Icc 1 N : Finset ℕ) × (Finset.Icc 1 N : Finset ℕ))),
      P.card = m * b ∧ ∀ p ∈ P, ∃ f : ℕ → Fin k, SchurColoring N f ∧
        (∀ c, ∃ i ∈ Icc 1 N, f i = c) ∧ partition (N := N) (fun i => f i.val) = p := by
  classical
  let F (j : Fin m) := partitions N (L j)
  have hcard (j : Fin m) : (F j).card = b := by
    have h : Anchored N (L j) := fun c => ⟨a c, ha c, hfix j c⟩
    exact h.card_partitions.trans (hsize j)
  have hd : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint F := by
    intro j _ l _ hjl
    apply Finset.disjoint_left.mpr
    intro p hpj hpl
    obtain ⟨f, hf, _, hfp⟩ := (hproper j).proper_of_mem_partitions fallback hpj
    obtain ⟨g, hg, _, hgp⟩ := (hproper l).proper_of_mem_partitions fallback hpl
    obtain ⟨i, hi, hlists⟩ := hsep j l hjl
    let c := f i
    have hfAnchor := hf (a c) (ha c)
    have hgAnchor := hg (a c) (ha c)
    rw [hfix j c, mem_singleton] at hfAnchor
    rw [hfix l c, mem_singleton] at hgAnchor
    have hp : (⟨i, hi⟩, ⟨a c, ha c⟩) ∈ p := by
      rw [← hfp]
      exact hfAnchor.symm
    rw [← hgp] at hp
    have hgi : g i = g (a c) := hp
    have hgc : g i = c := hgi.trans hgAnchor
    have hmem := hg i hi
    rw [hgc] at hmem
    exact Finset.disjoint_left.mp hlists (hf i hi) hmem
  refine ⟨univ.biUnion F, ?_, ?_⟩
  · rw [card_biUnion hd]
    simp [hcard]
  · intro p hp
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hp
    obtain ⟨f, hfL, hf, he⟩ := (hproper j).proper_of_mem_partitions fallback hj
    refine ⟨f, hf, ?_, he⟩
    intro c
    have hm := hfL (a c) (ha c)
    rw [hfix j c, mem_singleton] at hm
    exact ⟨a c, ha c, hm⟩

end ClassicalSchur.IndependentSites
