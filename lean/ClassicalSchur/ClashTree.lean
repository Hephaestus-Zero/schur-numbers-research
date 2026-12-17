/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.MaskClash

/-!
# Tree certificates for separating families

Each leaf refers to a family of lists, and each internal node summarizes
its descendants by the union of their lists. A clash between sibling
summaries certifies separation across that split. Nonempty leaf lists
ensure that a singleton in a summary stays a singleton in each descendant.
-/

namespace ClassicalSchur.IndependentSites

open Finset

/-- A certificate tree whose leaves refer to the rows of a mask table. -/
inductive MaskTree where
  | leaf (i : ℕ)
  | node (l r : MaskTree)

private def columns (m : Vector ℕ 6) (c : Fin 6) : ℕ :=
  m[c.val]

private def evaluateTree (masks : ℕ → Fin 6 → ℕ) (N : ℕ) :
    MaskTree → ℕ → Option (ℕ × Vector ℕ 6)
  | .leaf i, start =>
    if i = start then some (start + 1, Vector.ofFn (masks i)) else none
  | .node l r, start =>
    match evaluateTree masks N l start with
    | none => none
    | some (mid, left) =>
      match evaluateTree masks N r mid with
      | none => none
      | some (stop, right) =>
        if clashes (columns left) (columns right) N || clashes (columns right) (columns left) N then
          some (stop, left.zipWith (· ||| ·) right)
        else none

/-- Check that the tree certifies all rows in order and that every split
has a clash between its two summaries. -/
def checkTree (masks : ℕ → Fin 6 → ℕ) (N count : ℕ) (tree : MaskTree) : Bool :=
  match evaluateTree masks N tree 0 with
  | none => false
  | some (stop, _) => stop == count

private theorem singleton_of_subset {s : Finset (Fin 6)} {c : Fin 6}
    (h : s ⊆ {c}) (hne : s.Nonempty) : s = {c} := by
  obtain ⟨d, hd⟩ := hne
  have hdc := mem_singleton.mp (h hd)
  subst d
  exact Subset.antisymm h (singleton_subset_iff.mpr hd)

private theorem clash_of_subsets {N : ℕ} {L R L' R' : ℕ → Finset (Fin 6)}
    (h : Clash N L R) (hL : ∀ i, L' i ⊆ L i) (hR : ∀ i, R' i ⊆ R i)
    (hnL : ∀ i ∈ Icc 1 N, (L' i).Nonempty) (hnR : ∀ i ∈ Icc 1 N, (R' i).Nonempty) :
    Clash N L' R' := by
  obtain ⟨a, ha, b, hb, c, d, hLa, hLb, hRa, hRb⟩ := h
  refine ⟨a, ha, b, hb, c, d, ?_, ?_, ?_, fun hd => hRb (hR b hd)⟩
  · apply singleton_of_subset _ (hnL a ha)
    rw [← hLa]
    exact hL a
  · apply singleton_of_subset _ (hnL b hb)
    rw [← hLb]
    exact hL b
  · apply singleton_of_subset _ (hnR a ha)
    rw [← hRa]
    exact hR a

private theorem union_left (l r : Vector ℕ 6) (i : ℕ) :
    maskLists (columns l) i ⊆ maskLists (columns (l.zipWith (· ||| ·) r)) i := by
  intro c hc
  have hbit := (mem_filter.mp hc).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  simpa only [columns, Vector.getElem_zipWith, Nat.testBit_or, Bool.or_eq_true] using
    (Or.inl hbit : (columns l c).testBit i = true ∨ (columns r c).testBit i = true)

private theorem union_right (l r : Vector ℕ 6) (i : ℕ) :
    maskLists (columns r) i ⊆ maskLists (columns (l.zipWith (· ||| ·) r)) i := by
  intro c hc
  have hbit := (mem_filter.mp hc).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  simpa only [columns, Vector.getElem_zipWith, Nat.testBit_or, Bool.or_eq_true] using
    (Or.inr hbit : (columns l c).testBit i = true ∨ (columns r c).testBit i = true)

private theorem evaluateTree_sound {masks : ℕ → Fin 6 → ℕ} {N : ℕ}
    (tree : MaskTree) {start stop : ℕ} {summary : Vector ℕ 6}
    (h : evaluateTree masks N tree start = some (stop, summary)) :
    start ≤ stop ∧
      (∀ j, start ≤ j → j < stop → ∀ i, maskLists (masks j) i ⊆ maskLists (columns summary) i) ∧
      ((∀ j, start ≤ j → j < stop → ∀ i ∈ Icc 1 N, (maskLists (masks j) i).Nonempty) →
        ∀ j l, start ≤ j → j < l → l < stop →
          Clash N (maskLists (masks j)) (maskLists (masks l)) ∨
          Clash N (maskLists (masks l)) (maskLists (masks j))) := by
  induction tree generalizing start stop summary with
  | leaf i =>
    by_cases hi : i = start
    · subst i
      obtain ⟨rfl, rfl⟩ : start + 1 = stop ∧ Vector.ofFn (masks start) = summary := by
        simpa [evaluateTree] using h
      refine ⟨by omega, ?_, ?_⟩
      · intro j h₁ h₂ i
        have hj : j = start := by omega
        subst j
        have hcols : columns (Vector.ofFn (masks start)) = masks start := by
          funext c
          simp [columns]
        rw [hcols]
      · intro _ j l h₁ h₂ h₃
        omega
    · simp [evaluateTree, hi] at h
  | node t u iht ihu =>
    cases ht : evaluateTree masks N t start with
    | none => simp [evaluateTree, ht] at h
    | some left =>
      obtain ⟨mid, left⟩ := left
      cases hu : evaluateTree masks N u mid with
      | none => simp [evaluateTree, ht, hu] at h
      | some right =>
        obtain ⟨finish, right⟩ := right
        by_cases hc :
            (clashes (columns left) (columns right) N ||
              clashes (columns right) (columns left) N) = true
        · obtain ⟨rfl, rfl⟩ :
              finish = stop ∧ left.zipWith (· ||| ·) right = summary := by
            simpa only [evaluateTree, ht, hu, hc, ite_true, Option.some.injEq, Prod.mk.injEq] using h
          obtain ⟨hstart, hsubLeft, hsepLeft⟩ := iht ht
          obtain ⟨hstop, hsubRight, hsepRight⟩ := ihu hu
          refine ⟨hstart.trans hstop, ?_, ?_⟩
          · intro j hj hstopj i
            by_cases hjm : j < mid
            · exact (hsubLeft j hj hjm i).trans (union_left left right i)
            · exact (hsubRight j (le_of_not_gt hjm) hstopj i).trans (union_right left right i)
          · intro hne j l hj hjl hl
            by_cases hlm : l < mid
            · exact hsepLeft (fun j hj hmid => hne j hj (hmid.trans_le hstop)) j l hj hjl hlm
            · have hml : mid ≤ l := le_of_not_gt hlm
              by_cases hjm : mid ≤ j
              · exact hsepRight (fun j hj => hne j (hstart.trans hj)) j l hjm hjl hl
              · have hjm' : j < mid := lt_of_not_ge hjm
                rcases Bool.or_eq_true_iff.mp hc with hc | hc
                · exact Or.inl (clash_of_subsets (clashes_sound hc)
                    (hsubLeft j hj hjm') (hsubRight l hml hl)
                    (hne j hj (hjl.trans hl)) (hne l (hj.trans hjl.le) hl))
                · exact Or.inr (clash_of_subsets (clashes_sound hc)
                    (hsubRight l hml hl) (hsubLeft j hj hjm')
                    (hne l (hj.trans hjl.le) hl) (hne j hj (hjl.trans hl)))
        · simp [evaluateTree, ht, hu, hc] at h

/-- A successful tree separates every pair of distinct rows in certificate order. -/
theorem tree_separated {masks : ℕ → Fin 6 → ℕ} {N count : ℕ} {tree : MaskTree}
    (h : checkTree masks N count tree = true)
    (ha : ∀ j : Fin count, ∀ i ∈ Icc 1 N, (maskLists (masks j.val) i).Nonempty) :
    ∀ j l : Fin count, j < l →
      Clash N (maskLists (masks j.val)) (maskLists (masks l.val)) ∨
      Clash N (maskLists (masks l.val)) (maskLists (masks j.val)) := by
  cases he : evaluateTree masks N tree 0 with
  | none => simp [checkTree, he] at h
  | some result =>
    obtain ⟨stop, cols⟩ := result
    have hs : stop = count := by simpa [checkTree, he] using h
    subst stop
    have hne (j : ℕ) (_ : 0 ≤ j) (hj : j < count) :=
      ha ⟨j, hj⟩
    intro j l hjl
    exact (evaluateTree_sound tree he).2.2 hne j.val l.val (Nat.zero_le _) hjl l.isLt

end ClassicalSchur.IndependentSites
