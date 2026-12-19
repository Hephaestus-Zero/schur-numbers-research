/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitBlocks

/-!
# At least four mixed pairs at 546

The cases below group the three directed steps by colour. All other
colours have triangle-free links. Each case bounds the full projected
clique strictly below 546. The proof uses no external Schur or Ramsey
bound and no graph-exclusion premise.
-/

namespace ClassicalSchur.ThreeSplit
open ObstructionClosure546 GreedyEndpoint

namespace Cycle

private theorem remaining {L : List Colour} (nd : L.Nodup) :
    ∃ C : List Colour, C.Nodup ∧ C.length = 5 - L.length ∧ ∀ i, i ∈ C ↔ i ∉ L := by
  induction L with
  | nil => exact ⟨List.finRange 5,List.nodup_finRange _,by simp,by simp⟩
  | cons i L ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨C,nc,hc,e⟩ := ih nd
    have mem := (e i).mpr hi
    refine ⟨C.erase i,nc.erase _,?_,?_⟩
    · rw [List.length_erase_of_mem mem,hc,List.length_cons]
      omega
    intro j
    by_cases eq : j = i
    · subst j; simp [nc.not_mem_erase]
    · rw [List.mem_erase_of_ne eq,e]
      simp [eq]

variable {w : Nat → Fin 6} {a b : Nat}

private theorem rule_out (s : Support w a b) (A : List Entry)
    (nd : (A.map Prod.fst).Nodup)
    (cover : [colour w 182,colour w a,colour w b] ⊆ A.map Prod.fst)
    (pro : Profiles (projected w) A)
    (lt : capacity 5 (A.map Prod.snd ++ List.replicate (5-A.length) .clean) < 546) :
    False := by
  obtain ⟨C,_,hc,rest⟩ := remaining nd
  rw [List.length_map] at hc
  let E : List Entry := A ++ C.map (fun j => (j, Tag.clean))
  have full : ∀ j : Colour, j ∈ E.map Prod.fst := by
    intro j
    by_cases h : j ∈ A.map Prod.fst
    · unfold E
      rw [List.map_append]
      exact List.mem_append.mpr (.inl h)
    · have m : j ∈ C := (rest j).mpr h
      simp [E,m]
  have prof : Profiles (projected w) E := by
    intro e he
    rcases List.mem_append.mp he with m | m
    · exact pro e m
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    exact s.unused (fun h => (rest j).mp hj (cover h))
  have card := nd.length_le_of_subset (show A.map Prod.fst ⊆ List.finRange 5 from
    fun {_} _ => List.mem_finRange _)
  simp at card
  have size : E.length = 5 := by
    simp only [E,List.length_append,List.length_map,hc]
    omega
  have cl : Clique (projected w) (E.map Prod.fst) (List.range 546) :=
    ⟨List.nodup_range,fun _ h => List.mem_range.mp h,fun _ _ _ _ _ => full _⟩
  have h := palette prof 5 size _ cl
  simp only [E,List.length_range,List.map_append,List.map_map,Function.comp_def,
    List.map_const',hc] at h
  exact Nat.not_le_of_gt lt h

private theorem joined_case (s : Support w a b)
    (ha : colour w 182 = colour w a) (hb : colour w 182 ≠ colour w b) : False := by
  apply rule_out s [(colour w 182,.joined),(colour w b,.single)]
  · simp [hb]
  · intro x hx
    simp [← ha] at hx ⊢
    exact hx
  · intro e he
    simp at he
    rcases he with rfl | rfl
    · exact s.joined ha hb
    · exact s.swap.alone hb (by grind)
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq capacities.2.2.1) (by decide)

private theorem impossible (s : Support w a b) : False := by
  by_cases ha : colour w 182 = colour w a
  · by_cases hb : colour w 182 = colour w b
    · apply rule_out s [(colour w 182,.triple)]
      · simp
      · intro x hx
        simpa [← ha,← hb] using hx
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        exact s.together ha hb
      · exact Nat.lt_of_le_of_lt (Nat.le_of_eq capacities.1) (by decide)
    · exact joined_case s ha hb
  by_cases hb : colour w 182 = colour w b
  · exact joined_case s.swap hb ha
  by_cases hab : colour w a = colour w b
  · apply rule_out s [(colour w a,.double),(colour w 182,.third)]
    · simp [Ne.symm ha]
    · intro x hx
      simp [← hab] at hx ⊢
      grind
    · intro e he
      simp at he
      rcases he with rfl | rfl
      · exact s.other_two ha hab
      · exact s.isolated ha hb
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq capacities.2.1) (by decide)
  · apply rule_out s [(colour w 182,.third),(colour w a,.single),(colour w b,.single)]
    · simp [ha,hb,hab]
    · simp
    · intro e he
      simp at he
      rcases he with rfl | rfl | rfl
      · exact s.isolated ha hb
      · exact s.alone ha hab
      · exact s.swap.alone hb (Ne.symm hab)
    · exact Nat.lt_of_le_of_lt (Nat.le_of_eq capacities.2.2.2) (by decide)

end Cycle

/-- Any proper six-colouring through 546 has at least four mixed pairs. -/
theorem four_le_mixedLabels {w : Nat → Fin 6} (hc : Proper w) :
    4 ≤ (mixedLabels w).length := by
  by_cases hn : (mixedLabels w).length ≤ 3
  · obtain ⟨a,b,s⟩ := Cycle.get_support hc hn
    exact False.elim (Cycle.impossible s)
  · omega

/-- The same lower bound in the project's finite-word convention. -/
theorem four_le_word {w : Fin 546 → Fin 6} (hc : ProperWord w) :
    4 ≤ (mixedLabels (extendWord w)).length :=
  four_le_mixedLabels ((proper_extendWord w).mpr hc)

end ClassicalSchur.ThreeSplit
