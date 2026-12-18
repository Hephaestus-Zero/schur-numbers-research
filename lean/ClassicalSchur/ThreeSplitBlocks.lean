/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitProjection
import ClassicalSchur.ThreeSplitProfiles

/-!
# Putting the chosen endpoints in a common orientation

The simultaneous sign change fixing the first step at 182 is made after
extracting the link from the word. No selection rule is applied to a
rescaled word.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

open ObstructionClosure546 GreedyEndpoint

variable {w : Nat → Fin 6} {a b : Nat} {i : Colour}

private theorem chosen_cases (w : Nat → Fin 6) (a : Nat) :
    chosen w a = a ∨ chosen w a = 546 - a := by
  unfold chosen MixedPairCore.selected
  split <;> simp

def directed (w : Nat → Fin 6) (a : Nat) :=
  if chosen w 182 = 182 then chosen w a else opposite (chosen w a)

private theorem directed_third (w : Nat → Fin 6) : directed w 182 = 182 := by
  have := chosen_cases w 182
  unfold directed opposite
  split <;> omega

private theorem directed_extra (w : Nat → Fin 6)
    (lo : 1 ≤ a) (hi : a ≤ 272) (ne : a ≠ 182) : extra (directed w a) := by
  have := chosen_cases w a
  unfold extra pos directed opposite
  split <;> omega

private theorem chosen_nodup {L : List Nat}
    (sm : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272) (nd : L.Nodup) :
    (signed (L.map (chosen w))).Nodup := by
  have dn := mapND nd (chosen w) (by
    intro x hx y hy e
    have := sm _ hx
    have := sm _ hy
    have := chosen_cases w x
    have := chosen_cases w y
    omega)
  rw [signed,List.nodup_append]
  refine ⟨dn,mapND dn _ ?_,?_⟩
  · intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    have := sm _ ha
    have := sm _ hb
    have := chosen_cases w a
    have := chosen_cases w b
    unfold opposite at e
    omega
  · intro x hx y hy e
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
    have := sm _ ha
    have := sm _ hd
    have := chosen_cases w a
    have := chosen_cases w d
    unfold opposite at e
    by_cases h : a = d
    · subst d; omega
    · omega

theorem directed_frame (hc : Proper w) (hn : (mixedLabels w).length ≤ 3)
    (L : List Nat) (sm : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 272) (nd : L.Nodup)
    (mem : ∀ x ∈ L, colour w x = i)
    (cover : ∀ x ∈ mixedLabels w, colour w x = i → x ∈ L) :
    Frame (projected w) i (L.map (directed w)) := by
  have f : Frame (projected w) i (L.map (chosen w)) := by
    apply projected_frame hc hn _ _ (chosen_nodup sm nd)
    · intro x hx e
      exact List.mem_map.mpr ⟨x,cover _ hx e,rfl⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      have := sm _ hx
      have := chosen_cases w x
      refine ⟨by unfold pos; omega,?_⟩
      have folded : MixedPairCore.rep 546 (chosen w x) = x := by
        unfold MixedPairCore.rep
        omega
      rw [projected,folded]
      exact mem _ hx
  unfold directed
  by_cases e : chosen w 182 = 182
  · simpa only [e,↓reduceIte] using f
  · simpa only [e,↓reduceIte,List.map_map,Function.comp_def] using f.mirror

/-- Data for an arbitrary padded support. -/
structure Support (w : Nat → Fin 6) (a b : Nat) : Prop where
  proper : Proper w
  few : (mixedLabels w).length ≤ 3
  incl : mixedLabels w ⊆ [182,a,b]
  lowA : 1 ≤ a
  highA : a ≤ 272
  lowB : 1 ≤ b
  highB : b ≤ 272
  nA : a ≠ 182
  nB : b ≠ 182
  ne : a ≠ b

theorem get_support (hc : Proper w) (hn : (mixedLabels w).length ≤ 3) :
    ∃ a b, Support w a b := by
  obtain ⟨S,hs,sub⟩ := supports_complete hc hn
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,hi,ei⟩ := List.mem_range'.mp ha
  obtain ⟨mem,ord⟩ := List.mem_filter.mp hb
  obtain ⟨j,hj,ej⟩ := List.mem_range'.mp mem
  obtain ⟨lt,na,nb⟩ := of_decide_eq_true ord
  exact ⟨a,b,hc,hn,sub,by omega,by omega,by omega,by omega,na,nb,by omega⟩

namespace Support

theorem swap (s : Support w a b) : Support w b a := by
  refine ⟨s.proper,s.few,?_,s.lowB,s.highB,s.lowA,s.highA,s.nB,s.nA,s.ne.symm⟩
  intro x hx
  have := s.incl hx
  simp at this ⊢
  grind

theorem frame (s : Support w a b) (L : List Nat) (sub : L ⊆ [182,a,b]) (nd : L.Nodup)
    (mem : ∀ x ∈ L, colour w x = i)
    (cover : ∀ x ∈ [182,a,b], colour w x = i → x ∈ L) :
    Frame (projected w) i (L.map (directed w)) := by
  refine directed_frame s.proper s.few L ?_ nd mem (fun x hx => cover _ (s.incl hx))
  intro x hx
  have h := sub hx
  simp at h
  rcases h with rfl | rfl | rfl
  · decide
  · exact ⟨s.lowA,s.highA⟩
  · exact ⟨s.lowB,s.highB⟩


private theorem step (s : Support w a b) : extra (directed w a) :=
  directed_extra w s.lowA s.highA s.nA

theorem unused (s : Support w a b) (h : i ∉ [colour w 182,colour w a,colour w b]) :
    Profile (projected w) i .clean := by
  have f := s.frame (i := i) [] (by simp) (by simp) (by simp) (by
    intro x hx
    simp at hx h ⊢
    grind)
  exact profile_clean f.cover

theorem isolated (s : Support w a b)
    (ha : colour w 182 ≠ colour w a) (hb : colour w 182 ≠ colour w b) :
    Profile (projected w) (colour w 182) .third := by
  have f := s.frame (i := colour w 182) [182] (by simp) (by simp) (by simp) (by
    intro x hx
    simp at hx ⊢
    grind)
  simp only [List.map_cons,List.map_nil,directed_third] at f
  exact profile_third f

theorem alone (s : Support w a b)
    (ha : colour w 182 ≠ colour w a) (hab : colour w a ≠ colour w b) :
    Profile (projected w) (colour w a) .single := by
  have f := s.frame (i := colour w a) [a] (by simp) (by simp) (by simp) (by
    intro x hx
    simp at hx ⊢
    grind)
  exact profile_single f s.step

theorem joined (s : Support w a b)
    (ha : colour w 182 = colour w a) (hb : colour w 182 ≠ colour w b) :
    Profile (projected w) (colour w 182) .joined := by
  have f := s.frame (i := colour w 182) [182,a] (by simp)
    (by simp [Ne.symm s.nA]) (by simp [ha]) (by
      intro x hx
      simp at hx ⊢
      grind)
  simp only [List.map_cons,List.map_nil,directed_third] at f
  exact profile_joined f s.step

theorem other_two (s : Support w a b)
    (ha : colour w 182 ≠ colour w a) (hab : colour w a = colour w b) :
    Profile (projected w) (colour w a) .double := by
  have f := s.frame (i := colour w a) [a,b] (by simp)
    (by simp [s.ne]) (by simp [hab]) (by
      intro x hx
      simp at hx ⊢
      grind)
  exact profile_double f s.step s.swap.step

theorem together (s : Support w a b)
    (ha : colour w 182 = colour w a) (hb : colour w 182 = colour w b) :
    Profile (projected w) (colour w 182) .triple := by
  have f := s.frame (i := colour w 182) [182,a,b] (by simp)
    (by simp [Ne.symm s.nA,Ne.symm s.nB,s.ne]) (by simp [← ha,← hb]) (by simp)
  simp only [List.map_cons,List.map_nil,directed_third] at f
  exact profile_triple f s.step s.swap.step

end Support

end ClassicalSchur.ThreeSplit.Cycle
