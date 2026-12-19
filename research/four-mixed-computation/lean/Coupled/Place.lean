/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Specs
import Coupled.Distinct
import ClassicalSchur.ThreeSplitCoverage

/-! # Locate the two repeated steps in a colouring of the cycle -/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit ThreeSplit.Cycle Eight GreedyEndpoint ObstructionClosure546

variable {S : List Nat} {f : Nat → Colour} {x y z : Nat} {i j k : Colour}
    {w : Nat → Fin 6}

def perm (i j k : Colour) (u : Colour) : Colour :=
  let L := ([i,j,k] ++ List.finRange 5).eraseDups
  ⟨L.idxOf u % 5,by omega⟩

set_option maxHeartbeats 3000000 in
theorem good : ∀ i j k : Colour, i ≠ j → i ≠ k → j ≠ k →
    perm i j k i = 0 ∧ perm i j k j = 1 ∧ perm i j k k = 2 ∧
    ∀ a b, perm i j k a = perm i j k b → a = b := by
  decide +kernel

def Pick (x : Nat) := 1 ≤ x ∧ x ≤ 272 ∧ x ≠ 182

theorem alone (co : Covers f S) (hy : Pick y)
    (only : ∀ d ∈ S, f d = i → d = y) : Pin (circle f) i y := by
  refine ⟨hy.1,hy.2.1,?_⟩
  have hit (u : Nat) (m : fold u ∈ S ∧ f (fold u) = i) : u ∈ [y,546-y] := by
    have e := only _ m.1 m.2
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold fold MixedPairCore.rep at e
    unfold Pick at hy
    omega
  exact fun a b l => (touches co l).imp (hit _) (hit _)

theorem unused (co : Covers f S) (no : ∀ d ∈ S, f d ≠ i) : Clean (circle f) i := by
  intro u v l
  rcases touches co l with h|h <;> exact False.elim (no _ h.1 h.2)

theorem together (co : Covers f S) (hx : Pick x) (red : f x = i)
    (only : ∀ d ∈ S, f d = i → d = 182 ∨ d = x)
    (sign : f (offset 182 x) ≠ i ∨ f (MixedPairCore.rep 546 (x+182)) ≠ i) :
    ∃ t, Joined (circle f) i t := by
  have sel : ∃ t, (t = x ∨ t = 546-x) ∧ circle f (alpha t) ≠ i := by
    unfold Pick at hx
    rcases sign with e|e
    · refine ⟨x,.inl rfl,?_⟩
      rw [circle,show fold (alpha x) = offset 182 x by
        unfold fold alpha gap offset MixedPairCore.rep; omega]
      exact e
    · refine ⟨546-x,.inr rfl,?_⟩
      rw [circle,show fold (alpha (546-x)) = MixedPairCore.rep 546 (x+182) by
        unfold fold alpha gap MixedPairCore.rep; omega]
      exact e
  obtain ⟨t,e,no⟩ := sel
  unfold Pick at hx
  refine ⟨t,circle_sym f,by unfold extra pos; omega,?_,no,?_⟩
  · rwa [circle,show fold t = x by unfold fold MixedPairCore.rep; omega]
  have hit (u : Nat) (m : fold u ∈ S ∧ f (fold u) = i) : u ∈ steps t := by
    have a := only _ m.1 m.2
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false]
    unfold fold MixedPairCore.rep at a
    omega
  exact fun a b l => (touches co l).imp (hit _) (hit _)

theorem sign_greedy (hc : Proper w) (hx : Pick x) (red : colour w x = colour w 182)
    (only : ∀ d ∈ mixedLabels w, colour w d = colour w 182 → d = 182 ∨ d = x) :
    colour w (offset 182 x) ≠ colour w 182 ∨
    colour w (MixedPairCore.rep 546 (x+182)) ≠ colour w 182 := by
  let a := offset 182 x
  let b := MixedPairCore.rep 546 (x+182)
  apply Classical.byContradiction
  intro no
  have aa : colour w a = colour w 182 := Classical.byContradiction (fun n => no (.inl n))
  have bb : colour w b = colour w 182 := Classical.byContradiction (fun n => no (.inr n))
  have all (m : Nat) (h : m = x ∨ m = a ∨ m = b) :
      colour w m = colour w 182 := h.elim (fun e => e.symm ▸ red)
        (fun u => u.elim (fun e => e.symm ▸ aa) (fun e => e.symm ▸ bb))
  have split (m : Nat) (h : m = a ∨ m = b) : m = x := by
    have mem := all m (.inr h)
    unfold Pick at hx
    have bounds : 1 ≤ m ∧ m ≤ 273 ∧ m ≠ 182 := by
      unfold a b offset MixedPairCore.rep at h; omega
    have mix := mixed_of_orbit hc bounds.1 bounds.2.1 bounds.2.2 mem
      (all _ (by unfold a b MixedPairCore.rep offset at *; omega))
      (all _ (by unfold a b MixedPairCore.rep offset at *; omega))
    have ne : m ≠ 273 := by intro e; subst m; exact mix rfl
    exact (only _ (mem_mixedLabels.mpr ⟨bounds.1,by omega,mix⟩) mem).resolve_left bounds.2.2
  have u := split a (.inl rfl)
  have v := split b (.inr rfl)
  unfold Pick at hx
  unfold a offset at u
  unfold b MixedPairCore.rep at v
  omega

end ClassicalSchur.Coupled.Growth
