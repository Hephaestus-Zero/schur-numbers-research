/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Count

/-! Three disjoint sum-free classes A,B,C, with the remaining residues H.
A peak is the largest intersection of two independently translated classes.
In the application every triple intersection has size at most four. -/

namespace ClassicalSchur.Residues

open scoped Classical
noncomputable section

def separate (A B : Family) := ∀ x, A x → ¬B x
def sparse (A : Family) := ∀ s, A s → ∀ x, A x → ¬shift A s x
def joint (A B : Family) (u v : R) : Family := both (shift A u) (shift B v)

structure Peak (A B : Family) (p : Nat) : Prop where
  le : ∀ u v, size (joint A B u v) ≤ p
  atPeak : ∃ u v, size (joint A B u v) = p
  small : p ≤ 21

theorem peak_exists {A B : Family} (ub : ∀ u v, size (joint A B u v) ≤ 21) :
    ∃ p, Peak A B p := by
  obtain ⟨⟨u,v⟩,h⟩ := attained (fun t : R × R => size (joint A B t.1 t.2))
    (0,0) 21 (fun _ => ub _ _)
  exact ⟨_,⟨fun i j => h (i,j), ⟨u,v,rfl⟩, ub _ _⟩⟩

theorem Peak.rev {A B : Family} {p : Nat} (pk : Peak A B p) : Peak B A p := by
  have e (u v : R) : joint B A u v = joint A B v u := by
    funext x; exact propext And.comm
  obtain ⟨i,j,h⟩ := pk.atPeak
  exact ⟨fun u v => by rw [e]; exact pk.le v u, ⟨j,i,by rw [e,h]⟩,pk.small⟩

structure System (A B C H : Family) : Prop where
  cover : ∀ x, H x ∨ A x ∨ B x ∨ C x
  ab : separate A B
  bc : separate B C
  ca : separate C A
  ha : separate H A
  hb : separate H B
  hc : separate H C
  fa : sparse A
  fb : sparse B
  fc : sparse C
  four : ∀ u v t, size (both (shift A t) (joint B C u v)) ≤ 4

variable {A B C H : Family} {p q r : Nat}

theorem System.partition (m : System A B C H) :
    size A + size B + size C + size H = 182 := by
  unfold size
  rw [← total_add, ← total_add, ← total_add]
  have e : (fun x => hit (A x) + hit (B x) + hit (C x) + hit (H x)) = (fun _ => 1) := by
    funext x
    rcases m.cover x with h | h | h | h
    · rw [yes h, no (m.ha x h), no (m.hb x h), no (m.hc x h)]
    · rw [yes h, no (m.ab x h), no (fun v => m.ca x v h), no (fun v => m.ha x v h)]
    · rw [yes h, no (fun v => m.ab x v h), no (m.bc x h), no (fun v => m.hb x v h)]
    · rw [yes h, no (m.ca x h), no (fun v => m.bc x v h), no (fun v => m.hc x v h)]
  rw [e, total_const]

theorem size_cover {S D E F : Family}
    (inc : ∀ x, S x → D x ∨ E x ∨ F x) :
    size S ≤ size (both S D) + size (both S E) + size (both S F) := by
  unfold size
  rw [← total_add, ← total_add]
  apply total_mono
  intro x
  by_cases s : S x
  · rcases inc x s with h|h|h
    · rw [yes s, yes (show both S D x from ⟨s,h⟩)]; omega
    · rw [yes s, yes (show both S E x from ⟨s,h⟩)]; omega
    · rw [yes s, yes (show both S F x from ⟨s,h⟩)]; omega
  · rw [no s]; omega

theorem overlap {X Y H : Family} :
    size (both X H) + size (both Y H) ≤ size H + size (both (both X Y) H) := by
  unfold size
  rw [← total_add, ← total_add]
  apply total_mono
  intro x
  by_cases u : X x <;> by_cases v : Y x <;> by_cases k : H x <;>
    simp [both, hit, u,v,k]

end
end ClassicalSchur.Residues
