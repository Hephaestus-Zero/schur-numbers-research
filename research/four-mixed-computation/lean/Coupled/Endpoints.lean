/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitCoverage

/-!
# Switching one endpoint and the subgroup of order seven

A nonterminal endpoint on the unused side of a mixed label is
another valid choice. The six multiples of n in a word through 7n
can force such an alternative without any graph computation.
-/

namespace ClassicalSchur.Coupled.Endpoints
open ThreeSplit GreedyEndpoint ObstructionClosure546

variable {k d n : Nat} {c : Nat → Fin k} {r : Fin k}
    {w : Nat → Fin 6}

private theorem no_sum (p : MixedPairCore.Proper n c) {a b s : Nat}
    (ha : 0 < a) (hb : 0 < b) (hs : s ≤ n) (eq : a+b = s)
    (u : c a = r) (v : c b = r) : c s ≠ r := by
  intro e
  subst s
  exact p _ _ ha hb hs ⟨u.trans v.symm,v.trans e.symm⟩

private theorem pick {t : Nat} (g : greedy n c t = r) :
    c t = r ∨ (c t = c n ∧ c (n-t) = r) := by
  unfold greedy at g
  split at g
  next eq => exact .inr ⟨eq,g⟩
  next => exact .inl g

theorem order_seven (p : MixedPairCore.Proper (7*d) c) (hd : 0 < d)
    (a : greedy (7*d) c d = r) (b : greedy (7*d) c (2*d) = r)
    (u : greedy (7*d) c (3*d) = r) :
    c d = r ∧ c (2*d) = c (7*d) ∧ c (3*d) = r ∧ c (4*d) ≠ r ∧
    c (4*d) ≠ c (7*d) ∧ c (5*d) = r ∧ c (6*d) ≠ r ∧ c (2*d) ≠ r := by
  have alternatives : c (3*d) = r ∨ c (4*d) = r := by
    rcases pick u with e|⟨_,e⟩
    · exact .inl e
    · right; rwa [show 7*d-3*d = 4*d by omega] at e
  have one : c d = r := by
    rcases pick a with e|⟨first,last⟩
    · exact e
    rw [show 7*d-d = 6*d by omega] at last
    have two : c (2*d) = r := (pick b).resolve_right (fun z =>
      no_sum p (by omega) (by omega) (by omega) (by omega) first first z.1)
    rcases alternatives with third|fourth
    · exact False.elim (no_sum p (by omega) (by omega) (by omega) (by omega) third third last)
    · exact False.elim (no_sum p (by omega) (by omega) (by omega) (by omega) two fourth last)
  have two : c (2*d) ≠ r := no_sum p hd hd (by omega) (by omega) one one
  obtain ⟨low,high⟩ := (pick b).resolve_left two
  rw [show 7*d-2*d = 5*d by omega] at high
  have fourth : c (4*d) ≠ r := fun e =>
    no_sum p (by omega) (by omega) (by omega) (by omega) one e high
  have third := alternatives.resolve_right fourth
  exact ⟨one,low,third,fourth,no_sum p (by omega) (by omega) (by omega) (by omega) low low,high,
    no_sum p (by omega) (by omega) (by omega) (by omega) third third,two⟩

def unused (w : Nat → Fin 6) (x : Nat) :=
  if w x = w 546 then x else 546-x

def changeAt (w : Nat → Fin 6) (d x : Nat) :=
  if x = d then w (unused w d) else greedy 546 w x

theorem changed (p : Proper w) (ok : w (unused w d) ≠ w 546) :
    ∀ x, Label x → MixedPairCore.Available 546 w x (changeAt w d x) := by
  intro x hx
  by_cases eq : x = d
  · subst x
    rw [changeAt,ite_eq_left rfl]
    refine ⟨ok,?_⟩
    unfold unused; split <;> simp
  rw [changeAt,ite_eq_right eq,← selected_eq_greedy]
  exact MixedPairCore.selected_available p hx.1 (by have := hx.2; omega)

theorem moves_colour (m : d ∈ mixedLabels w) :
    changeAt w d d ≠ greedy 546 w d := by
  have ne := (mem_mixedLabels.mp m).2.2
  rw [changeAt,ite_eq_left rfl]
  unfold unused greedy
  split
  · exact ne
  · exact Ne.symm ne

theorem holes (p : Proper w) :
    (∀ a ∈ mixedLabels w, ∀ b ∈ mixedLabels w, ∀ d ∈ mixedLabels w,
        unused w a + unused w b ≠ unused w d) ∨
    (∃ d ∈ mixedLabels w, changeAt w d d ≠ greedy 546 w d ∧
        ∀ x, Label x → MixedPairCore.Available 546 w x (changeAt w d x)) := by
  by_cases all : ∀ a ∈ mixedLabels w, w (unused w a) = w 546
  · left
    intro a ha b hb d hd
    have sm (x : Nat) (h : x ∈ mixedLabels w) : 0 < unused w x ∧ unused w x < 546 := by
      have := mem_mixedLabels.mp h
      unfold unused
      split <;> omega
    intro e
    exact no_sum (n := 546) p (sm _ ha).1 (sm _ hb).1
      (Nat.le_of_lt (sm _ hd).2) e (all _ ha) (all _ hb) (all _ hd)
  right
  apply Classical.byContradiction
  intro no
  exact all fun a ha => Classical.byContradiction
    (fun h => no ⟨a,ha,moves_colour ha,changed p h⟩)

end ClassicalSchur.Coupled.Endpoints
