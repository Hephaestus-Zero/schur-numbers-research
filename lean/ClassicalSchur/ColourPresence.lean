/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.TwoColourCore

/-!
# Colour occurrence from the five-colour bound

The five-colour upper bound is an explicit hypothesis. This proof does not
import an unverified coverage of any backdoor or a classification of words.
-/
namespace ClassicalSchur.ColourPresence
open TwoColourCore

def rank (i v : Fin 6) : Nat := v.val - (if i.val < v.val then 1 else 0)

theorem rank_lt_five {i v : Fin 6} (hvi : v ≠ i) : rank i v < 5 := by
  have hvi' : v.val ≠ i.val := fun h => hvi (Fin.ext h)
  have hv := v.isLt
  have hi := i.isLt
  simp only [rank]
  split <;> omega

theorem rank_injective {i v w : Fin 6} (hvi : v ≠ i) (hwi : w ≠ i)
    (he : rank i v = rank i w) : v = w := by
  apply Fin.ext
  have hvi' : v.val ≠ i.val := fun h => hvi (Fin.ext h)
  have hwi' : w.val ≠ i.val := fun h => hwi (Fin.ext h)
  simp only [rank] at he
  split at he <;> split at he <;> omega

def encode (i v : Fin 6) : Fin 5 := ⟨rank i v % 5, Nat.mod_lt _ (by omega)⟩

theorem encode_injective {i v w : Fin 6} (hvi : v ≠ i) (hwi : w ≠ i)
    (he : encode i v = encode i w) : v = w := by
  apply rank_injective hvi hwi
  have hv := rank_lt_five hvi
  have hw := rank_lt_five hwi
  have hvw := congrArg Fin.val he
  simpa [encode, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] using hvw

/-- No five-colouring of 161 forces each colour to occur in the given prefix. -/
theorem colour_occurs {n : Nat} {c : Nat → Fin 6} {i : Fin 6} (hn : 161 ≤ n)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ n →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (noFive : ∀ f : Nat → Fin 5, ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x+y ≤ 161 ∧
      f x = f y ∧ f y = f (x+y)) :
    ∃ x, colour n c i x = true := by
  classical
  by_cases h : ∃ x, colour n c i x = true
  · exact h
  have avoid (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 161) : c x ≠ i := by
    intro he
    apply h
    refine ⟨x,?_⟩
    simp [colour, hx, show x ≤ n by omega, he]
  let f : Nat → Fin 5 := fun x => encode i (c x)
  obtain ⟨x,y,hx,hy,hxy,h1,h2⟩ := noFive f
  have ax := avoid x hx (by omega)
  have ay := avoid y hy (by omega)
  have az := avoid (x+y) (by omega) hxy
  have e1 : c x = c y := encode_injective ax ay h1
  have e2 : c y = c (x+y) := encode_injective ay az h2
  exfalso
  exact proper x y hx hy (by omega) ⟨e1,e2⟩

end ClassicalSchur.ColourPresence
