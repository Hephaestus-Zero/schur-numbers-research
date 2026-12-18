/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
-/
import ClassicalSchur.GreedyEndpoint546

/-!
# Moving an exceptional coset back to the original word

The graph calculation may use a different unit modulo 546 for each row.
The greedy endpoint rule is only used after returning to the original word.
-/
namespace ClassicalSchur.ThreeSplit
open ObstructionClosure546 GreedyEndpoint MixedPairCore

def Unit546 (u : Nat) : Prop := ∃ v, v * u % 546 = 1

private theorem nonzero {u a : Nat} (hu : Unit546 u) (ha : 1 ≤ a) (hb : a < 546) :
    u * a % 546 ≠ 0 := by
  obtain ⟨v, hv⟩ := hu
  intro h
  have he : v * (u*a) % 546 = a := by
    rw [← Nat.mul_assoc, Nat.mul_mod, hv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hb]
  rw [Nat.mul_mod, h, Nat.mul_zero, Nat.zero_mod] at he
  omega

private theorem pull_orbit {u a : Nat} (hu : Unit546 u) (ha : 1 ≤ a) (hb : a ≤ 91) :
    let m := pull 546 u a
    1 ≤ m ∧ m ≤ 273 ∧ m ≠ 182 ∧
      ((rep 546 (m+182) = pull 546 u (182+a) ∧ offset 182 m = pull 546 u (182-a)) ∨
       (rep 546 (m+182) = pull 546 u (182-a) ∧ offset 182 m = pull 546 u (182+a))) := by
  have hn := nonzero hu ha (by omega)
  have hp := nonzero hu (a := 182+a) (by omega) (by omega)
  have hm := nonzero hu (a := 182-a) (by omega) (by omega)
  have hq : u * 182 % 546 = 182 ∨ u * 182 % 546 = 364 := by
    have := nonzero hu (a := 182) (by decide) (by decide)
    omega
  have plus : u * (182+a) % 546 = (u * 182 % 546 + u*a % 546) % 546 := by
    rw [Nat.mul_add, Nat.add_mod]
  have minus : u * (182-a) % 546 = (u * 182 % 546 + 546 - u*a % 546) % 546 := by
    have he : (u * (182-a) % 546 + u*a % 546) % 546 = u * 182 % 546 := by
      rw [← Nat.add_mod, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    omega
  rw [plus] at hp
  rw [minus] at hm
  dsimp only [pull, rep, offset]
  rw [plus, minus]
  rcases hq with h | h <;> rw [h] at hm hp ⊢ <;>
    by_cases hle : u*a % 546 ≤ 273 <;> omega

/-- Containment of one transformed, folded coset in the colour of 182
already forces four splits. No support representative is needed. -/
theorem four_le_of_unit_coset {w : Nat → Fin 6} (hc : ObstructionClosure546.Proper w)
    {u a : Nat} (hu : Unit546 u) (ha : 1 ≤ a) (hb : a ≤ 91)
    (h₁ : colour w (pull 546 u a) = colour w 182)
    (h₂ : colour w (pull 546 u (182-a)) = colour w 182)
    (h₃ : colour w (pull 546 u (182+a)) = colour w 182) :
    4 ≤ (mixedLabels w).length := by
  obtain ⟨hl, hh, hn, hor⟩ := pull_orbit hu ha hb
  rcases hor with ⟨hp, hm⟩ | ⟨hp, hm⟩
  · exact four_le_of_orbit hc hl hh hn h₁ (by rw [hp]; exact h₃) (by rw [hm]; exact h₂)
  · exact four_le_of_orbit hc hl hh hn h₁ (by rw [hp]; exact h₂) (by rw [hm]; exact h₃)

end ClassicalSchur.ThreeSplit
