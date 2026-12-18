import ClassicalSchur.ChargeBooleanSeparation
import Mathlib.Data.ZMod.Basic

/-! Chinese-remainder bridge from a two-coordinate decomposition to periods. -/
namespace ClassicalSchur.ChargeBooleanPeriod

/-- If a Boolean-valued function splits into a 26-coordinate part and a
3-coordinate part over the field with 157 elements, one period follows. -/
theorem boolean_decomposition_periodic (f : ℕ → ZMod 157)
    (a : Fin 26 → ZMod 157) (b : Fin 3 → ZMod 157)
    (hdecomp : ∀ n, f n = a ⟨n % 26, Nat.mod_lt _ (by decide)⟩ +
                                b ⟨n % 3, Nat.mod_lt _ (by decide)⟩)
    (hbool : ∀ n, f n = 0 ∨ f n = 1) :
    (∀ n, f (n + 26) = f n) ∨ (∀ n, f (n + 3) = f n) := by
  let : Fact (Nat.Prime 157) := ⟨by decide⟩
  have hcoord : ∀ i j, a i + b j = 0 ∨ a i + b j = 1 := by
    intro i j
    let n := i.val + 26 * ((2 * (j.val + 3 - i.val % 3)) % 3)
    have hi : n % 26 = i.val := by dsimp [n]; omega
    have hj : n % 3 = j.val := by
      have hm : i.val % 3 < 3 := Nat.mod_lt _ (by decide)
      have hjlt := j.isLt
      interval_cases hmi : i.val % 3 <;> interval_cases hjv : j.val <;>
        simp [n, Nat.add_mod, hmi, hjv]
    have hni : (⟨n % 26, Nat.mod_lt _ (by decide)⟩ : Fin 26) = i := Fin.ext hi
    have hnj : (⟨n % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = j := Fin.ext hj
    have hn := hbool n
    rw [hdecomp n, hni, hnj] at hn
    exact hn
  obtain ha | hb := ClassicalSchur.ChargeBooleanSeparation.one_factor_constant
    (K := ZMod 157) (by decide) a b hcoord
  · right
    intro n
    rw [hdecomp, hdecomp]
    congr 1
    · exact ha _ _
    · apply congrArg b
      apply Fin.ext
      change (n + 3) % 3 = n % 3
      simp
  · left
    intro n
    rw [hdecomp, hdecomp]
    congr 1
    · apply congrArg a
      apply Fin.ext
      change (n + 26) % 26 = n % 26
      simp
    · exact hb _ _

end ClassicalSchur.ChargeBooleanPeriod
