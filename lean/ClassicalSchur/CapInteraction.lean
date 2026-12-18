/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Std

/-!
# Interaction between the proposed 546 and 548 cap classes

This proves a concrete obstruction on the two classified shapes. It does not
assume or prove their classification. The final hypothesis follows from the
four-colour Schur bound on the progression 5, 10, ..., 225.
-/
namespace ClassicalSchur.CapInteraction

universe u
variable {α : Type u}

def R546 (x : Nat) : Prop := x % 5 = 1 ∨ x % 5 = 4
def I546 (x : Nat) : Prop := (110 ≤ x ∧ x ≤ 218) ∨ (437 ≤ x ∧ x ≤ 546)
def R548 (x : Nat) : Prop := x % 5 = 2 ∨ x % 5 = 3
def I548 (x : Nat) : Prop := (110 ≤ x ∧ x ≤ 219) ∨ (439 ≤ x ∧ x ≤ 548)

def HasShape (c : Nat → α) (n : Nat) (i : α) (P : Nat → Prop) : Prop :=
  ∀ x, 1 ≤ x → x ≤ n → (c x = i ↔ P x)

theorem incompatible {c : Nat → α} {i j : α}
    (h546 : HasShape c 546 i R546 ∨ HasShape c 546 i I546)
    (h548 : HasShape c 548 j R548 ∨ HasShape c 548 j I548)
    (hpalette : ∃ x, 1 ≤ x ∧ x ≤ 45 ∧ (c (5*x) = i ∨ c (5*x) = j)) : False := by
  rcases h546 with hR | hI <;> rcases h548 with hS | hJ
  · have hij : i ≠ j := by
      intro h
      have ci := (hR 1 (by omega) (by omega)).mpr (by simp [R546])
      have nj := (hS 1 (by omega) (by omega)).mp (ci.trans h)
      simp [R548] at nj
    obtain ⟨x,hx,hx',he⟩ := hpalette
    have hmin : 1 ≤ 5*x := by omega
    have hmax : 5*x ≤ 546 := by omega
    rcases he with e | e
    · have r := (hR (5*x) hmin hmax).mp e
      simp [R546] at r
    · have r := (hS (5*x) hmin (by omega)).mp e
      simp [R548] at r
  · have ci := (hR 111 (by omega) (by omega)).mpr (by simp [R546])
    have cj := (hJ 111 (by omega) (by omega)).mpr (by simp [I548])
    have hij : i = j := ci.symm.trans cj
    have c1 := (hR 1 (by omega) (by omega)).mpr (by simp [R546])
    have r := (hJ 1 (by omega) (by omega)).mp (c1.trans hij)
    simp [I548] at r
  · have ci := (hI 112 (by omega) (by omega)).mpr (by simp [I546])
    have cj := (hS 112 (by omega) (by omega)).mpr (by simp [R548])
    have hij : i = j := ci.symm.trans cj
    have c110 := (hI 110 (by omega) (by omega)).mpr (by simp [I546])
    have r := (hS 110 (by omega) (by omega)).mp (c110.trans hij)
    simp [R548] at r
  · have ci := (hI 110 (by omega) (by omega)).mpr (by simp [I546])
    have cj := (hJ 110 (by omega) (by omega)).mpr (by simp [I548])
    have hij : i = j := ci.symm.trans cj
    have c219 := (hJ 219 (by omega) (by omega)).mpr (by simp [I548])
    have r := (hI 219 (by omega) (by omega)).mp (c219.trans hij.symm)
    simp [I546] at r


/-- Remove the two excluded colour labels by their ranks. -/
def rank (i j v : Fin 6) : Nat :=
  v.val - (if i.val < v.val then 1 else 0) - (if j.val < v.val then 1 else 0)

theorem rank_lt_four {i j v : Fin 6} (hij : i ≠ j) (hvi : v ≠ i) (hvj : v ≠ j) :
    rank i j v < 4 := by
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hvi' : v.val ≠ i.val := fun h => hvi (Fin.ext h)
  have hvj' : v.val ≠ j.val := fun h => hvj (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  have hv := v.isLt
  simp only [rank]
  split <;> split <;> omega

theorem rank_injective {i j v w : Fin 6} (hij : i ≠ j)
    (hvi : v ≠ i) (hvj : v ≠ j) (hwi : w ≠ i) (hwj : w ≠ j)
    (he : rank i j v = rank i j w) : v = w := by
  apply Fin.ext
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hvi' : v.val ≠ i.val := fun h => hvi (Fin.ext h)
  have hvj' : v.val ≠ j.val := fun h => hvj (Fin.ext h)
  have hwi' : w.val ≠ i.val := fun h => hwi (Fin.ext h)
  have hwj' : w.val ≠ j.val := fun h => hwj (Fin.ext h)
  simp only [rank] at he
  split at he <;> split at he <;> split at he <;> split at he <;> omega

def encode (i j v : Fin 6) : Fin 4 := ⟨rank i j v % 4, Nat.mod_lt _ (by omega)⟩

theorem encode_injective {i j v w : Fin 6} (hij : i ≠ j)
    (hvi : v ≠ i) (hvj : v ≠ j) (hwi : w ≠ i) (hwj : w ≠ j)
    (he : encode i j v = encode i j w) : v = w := by
  apply rank_injective hij hvi hvj hwi hwj
  have hv := rank_lt_four hij hvi hvj
  have hw := rank_lt_four hij hwi hwj
  have hvw := congrArg Fin.val he
  simpa [encode, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] using hvw

/-- No four-colouring of 45 positions gives the needed palette witness. -/
theorem palette_from_noFour {c : Nat → Fin 6} {i j : Fin 6} (hij : i ≠ j)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 225 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (noFour : ∀ f : Nat → Fin 4, ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x+y ≤ 45 ∧
      f x = f y ∧ f y = f (x+y)) :
    ∃ x, 1 ≤ x ∧ x ≤ 45 ∧ (c (5*x) = i ∨ c (5*x) = j) := by
  classical
  by_cases h : ∃ x, 1 ≤ x ∧ x ≤ 45 ∧ (c (5*x) = i ∨ c (5*x) = j)
  · exact h
  have hn := h
  have avoid (x : Nat) (hx : 1 ≤ x) (hx' : x ≤ 45) :
      c (5*x) ≠ i ∧ c (5*x) ≠ j := by
    constructor <;> intro he <;> apply hn <;> exact ⟨x,hx,hx',by simp [he]⟩
  let f : Nat → Fin 4 := fun x => encode i j (c (5*x))
  obtain ⟨x,y,hx,hy,hxy,h1,h2⟩ := noFour f
  have ax := avoid x hx (by omega)
  have ay := avoid y hy (by omega)
  have az := avoid (x+y) (by omega) hxy
  have e1 : c (5*x) = c (5*y) := encode_injective hij ax.1 ax.2 ay.1 ay.2 h1
  have e2 : c (5*y) = c (5*(x+y)) := encode_injective hij ay.1 ay.2 az.1 az.2 h2
  exfalso
  apply proper (5*x) (5*y) (by omega) (by omega) (by omega)
  exact ⟨e1, by simpa [Nat.mul_add] using e2⟩


/-- The two cap shapes, when they occur, use different colours. -/
theorem shapes_distinct {c : Nat → α} {i j : α}
    (h546 : HasShape c 546 i R546 ∨ HasShape c 546 i I546)
    (h548 : HasShape c 548 j R548 ∨ HasShape c 548 j I548) : i ≠ j := by
  intro hij
  rcases h546 with hR | hI <;> rcases h548 with hS | hJ
  · have ci := (hR 1 (by omega) (by omega)).mpr (by simp [R546])
    have x := (hS 1 (by omega) (by omega)).mp (ci.trans hij)
    simp [R548] at x
  · have ci := (hR 1 (by omega) (by omega)).mpr (by simp [R546])
    have x := (hJ 1 (by omega) (by omega)).mp (ci.trans hij)
    simp [I548] at x
  · have ci := (hI 110 (by omega) (by omega)).mpr (by simp [I546])
    have x := (hS 110 (by omega) (by omega)).mp (ci.trans hij)
    simp [R548] at x
  · have cj := (hJ 219 (by omega) (by omega)).mpr (by simp [I548])
    have x := (hI 219 (by omega) (by omega)).mp (cj.trans hij.symm)
    simp [I546] at x

/-- A proper colouring through 548 cannot contain both cap shapes. -/
theorem not_both_shapes {c : Nat → Fin 6} {i j : Fin 6}
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 548 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (noFour : ∀ f : Nat → Fin 4, ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x+y ≤ 45 ∧
      f x = f y ∧ f y = f (x+y))
    (h546 : HasShape c 546 i R546 ∨ HasShape c 546 i I546)
    (h548 : HasShape c 548 j R548 ∨ HasShape c 548 j I548) : False := by
  have hij := shapes_distinct h546 h548
  have hp : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 225 →
      ¬ (c x = c y ∧ c y = c (x+y)) := by
    intro x y hx hy hxy
    exact proper x y hx hy (by omega)
  exact incompatible h546 h548 (palette_from_noFour hij hp noFour)

end ClassicalSchur.CapInteraction
