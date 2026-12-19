/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Mass

/-! # A two-translate cover for the small second class -/

namespace ClassicalSchur.Residues
open scoped Classical
noncomputable section

def outside (S Z : Family) : Family := fun x => S x ∧ ¬Z x

def covers (Z : Family) (s : R) (L : List R) :=
  ∀ x, ¬Z x → ¬Z (x+s) → ∃ t ∈ L, shift Z t x

/-- The first finite premise. One list for every nonzero shift.
The lists may repeat a translate. No list is required at zero. -/
def CoverCheck : Prop := ∀ Z : Family, symm Z → sparse Z → evenSite Z →
    54 ≤ size Z → thick Z → ∃ cost : R → Nat,
      (∀ s, s ≠ 0 → ∃ L, covers Z s L ∧ 4*L.length ≤ cost s) ∧
        total cost + 44*size Z < 44*98

variable {A B C S Z : Family}

theorem split_count (S P : Family) :
    size S = size (both S P) + size (outside S P) := by
  unfold size
  rw [← total_add]
  apply congrArg total
  funext x
  by_cases u : S x <;> by_cases v : P x <;> simp [hit,both,outside,u,v]

theorem include_three {n : Nat} (g : Geometry A B C n) (sub : ∀ x, A x → Z x) :
    size A + size (both B Z) + size (both C Z) ≤ size Z := by
  unfold size
  rw [← total_add,← total_add]
  apply total_mono
  intro x
  have := sub x
  have := g.ab x
  have := g.bc x
  have := g.ca x
  unfold both hit
  split <;> split <;> split <;> split <;> grind

private theorem cover_size (L : List R)
    (small : ∀ t, size (both S (shift Z t)) ≤ 4)
    (cover : ∀ x, S x → ∃ t ∈ L, shift Z t x) :
    size S ≤ 4*L.length := by
  induction L generalizing S with
  | nil =>
    have e := size_zero (S:=S) (fun x m => by simpa using cover x m)
    omega
  | cons t l ih =>
    let T := outside S (shift Z t)
    have bound (s : R) : size (both T (shift Z s)) ≤ 4 :=
      Nat.le_trans (size_mono fun _ h => ⟨h.1.1,h.2⟩) (small s)
    have inc (x : R) (m : T x) : ∃ s ∈ l, shift Z s x := by
      obtain ⟨s,h,u⟩ := cover x m.1
      exact ⟨s,(List.mem_cons.mp h).resolve_left (fun e => m.2 (e ▸ u)),u⟩
    have v := ih bound inc
    unfold T at v
    rw [split_count S (shift Z t),List.length_cons]
    have := small t
    omega

theorem double_cover {n : Nat} (g : Geometry A B C n) (inA : inside Z A)
    {cost : R → Nat} (lists : ∀ s, s ≠ 0 → ∃ L, covers Z s L ∧ 4*L.length ≤ cost s) :
    size (outside B Z) * size (outside C Z) ≤ total cost := by
  rw [← incidences]
  apply total_mono
  intro s
  by_cases z : s = 0
  · subst s
    have e := size_zero (S:=both (outside B Z) (shift (outside C Z) 0))
      (fun x h => g.bc x h.1.1 (by simpa using h.2.1))
    omega
  obtain ⟨L,cover,limit⟩ := lists s z
  apply Nat.le_trans _ limit
  apply cover_size (Z:=Z)
  · intro t
    exact g.four _ ((inside.sub fun _ h => h.2).trans (inA.shifted t))
      (inside.sub fun _ h => h.1.1.1)
      ((inside.sub fun _ h => h.1.2.1).trans ((inside.self C).shifted s))
  · exact fun x m => cover x m.1.2 m.2.2

theorem lower_product (g : Geometry A B C) (sub : ∀ x, A x → Z x)
    (b : size B ≤ 44) (c : size C ≤ 44) :
    44*98 ≤ size (outside B Z) * size (outside C Z) + 44*size Z := by
  have u := include_three g sub
  have v := split_count B Z
  have w := split_count C Z
  have := g.covered
  have l : 142 ≤ size Z + size (outside B Z) + size (outside C Z) := by omega
  have k (x y : Nat) (p : x ≤ 44) (q : y ≤ 44) :
      44*x + 44*y ≤ x*y + 44*44 := by
    have z := Nat.mul_le_mul_right (44-y) p
    rw [Nat.mul_sub,Nat.mul_sub] at z
    have le := Nat.mul_le_mul_left x q
    have le' := Nat.mul_le_mul_left 44 q
    rw [Nat.mul_comm x 44] at z le
    omega
  have := k (size (outside B Z)) (size (outside C Z)) (by omega) (by omega)
  omega

theorem small_second (checked : CoverCheck) (g : Geometry A B C)
    (b : size B ≤ 44) (c : size C ≤ 44) : False := by
  obtain ⟨large,inc,sp,th⟩ := g.large_gap b c
  have sub := gap_in g.aa.2.1
  obtain ⟨x,hx,e⟩ := g.has_even (by omega)
  obtain ⟨cost,lists,less⟩ := checked (gap A) (gap_symm A) sp ⟨x,sub _ hx,e⟩
    (Nat.le_trans large (size_mono sub)) th
  have := double_cover g inc lists
  have := lower_product g sub b c
  omega

end
end ClassicalSchur.Residues
