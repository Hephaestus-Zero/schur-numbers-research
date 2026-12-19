import Coupled.Concentrated

open ClassicalSchur ClassicalSchur.ThreeSplit.Cycle ClassicalSchur.Coupled.Lazy
#check Setup.impossible
#print axioms lower
#print axioms upper
#print axioms Seven.certificate
#print axioms Seven.large
#print axioms Setup.three
#print axioms Setup.four_bound
#print axioms Setup.impossible

theorem explicit_walk (X : List Nat) (h : Nat) (mem : h ∈ X) (sm : ∀ x ∈ X, x < 546)
    (near : ∀ x ∈ X, 7 ≤ ([7,539,28,518,49,497,182,364].filter
      (fun d => X.contains ((x+d)%546))).length) : 34 ≤ X.length :=
  Seven.large sm mem near

theorem regular_of_steps : Regular Seven.steps := by
  refine ⟨Nat.le_refl 8,fun _ => ⟨7,?_,?_⟩⟩ <;> decide +kernel

theorem explicit_seven (c : Nat → Fin 5)
    (s : ∀ d, 0 < d ∧ d < 546 → c (546-d) = c d)
    (cover : Cover c 0 [7,539,28,518,49,497,182,364])
    (clean : ∀ i : Fin 5, i ≠ 0 → Clean c i)
    (p₁ : Bound c [0,1] 10) (p₂ : Bound c [0,2] 10)
    (p₃ : Bound c [0,3] 9) (p₄ : Bound c [0,4] 9) : False := by
  apply Setup.impossible (D := Seven.steps) (b := true) (c := c)
  refine ⟨s,regular_of_steps,cover,clean,?_,fun _ => rfl⟩
  intro i m
  have cases : ∀ i : Fin 5, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide +kernel
  rcases cases _ m with rfl|rfl|rfl|rfl
  · exact p₁
  · exact p₂
  · exact p₃
  · exact p₄

theorem explicit_ordinary (c : Nat → Fin 5) (D : List Nat)
    (s : ∀ d, 0 < d ∧ d < 546 → c (546-d) = c d)
    (len : D.length ≤ 8) (test : D.length = 8 → ∃ d ∈ D, d % 91 ≠ 0)
    (cover : Cover c 0 D) (clean : ∀ i : Fin 5, i ≠ 0 → Clean c i)
    (p₁ : Bound c [0,1] 10) (p₂ : Bound c [0,2] 9)
    (p₃ : Bound c [0,3] 9) (p₄ : Bound c [0,4] 9) : False := by
  apply Setup.impossible (D := D) (b := false) (c := c)
  refine ⟨s,⟨len,test⟩,cover,clean,?_,fun e => nomatch e⟩
  intro i m
  have cases : ∀ i : Fin 5, i ≠ 0 → i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide +kernel
  rcases cases _ m with rfl|rfl|rfl|rfl
  · exact p₁
  · exact p₂
  · exact p₃
  · exact p₄

#print axioms explicit_walk
#print axioms explicit_seven
#print axioms explicit_ordinary
