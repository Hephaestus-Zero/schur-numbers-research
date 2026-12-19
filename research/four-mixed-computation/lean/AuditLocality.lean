import Coupled.Cosets

open ClassicalSchur ClassicalSchur.ThreeSplit.Cycle ClassicalSchur.Coupled.Locality
#check coset_limit
#print axioms within
#print axioms single_row
#print axioms dense
#print axioms fill
#print axioms localize
#print axioms grouped
#print axioms coset_limit

theorem example39 (c : Nat → Fin 5) (s : Symmetric c) (blue : Clean c 2)
    (support : ∀ t ∈ ([0,1] : List (Fin 5)), ∀ x y,
      Link c t x y → x % 14 = 0 ∧ y % 14 = 0)
    (red : Bound c [0] 4) (green : Bound c [1] 3) (pair : Bound c [0,1] 13)
    (degree : ∀ X, Clique c [2,0,1] X → ∀ h ∈ X,
      (nbr c X h 0).length ≤ 10 ∧ (nbr c X h 1).length ≤ 12)
    (before : Bound c [2,0,1] 35) :
    Bound c [2,0,1] 34 :=
  coset_limit (g := 14) (by decide) support s blue red green
    (by decide) (by decide) pair degree before

#print axioms example39
