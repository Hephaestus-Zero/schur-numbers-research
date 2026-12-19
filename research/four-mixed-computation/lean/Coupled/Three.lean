/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Score
import Coupled.Centre

/-!
# Bounds for a colour carrying three or four mixed labels

A bipartite link supplies a second type of degree bound. Against a single
exceptional step each of its two parts has size at most three, even when
the usual cover of the link has six vertices.
-/

namespace ClassicalSchur.Coupled.Three
open ThreeSplit.Cycle Growth Score Ten

def main (cost : List Colour → Nat) : Spec :=
  ⟨3,8,false,fun A => if A = [0,1] then 3 else cost A,
    fun _ => false,fun _ => false,fits⟩

def level (a b d : Bool) :=
  if a && b && d then 6 else if a || b || d then 4 else 2

def fee (a b d : Colour) (A : List Colour) :=
  level (A.contains a) (A.contains b) (A.contains d)

def flat (n : Nat) := fun _ : List Colour => n

variable {c : Colouring} {A B : List Colour} {n h : Nat} {D X : List Nat}
    {r : Spec} {f : List Colour → Nat}

theorem spec (p : TwoParts c 0 []) (m : Bound c [1] 3)
    (localBound : ∀ A X h B n, Clique c A X → h ∈ X → (∀ j ∈ A, j ≠ 0 → j ∈ B) →
      Bound c B n → (nbr c X h 0).length ≤ f A + n) : Has c 0 (main f) := by
  constructor
  · exact p.mono
  · intro e; contradiction
  · exact fun _ q => p.pair q
  · intro _ _ _ e; contradiction
  · intro A X h B n cl hh rest bound
    change _ ≤ (if A = [0,1] then 3 else f A) + n
    split
    next e =>
      subst A
      have le : Bound c [1] n := by
        intro X d
        apply bound
        exact ⟨d.nd,d.small,fun u hu v hv ne =>
          rest _ (List.mem_cons_of_mem 0 (d.edge u hu v hv ne))
            (by rw [List.mem_singleton.mp (d.edge u hu v hv ne)]; decide)⟩
      have one := p.degree cl hh le
      have two := p.degree cl hh m
      omega
    next _ => exact localBound A X h B n cl hh rest bound
  · intro _ _ _ _ _ _ _ e _; contradiction

theorem flat_spec (p : TwoParts c 0 []) (m : Bound c [1] 3)
    (cover : Cover c 0 D) (len : D.length ≤ n) : Has c 0 (main (flat n)) := by
  refine spec p m ?_
  intro A X h B k cl hh rest bound
  exact Nat.le_trans (covered_degree cl hh cover rest bound).1 (Nat.add_le_add_right len k)

theorem combine (s : Symmetric c) (p : Has c 0 (main f)) (q : Has c 1 r)
    (clean : ∀ i : Colour, i ≠ 0 → i ≠ 1 → Clean c i)
    (small : capacity (duo (main f) r) 5 (List.finRange 5) < 546) : False := by
  have sys : System c (duo (main f) r) := by
    refine ⟨s,?_⟩
    intro i
    unfold duo
    split
    next e => subst i; exact p
    next e =>
      split
      next u => subst i; exact q
      next u => exact clean_spec (clean i e u)
  exact Nat.not_lt_of_ge sys.full small

theorem eight :
    capacity (duo (main (flat 8)) free) 5 (List.finRange 5) ≤ 534 := by decide +kernel

theorem six :
    capacity (duo (main (flat 6)) centre) 5 (List.finRange 5) ≤ 543 := by decide +kernel

theorem five : ∀ t : Colour, t ≠ 1 →
    capacity (duo (main (flat 5)) (single t)) 5 (List.finRange 5) ≤ 544 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem bounds : ∀ a b d t : Colour, a ≠ 0 → b ≠ 0 → d ≠ 0 → t ≠ 1 →
    capacity (duo (main (fee a b d)) (single t)) 5 (List.finRange 5) ≤ 536 := by
  decide +kernel

theorem only_red (s : Symmetric c) (p : TwoParts c 0 []) (cover : Cover c 0 D)
    (len : D.length ≤ 8) (clean : ∀ i : Colour, i ≠ 0 → Clean c i) : False := by
  have q := clean (1 : Colour) (by decide)
  have m : Bound c [1] 3 := fun X cl => Nat.le_trans (one_bound q X cl) (by decide)
  exact combine s (flat_spec p m cover len) (clean_spec q) (fun i ni _ => clean i ni)
    (Nat.lt_of_le_of_lt eight (by decide))

theorem apart (s : Symmetric c) (p : TwoParts c 0 []) (cover : Cover c 0 D)
    (len : D.length ≤ 6) (q : Pin c 1 182)
    (clean : ∀ i : Colour, i ≠ 0 → i ≠ 1 → Clean c i) : False :=
  combine s (flat_spec p q.mono cover len) (centre_spec s q) clean
    (Nat.lt_of_le_of_lt six (by decide))

theorem narrow {z : Nat} (s : Symmetric c) (p : TwoParts c 0 []) (cover : Cover c 0 D)
    (len : D.length ≤ 5) (q : Pin c 1 z) (nz : z ≠ 182)
    (clean : ∀ i : Colour, i ≠ 0 → i ≠ 1 → Clean c i) : False :=
  combine s (flat_spec p q.mono cover len) (pin_spec s q nz) clean
    (Nat.lt_of_le_of_lt (five _ (Eight.other_ne _ _ _)) (by decide))

end ClassicalSchur.Coupled.Three
