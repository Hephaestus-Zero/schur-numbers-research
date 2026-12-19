/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.TenModel
import Coupled.Agreement

/-!
# Add the contributions of two colours separately

There are three clean colours, numbered 2 to 4. Expand the clique
recurrence only while both exceptional colours remain. Stop at the
first deletion of an exceptional colour and use the exact smaller
palette bound, including parity and periods, at each leaf.
-/

namespace ClassicalSchur.Coupled.Score
open ThreeSplit.Cycle Growth

def duo (r s : Spec) (i : Colour) := if i = 0 then r else if i = 1 then s else free
def solo (i : Colour) (r : Spec) (k : Colour) := if k = i then r else free

def term (i : Colour) (r : Spec) (L : List Colour) :=
  r.charge (0::1::L) + capacity (solo i r) (L.length + 1) (i::L)

def score (i : Colour) (r : Spec) :=
  term i r [2,3,4] +
  (term i r [2,3] + term i r [2,4] + term i r [3,4]) +
  2 * (term i r [2] + term i r [3] + term i r [4]) + 6 * term i r []

theorem loose (r : Book) (k : Nat) (A : List Colour) (h : 2 ≤ A.length) :
    capacity r (k+1) A ≤
      1 + (A.map (fun i => (r i).charge A + capacity r k (A.erase i))).sum := by
  have c (L : List Colour) (d : Colour → Nat) : count r L d ≤ 1 + (L.map d).sum := by
    unfold count
    dsimp only
    split <;> omega
  have t (i j : Colour) (n : Nat) : trim r i j n ≤ n := by
    unfold trim
    dsimp only
    grind
  match A with
  | [] | [_] => simp at h
  | [i,j] => exact Nat.le_trans (t i j _) (c _ _)
  | _::_::_::_ => exact c _ _


def level (r s : Spec) (L : List Colour) := capacity (duo r s) (L.length+2) (0::1::L)

theorem step (r s : Spec) (L : List Colour) (h0 : 0 ∉ L) (h1 : 1 ∉ L) :
    level r s L ≤ 1 + term 0 r L + term 1 s L +
      (L.map fun i => level r s (L.erase i)).sum := by
  let f := duo r s
  let A : List Colour := 0::1::L
  let k := L.length + 1
  have a : capacity f k (0::L) = capacity (solo 0 r) k (0::L) := by
    apply capacity_eq
    intro i m
    rcases List.mem_cons.mp m with e|e
    · subst i; rfl
    have ne : i ≠ 1 := fun h => h1 (h ▸ e)
    simp [f,duo,solo,ne]
  have b : capacity f k (1::L) = capacity (solo 1 s) k (1::L) := by
    apply capacity_eq
    intro i m
    rcases List.mem_cons.mp m with e|e
    · subst i; rfl
    have ne : i ≠ 0 := fun h => h0 (h ▸ e)
    simp [f,duo,solo,ne]
  let d := fun i => (f i).charge A + capacity f k (A.erase i)
  have reduced : L.map d = L.map (fun i => level r s (L.erase i)) := by
    apply List.map_congr_left
    intro i m
    have n0 : i ≠ 0 := fun h => h0 (h ▸ m)
    have n1 : i ≠ 1 := fun h => h1 (h ▸ m)
    have clear : f i = free := by simp [f,duo,n0,n1]
    have len : (L.erase i).length + 2 = k := by
      rw [List.length_erase_of_mem m]
      have : L.length ≠ 0 := fun h => by rw [List.eq_nil_of_length_eq_zero h] at m; simp at m
      unfold k; omega
    unfold d level
    rw [clear,len,show A.erase i = 0::1::L.erase i by
      simp [A,Ne.symm n0,Ne.symm n1]]
    exact Nat.zero_add _
  have ht : level r s L ≤ 1 + (d 0 + (d 1 + (L.map d).sum)) := by
    have e := loose f k A (by simp [A])
    change level r s L ≤ 1 + (A.map d).sum at e
    simpa only [A,List.map_cons,List.sum_cons] using e
  have e : d 0 = r.charge A + capacity (solo 1 s) k (1::L) := by rw [← b]; rfl
  have g : d 1 = s.charge A + capacity (solo 0 r) k (0::L) := by rw [← a]; rfl
  rw [reduced,e,g] at ht
  change _ ≤ 1 + (r.charge A + capacity (solo 0 r) k (0::L)) +
    (s.charge A + capacity (solo 1 s) k (1::L)) + _
  omega

theorem split (r s : Spec) :
    capacity (duo r s) 5 (List.finRange 5) ≤ 16 + score 0 r + score 1 s := by
  have a := step r s [] (by decide) (by decide)
  have b := step r s [2] (by decide) (by decide)
  have c := step r s [3] (by decide) (by decide)
  have d := step r s [4] (by decide) (by decide)
  have e := step r s [2,3] (by decide) (by decide)
  have f := step r s [2,4] (by decide) (by decide)
  have g := step r s [3,4] (by decide) (by decide)
  have h := step r s [2,3,4] (by decide) (by decide)
  simp [List.erase_cons] at a b c d e f g h
  change level r s [2,3,4] ≤ _
  unfold score
  omega

end ClassicalSchur.Coupled.Score
