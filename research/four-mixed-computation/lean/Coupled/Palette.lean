/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Growth

/-! # Soundness of the palette recurrence -/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit.Cycle Eight

structure System (c : Colouring) (r : Book) : Prop where
  sym : Symmetric c
  row : ∀ i, Has c i (r i)

variable {c : Colouring} {r : Book} {i j : Colour} {n k : Nat}
  {A B : List Colour} {X : List Nat}

theorem System.tally (p : System c r) (g : List Colour → Nat)
    (ih : ∀ i ∈ A, Bound c (A.erase i) (g (A.erase i))) :
    Bound c A (count r A fun i => (r i).charge A + g (A.erase i)) := by
  let d := fun i => (r i).charge A + g (A.erase i)
  let top := 1 + (A.map d).sum
  have rest (i : Colour) : ∀ j ∈ A, j ≠ i → j ∈ A.erase i :=
    fun _ h ne => (List.mem_erase_of_ne ne).mpr h
  intro X cl
  have cost (h : Nat) (hh : h ∈ X) (i : Colour) (hi : i ∈ A) :
      (nbr c X h i).length ≤ d i :=
    (p.row i).degree _ _ _ _ _ cl hh (rest i) (ih i hi)
  have at_point (h : Nat) (hh : h ∈ X) :
      X.length ≤ top ∧ (X.length = top → ∀ i ∈ A, d i ≤ (nbr c X h i).length) := by
    have b := count_cover A (X.erase h) (fun i x => decide (c (gap h x) = i)) d (by
      intro x hx
      have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
      exact ⟨_,cl.edge h hh x (List.mem_of_mem_erase hx) ne,decide_eq_true rfl⟩)
      (cost h hh)
    rw [List.length_erase_of_mem hh] at b
    unfold top
    exact ⟨by omega,fun e => b.2 (by omega)⟩
  have le : X.length ≤ top := by
    by_cases z : X = []
    · simp [z]
    obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ z
    exact (at_point _ hh).1
  change X.length ≤ if sharp r A d top then top else top-1
  split
  · exact le
  next miss =>
    by_cases eq : X.length = top
    · exfalso
      apply miss
      rw [← eq]
      apply List.all_eq_true.mpr
      intro i hi
      have sat (h : Nat) (hh : h ∈ X) := (at_point _ hh).2 eq i hi
      apply Bool.and_eq_true_iff.mpr
      constructor
      · cases ok : (r i).stiff A
        · rfl
        simp only [Bool.not_true,Bool.false_or]
        exact (p.row i).equality _ _ _ _ cl (rest i) (ih _ hi) ok sat
      · have he := even p.sym cl i
        rw [List.map_congr_left (g := fun _ => d i) (fun h hh =>
          Nat.le_antisymm (cost _ hh _ hi) (sat _ hh)),List.map_const',List.sum_replicate_nat] at he
        have e := Nat.mod_eq_zero_of_dvd he
        rw [Nat.mul_mod] at e
        simp only [Bool.or_eq_true,beq_iff_eq]
        by_cases x : X.length % 2 = 0
        · exact .inl x
        have t : X.length % 2 = 1 := by omega
        rw [t,Nat.one_mul,Nat.mod_mod] at e
        exact .inr e
    omega

theorem System.trimmed (p : System c r) (b : Bound c [i,j] n) :
    Bound c [i,j] (trim r i j n) := by
  intro X cl
  have h := b X cl
  have s₁ : ((r i).silent [i,j] && (r j).silent [i,j]) = true → X.length ≤ 6 := by
    intro silent
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp silent
    exact six p.sym ((p.row i).silent _ _ cl a) ((p.row j).silent _ _ cl b) cl
  have s₂ : (r i).free = true → X.length ≤ (r j).partner :=
    fun fi => (p.row j).partner _ ((p.row i).free fi) X (swap cl)
  have s₃ : (r j).free = true → X.length ≤ (r i).partner :=
    fun fj => (p.row i).partner _ ((p.row j).free fj) X cl
  unfold trim
  dsimp only
  grind

theorem System.cap (p : System c r) (len : A.length = k) :
    Bound c A (capacity r k A) := by
  induction k generalizing A with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero len
    subst A
    exact empty_bound c
  | succ k ih =>
    have b := p.tally (A := A) (capacity r k)
      (fun i hi => ih (by rw [List.length_erase_of_mem hi,len]; omega))
    match A with
    | [] => simp at len
    | [i] => exact (p.row i).mono
    | [i,j] => exact p.trimmed b
    | _::_::_::_ => exact b

theorem System.full (p : System c r) : 546 ≤ capacity r 5 (List.finRange 5) := by
  have b := p.cap (A := List.finRange 5) (k := 5) (by simp) (List.range 546)
    ⟨List.nodup_range,fun _ h => List.mem_range.mp h,fun _ _ _ _ _ => List.mem_finRange _⟩
  simpa only [List.length_range] using b

end ClassicalSchur.Coupled.Growth
