/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Std

/-! Counting on Z/182. We use just the standard Lean library. -/
namespace ClassicalSchur.Residues

abbrev R := Fin 182
abbrev Family := R → Prop

def res (n : Nat) : R := ⟨n % 182, Nat.mod_lt _ (by decide)⟩

theorem plus_comm (x y : R) : x + y = y + x := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.add_comm]

theorem plus_assoc (x y z : R) : (x+y)+z = x+(y+z) := by
  apply Fin.ext
  simp only [Fin.val_add]
  omega

theorem neg_plus (x : R) : -x + x = 0 := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.neg_def, Fin.val_zero]
  omega

theorem plus_neg (x : R) : x + -x = 0 := by rw [plus_comm, neg_plus]

theorem res_val (x : R) : res x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

theorem next (n : Nat) : res (n+1) = res n + 1 := by
  apply Fin.ext
  change (n+1)%182 = (n%182 + 1)%182
  omega

def part (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem part_zero (f : Nat → Nat) : part 0 f = 0 := rfl

theorem part_step (n : Nat) (f : Nat → Nat) :
    part (n+1) f = part n f + f n := by
  simp [part, List.range_succ]

theorem part_add (n : Nat) (f g : Nat → Nat) :
    part n (fun i => f i + g i) = part n f + part n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [part_step, ih]; omega

theorem part_mono {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i ≤ g i) :
    part n f ≤ part n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [part_step, part_step]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem part_eq {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    part n f = part n g :=
  Nat.le_antisymm (part_mono (fun i hi => Nat.le_of_eq (h i hi)))
    (part_mono (fun i hi => Nat.le_of_eq (h i hi).symm))

theorem part_const (n k : Nat) : part n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [part_step, ih, Nat.succ_mul]

theorem part_move (n : Nat) (f : Nat → Nat) :
    part n (fun j => f (j+1)) + f 0 = part n f + f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [part_step, part_step]; omega

theorem part_mul (n k : Nat) (f : Nat → Nat) :
    part n (fun i => f i * k) = part n f * k := by
  induction n with
  | zero => simp [part]
  | succ n ih => rw [part_step, ih, part_step, Nat.add_mul]

theorem part_swap (m n : Nat) (f : Nat → Nat → Nat) :
    part m (fun i => part n (f i)) = part n (fun j => part m (fun i => f i j)) := by
  induction m with
  | zero => simp only [part_zero, part_const, Nat.mul_zero]
  | succ m ih =>
    rw [part_step, ih]
    simp only [part_step, part_add]

def total (f : R → Nat) := part 182 fun i => f (res i)

theorem total_mono {f g : R → Nat} (h : ∀ x, f x ≤ g x) : total f ≤ total g :=
  part_mono (fun _ _ => h _)

theorem total_add (f g : R → Nat) :
    total (fun x => f x + g x) = total f + total g :=
  part_add 182 _ _

theorem total_mul (f : R → Nat) (k : Nat) :
    total (fun x => f x * k) = total f * k := part_mul 182 _ _

theorem total_const (k : Nat) : total (fun _ => k) = 182*k := part_const _ _

theorem total_swap (f : R → R → Nat) :
    total (fun x => total (f x)) = total (fun y => total (fun x => f x y)) :=
  part_swap _ _ (fun i j => f (res i) (res j))

theorem total_step (f : R → Nat) : total (fun x => f (x+1)) = total f := by
  have h := part_move 182 (fun j => f (res j))
  simp only [show res 182 = res 0 by rfl, next] at h
  exact Nat.add_right_cancel h

theorem total_shift (f : R → Nat) (s : R) :
    total (fun x => f (x+s)) = total f := by
  have aux (n : Nat) : total (fun x => f (x+res n)) = total f := by
    induction n with
    | zero => simp [show res 0 = 0 by rfl]
    | succ n ih =>
      rw [next, plus_comm (res n)]
      simp only [← plus_assoc]
      exact (total_step (fun x => f (x + res n))).trans ih
  simpa only [res_val] using aux s.val

open scoped Classical
noncomputable section

def hit (P : Prop) : Nat := if P then 1 else 0
def size (S : Family) := total fun x => hit (S x)
def shift (S : Family) (u : R) : Family := fun x => S (x+u)
def both (S T : Family) : Family := fun x => S x ∧ T x

@[simp] theorem yes {P : Prop} (p : P) : hit P = 1 := by simp [hit, p]
@[simp] theorem no {P : Prop} (p : ¬P) : hit P = 0 := by simp [hit, p]

theorem size_mono {S T : Family} (h : ∀ x, S x → T x) : size S ≤ size T := by
  apply total_mono
  intro x
  by_cases e : S x
  · rw [yes e, yes (h x e)]; decide
  · rw [no e]; exact Nat.zero_le _

theorem size_shift (S : Family) (s : R) : size (shift S s) = size S :=
  total_shift (fun x => hit (S x)) s

theorem size_bound (S : Family) : size S ≤ 182 := by
  have t : size S ≤ total (fun _ => 1) := by
    apply total_mono
    intro x
    unfold hit
    split <;> omega
  rwa [total_const, Nat.mul_one] at t

theorem size_zero {S : Family} (h : ∀ x, ¬S x) : size S = 0 := by
  unfold size
  simp only [no (h _), total_const, Nat.mul_zero]

theorem of_pos {S : Family} (h : 0 < size S) : ∃ x, S x := by
  apply Classical.byContradiction
  intro nn
  have v := size_zero (S:=S) fun x hx => nn ⟨x,hx⟩
  omega

theorem one_point (s : R) : total (fun t => hit (t = s)) = 1 := by
  have h (n : Nat) (hn : n ≤ 182) :
      part n (fun i => hit (res i = s)) = if s.val < n then 1 else 0 := by
    induction n with
    | zero => simp [part]
    | succ n ih =>
      rw [part_step, ih (by omega)]
      have e : res n = s ↔ n = s.val := by
        rw [Fin.ext_iff]
        change n%182 = _ ↔ _
        omega
      rw [e]
      by_cases e' : n = s.val
      · rw [yes e']
        simp [e']
      · rw [no e']
        split <;> split <;> omega
  unfold total
  rw [h _ (Nat.le_refl _), ite_eq_left s.isLt]

theorem shift_twice (S : Family) (u v : R) :
    shift (shift S u) v = shift S (v+u) := by
  funext x
  simp only [shift, plus_assoc]

/-- Count the incidences between X and all translates of A. -/
theorem incidences (X A : Family) :
    total (fun t => size (both X (shift A t))) = size X * size A := by
  unfold size both shift
  rw [total_swap (fun t x => hit (X x ∧ A (x+t)))]
  rw [← total_mul]
  apply congrArg total
  funext x
  by_cases h : X x
  · simp only [h, true_and, yes, Nat.one_mul]
    simp only [plus_comm x]
    exact total_shift (fun t => hit (A t)) x
  · simp [h,hit,total_const]

def points (S : Family) := (List.range 182).filter (fun i => decide (S (res i)))

theorem filter_length (S : Nat → Prop) [DecidablePred S] (n : Nat) :
    ((List.range n).filter (fun i => decide (S i))).length =
    part n (fun i => hit (S i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [part_step, List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : S n <;> simp [h, hit]

theorem points_length (S : Family) : (points S).length = size S := by
  exact filter_length (fun i => S (res i)) 182

theorem attained {α : Type} (f : α → Nat) (z : α) (m : Nat) (h : ∀ x, f x ≤ m) :
    ∃ x, ∀ y, f y ≤ f x := by
  induction m with
  | zero => exact ⟨z, fun y => Nat.le_trans (h y) (Nat.zero_le _)⟩
  | succ m ih =>
    by_cases e : ∃ y, f y = m+1
    · obtain ⟨y, hy⟩ := e
      exact ⟨y, fun w => hy.symm ▸ h w⟩
    · exact ih (fun x => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h x) (fun nx => e ⟨x,nx⟩)))

end
end ClassicalSchur.Residues
