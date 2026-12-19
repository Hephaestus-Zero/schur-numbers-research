/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitDegree

/-!
# An integer walk bound on a cyclic group

Offsets may repeat. In particular, a zero step appends a loop at every
vertex. Upper bounds are certified by splitting the endpoint multiset
into layers of distinct residues and an unrestricted remainder.
-/

namespace ClassicalSchur.Coupled.Lazy
open ThreeSplit.Cycle

def inside (X : List Nat) (h : Nat) (D : List Nat) :=
  (D.filter fun d => X.contains (shift h d)).length

def moves (D : List Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => D.flatMap fun a => (moves D n).map (shift a)

variable {D X E T : List Nat} {L : List (List Nat)} {h n q : Nat}

theorem append (X : List Nat) (h : Nat) (D E : List Nat) :
    inside X h (D ++ E) = inside X h D + inside X h E := by
  simp only [inside,List.filter_append,List.length_append]

theorem head (X : List Nat) (h a : Nat) (D : List Nat) :
    inside X h (a :: D) = (if shift h a ∈ X then 1 else 0) + inside X h D := by
  simp [inside,List.filter_cons]
  split <;> simp_all <;> omega

private theorem join (X : List Nat) (h a : Nat) (E : List Nat) :
    inside X h (E.map (shift a)) = inside X (shift h a) E := by
  have e (x : Nat) : shift h (shift a x) = shift (shift h a) x := by
    unfold shift
    rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  simp only [inside,List.filter_map,List.length_map,Function.comp_def,e]

private theorem first (D : List Nat) (hi : ∀ x ∈ X, q ≤ inside X x E) :
    inside X h D * q ≤ inside X h (D.flatMap fun a => E.map (shift a)) := by
  induction D with
  | nil => simp [inside]
  | cons a D ih =>
    rw [head,List.flatMap_cons,append,join,Nat.add_mul]
    apply Nat.add_le_add _ ih
    split
    next p => simpa using hi _ p
    next => simp

theorem lower (sm : ∀ x ∈ X, x < 546) (hh : h ∈ X)
    (hi : ∀ x ∈ X, q ≤ inside X x D) (n : Nat) : q^n ≤ inside X h (moves D n) := by
  induction n generalizing h with
  | zero =>
    have e : shift h 0 = h := by simp [shift,Nat.mod_eq_of_lt (sm _ hh)]
    simp [moves,inside,e,hh]
  | succ n ih =>
    rw [moves,Nat.pow_succ']
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hi h hh)) (first D (fun _ m => ih m))

def Layer (D : List Nat) := D.Nodup ∧ ∀ d ∈ D, d < 546

instance (D : List Nat) : Decidable (Layer D) := by unfold Layer; infer_instance

theorem layer (p : Layer D) (h : Nat) (X : List Nat) : inside X h D ≤ X.length := by
  let M := D.filter (fun d => X.contains (shift h d))
  have small (d : Nat) (m : d ∈ M) := p.2 d (List.mem_filter.mp m).1
  have nd : M.Nodup := List.filter_sublist.nodup p.1
  have dn : (M.map (shift h)).Nodup := mapND nd _ (by
    intro a ha b hb e
    have u := small _ ha
    have v := small _ hb
    unfold shift at e
    omega)
  have sub : M.map (shift h) ⊆ X := by
    intro z m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mp (List.mem_filter.mp md).2
  change M.length ≤ X.length
  simpa only [List.length_map] using dn.length_le_of_subset sub

theorem upper (p : E.Perm (L.flatten ++ T)) (valid : ∀ D ∈ L, Layer D) (h : Nat) (X : List Nat) :
    inside X h E ≤ L.length * X.length + T.length := by
  have cap : inside X h L.flatten ≤ L.length * X.length := by
    clear p
    induction L with
    | nil => simp [inside]
    | cons D L ih =>
      rw [List.flatten_cons,append,List.length_cons,Nat.succ_mul,Nat.add_comm _ X.length]
      exact Nat.add_le_add (layer (valid D (by simp)) h X) (ih fun B m => valid B (by simp [m]))
  have eq : inside X h E = inside X h (L.flatten ++ T) :=
    (p.filter (fun x => X.contains (shift h x))).length_eq
  rw [eq,append]
  exact Nat.add_le_add cap List.filter_sublist.length_le

theorem bound (sm : ∀ x ∈ X, x < 546) (hh : h ∈ X)
    (hi : ∀ x ∈ X, q ≤ inside X x D) (p : (moves D n).Perm (L.flatten ++ T))
    (valid : ∀ d ∈ L, Layer d) :
    q^n ≤ L.length * X.length + T.length :=
  Nat.le_trans (lower sm hh hi n) (upper p valid h X)

end ClassicalSchur.Coupled.Lazy
