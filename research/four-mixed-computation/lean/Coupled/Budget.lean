/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Pair

/-!
# Summing over subpalettes

If a colour is removed from a palette of size k in all possible ways,
each marked colour survives k-1 times and each ordered pair of distinct
colours survives k-2 times. Use these multiplicities before applying the
degree bound at the next level.
-/

namespace ClassicalSchur.Coupled
open ThreeSplit.Cycle

variable {c : Colouring} {p : Plan} {A B : List Colour}
  {i j : Colour} {n a b e : Nat}

def total (A : List Colour) (f : Colour → Nat) := (A.map f).sum

theorem total.congr {f g : Colour → Nat} (h : ∀ x ∈ A, f x = g x) :
    total A f = total A g := by
  unfold total
  rw [List.map_congr_left h]

theorem total.fixed (A : List Colour) (a : Nat) :
    total A (fun _ => a) = A.length * a := by
  simp [total,List.map_const',List.sum_replicate_nat]

theorem total.add (A : List Colour) (f g : Colour → Nat) :
    total A (fun i => f i + g i) = total A f + total A g := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

theorem total.mul (A : List Colour) (a : Nat) (f : Colour → Nat) :
    total A (fun i => a * f i) = a * total A f := by
  induction A with
  | nil => simp [total]
  | cons x A ih =>
    simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *
    rw [ih]

theorem total.exchange (A B : List Colour) (f : Colour → Colour → Nat) :
    total A (fun i => total B (f i)) =
    total B (fun j => total A (fun i => f i j)) := by
  induction A with
  | nil =>
    change 0 = total B (fun _ => 0)
    rw [total.fixed,Nat.mul_zero]
  | cons a A ih =>
    change total B (f a) + total A (fun i => total B (f i)) =
      total B (fun j => f a j + total A (fun i => f i j))
    rw [total.add,ih]

theorem total.remove (mem : i ∈ A) (f : Colour → Nat) :
    total A f = f i + total (A.erase i) f :=
  ((List.perm_cons_erase mem).map f).sum_nat

private theorem restrict (nd : A.Nodup) (mem : i ∈ A) (f : Colour → Nat) :
    total (A.erase i) f = total A (fun j => if i = j then 0 else f j) := by
  rw [total.remove mem,ite_eq_left rfl,Nat.zero_add]
  apply total.congr
  intro j hj
  have ne : i ≠ j := fun e => nd.not_mem_erase (a := i) (e ▸ hj)
  exact (ite_eq_right ne).symm

theorem repeat_marks (nd : A.Nodup) (p : Plan) :
    total A (fun i => p.marks (A.erase i)) = (A.length-1)*p.marks A := by
  change total A (fun i => total (A.erase i) p.fee) = (A.length-1)*total A p.fee
  rw [total.congr (g := fun i => total A (fun j => if i = j then 0 else p.fee j))
    (fun i hi => restrict nd hi _),total.exchange,← total.mul]
  apply total.congr
  intro j hj
  rw [total.remove hj,ite_eq_left rfl,Nat.zero_add]
  rw [total.congr (g := fun _ => p.fee j) (by
    intro i hi
    have ne : i ≠ j := fun e => nd.not_mem_erase (a := j) (e ▸ hi)
    exact ite_eq_right ne)]
  rw [total.fixed,List.length_erase_of_mem hj]

private theorem hits (nd : A.Nodup) (p : Plan) (mem : j ∈ A) :
    total A (fun i => if i = j then 0 else p.on (A.erase i) j) =
      (A.length-2)*p.on A j := by
  by_cases live : p.dest j ≠ j ∧ p.dest j ∈ A
  · have h := (List.mem_erase_of_ne live.1).mpr live.2
    rw [total.remove mem,ite_eq_left rfl,Nat.zero_add,total.remove h,ite_eq_right live.1]
    have e : p.on (A.erase (p.dest j)) j = 0 := by
      simp [Plan.on,nd.not_mem_erase]
    rw [e,Nat.zero_add,total.congr (g := fun _ => p.on A j) (by
      intro i hi
      have k := List.mem_of_mem_erase hi
      have n₁ : i ≠ j := fun eq => nd.not_mem_erase (a := j) (eq ▸ k)
      have n₂ : p.dest j ≠ i := fun eq => (nd.erase j).not_mem_erase (a := p.dest j) (eq.symm ▸ hi)
      rw [ite_eq_right n₁]
      simp [Plan.on,List.mem_erase_of_ne n₂])]
    rw [total.fixed,List.length_erase_of_mem h,List.length_erase_of_mem mem]
    rfl
  · have z (B : List Colour) (sub : B ⊆ A) : p.on B j = 0 := by
      have miss : ¬ (p.dest j ≠ j ∧ p.dest j ∈ B) := fun e => live ⟨e.1,sub e.2⟩
      simp [Plan.on,miss]
    rw [z A (List.Subset.refl _),Nat.mul_zero]
    rw [total.congr (g := fun _ => 0) (by
      intro i _
      simp [z (A.erase i) List.erase_sublist.subset]),total.fixed,Nat.mul_zero]

theorem repeat_arrows (nd : A.Nodup) (p : Plan) :
    total A (fun i => p.arrows (A.erase i)) = (A.length-2)*p.arrows A := by
  change total A (fun i => total (A.erase i) (p.on (A.erase i))) =
    (A.length-2)*total A (p.on A)
  rw [total.congr (g := fun i => total A (fun j => if i = j then 0 else p.on (A.erase i) j))
    (fun i hi => restrict nd hi _),total.exchange,← total.mul]
  exact total.congr (fun _ h => hits nd p h)

def Limit (c : Colouring) (p : Plan) (n a b e : Nat) :=
  ∀ A : List Colour, A.Nodup → A.length = n →
    Bound c A (a + b*p.marks A + e*p.arrows A)

theorem Valid.raise (v : Valid c p) (ih : Limit c p n a b e) :
    Limit c p (n+1) (1+(n+1)*a) (1+b*n) (1+e*(n-1)) := by
  intro A nd len X cl
  let cost (i : Colour) := p.fee i + p.on A i +
    (a + b*p.marks (A.erase i) + e*p.arrows (A.erase i))
  have est : X.length ≤ 1 + total A cost := by
    by_cases emp : X = []
    · simp [emp]
    obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ emp
    have top := count_cover A (X.erase h) (fun i x => decide (c (gap h x) = i)) cost
      (by
        intro x hx
        have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
        exact ⟨_,cl.edge _ hh _ (List.mem_of_mem_erase hx) ne,decide_eq_true rfl⟩)
      (by
        intro i hi
        have bound := ih (A.erase i) (nd.erase i)
          (by rw [List.length_erase_of_mem hi,len]; omega)
        exact v.degree cl hh (fun _ hj ne => (List.mem_erase_of_ne ne).mpr hj) bound)
    have le : (X.erase h).length ≤ total A cost := top.1
    rw [List.length_erase_of_mem hh] at le
    omega
  refine Nat.le_trans est (Nat.le_of_eq ?_)
  unfold cost
  rw [total.add, total.add, total.add, total.add, total.fixed, total.mul, total.mul,
    repeat_marks nd, repeat_arrows nd,len]
  change 1 + (p.marks A + p.arrows A + _) = _
  simp only [Nat.sub_zero,Nat.succ_sub_succ_eq_sub,Nat.add_mul,
    Nat.one_mul,Nat.mul_assoc]
  omega

theorem Valid.five (v : Valid c p) : Limit c p 5 386 17 28 := by
  have two : Limit c p 2 6 0 3 := by
    intro A _ h
    match A with
    | [i,j] => simpa using v.pair i j
    | [] | [_] | _::_::_::_ => simp at h
  exact v.raise (v.raise (v.raise two))

theorem Valid.total (v : Valid c p) :
    546 ≤ 386 + 17*p.marks (List.finRange 5) + 28*p.arrows (List.finRange 5) := by
  have all := v.five (List.finRange 5) (List.nodup_finRange _) (by simp)
    (List.range 546) ⟨List.nodup_range,fun _ h => List.mem_range.mp h,
      fun _ _ _ _ _ => List.mem_finRange _⟩
  simpa only [List.length_range] using all

end ClassicalSchur.Coupled
