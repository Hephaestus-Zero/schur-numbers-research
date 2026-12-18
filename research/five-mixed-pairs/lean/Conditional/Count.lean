/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Transport

/-!
# The palette bound with checked two-colour improvements

At equality every cover must be present at every vertex. We use the
individual offsets of the supplied covers for this test. There is no
need to trust a computed period or to prove the covers minimal.
-/

namespace ClassicalSchur.Row
open ThreeSplit.Cycle

variable {c : Colouring} {D : Census} {i j : Colour} {a b n : Nat}
  {A : List Colour} {B : Form}

structure Estimate where
  left : Colour
  right : Colour
  size : Nat

abbrev Table := List Estimate

def Uses (c : Colouring) (T : Table) :=
  ∀ r ∈ T, Bound c [r.left,r.right] r.size

def refinePair (i j : Colour) (n : Nat) : Table → Nat
  | [] => n
  | r::rs =>
    let rest := refinePair i j n rs
    if r.left == i && r.right == j then min r.size rest else rest

def two (D : Census) (T : Table) (i j : Colour) (n : Nat) : Nat :=
  let a := getStat D i
  let b := getStat D j
  let simple := (a.side.isSome && b.cover.isEmpty) || (b.side.isSome && a.cover.isEmpty)
  refinePair i j (if simple then min 8 n else n) T

def addOne (D : Census) (next : List Colour → Nat) (A : List Colour) : Nat :=
  let n := 1 + (A.map fun i => (getStat D i).cover.length + next (A.erase i)).sum
  if A.all (fun i => (getStat D i).cover.all fun d => n*d % 546 == 0)
    then n else n-1

def maxSize (D : Census) (T : Table) : Nat → List Colour → Nat
  | 0, _ => 1
  | k+1, A =>
    let n := addOne D (maxSize D T k) A
    match A with
    | [i] => (getStat D i).mono
    | [i,j] => two D T i j n
    | _ => n

theorem BoundMin (p : Bound c A a) (q : Bound c A b) : Bound c A (min a b) :=
  fun X cl => Nat.le_min.mpr ⟨p X cl,q X cl⟩

theorem refine_sound {T : Table} (h : Uses c T) (p : Bound c [i,j] n) :
    Bound c [i,j] (refinePair i j n T) := by
  induction T with
  | nil => exact p
  | cons r T ih =>
    have e := h r (by simp)
    have t := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [refinePair,Bool.and_eq_true,beq_iff_eq]
    split
    · rename_i u
      rw [u.1,u.2] at e
      exact BoundMin e t
    · exact t

theorem Ready.clean {d : Stats} (h : Ready c i d) (e : d.cover.isEmpty = true) :
    Clean c i := by
  have eq : d.cover = [] := by simpa using e
  simpa [Clean,eq] using h.cut

theorem two_sound {T : Table} (h : Uses c T) (p : Bound c [i,j] n)
    (u : Ready c i (getStat D i)) (v : Ready c j (getStat D j)) :
    Bound c [i,j] (two D T i j n) := by
  unfold two
  dsimp only
  apply refine_sound h
  split
  · rename_i s
    apply BoundMin _ p
    simp only [Bool.or_eq_true,Bool.and_eq_true] at s
    rcases s with t|t
    · exact (u.sides t.1).pair (v.clean t.2)
    · exact fun X cl => (v.sides t.1).pair (u.clean t.2) X (exchange cl)
  · exact p

theorem addOne_sound {next : List Colour → Nat}
    (ready : ∀ i, Ready c i (getStat D i))
    (ih : ∀ i ∈ A, Bound c (A.erase i) (next (A.erase i))) :
    Bound c A (addOne D next A) := by
  let cost := fun i => (getStat D i).cover.length + next (A.erase i)
  let r := 1 + (A.map cost).sum
  intro X cl
  have rest (i : Colour) : ∀ j ∈ A, j ≠ i → j ∈ A.erase i :=
    fun _ hj ne => (List.mem_erase_of_ne ne).mpr hj
  have count (h : Nat) (hh : h ∈ X) : X.length ≤ r ∧
      (X.length = r → ∀ i ∈ A, cost i ≤ (nbr c X h i).length) := by
    have q := count_cover A (X.erase h) (fun i x => decide (c (gap h x) = i)) cost (by
      intro x hx
      have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a:=h) (e ▸ hx)
      exact ⟨_,cl.edge _ hh _ (List.mem_of_mem_erase hx) ne,decide_eq_true rfl⟩)
      (fun i hi => (covered_degree cl hh (ready i).cut (rest i) (ih _ hi)).1)
    rw [List.length_erase_of_mem hh] at q
    unfold r
    exact ⟨by omega,fun he => q.2 (by omega)⟩
  have le : X.length ≤ r := by
    by_cases h : X = []
    · simp [h]
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
    exact (count _ hx).1
  change X.length ≤ if A.all (fun i => (getStat D i).cover.all fun d => r*d % 546 == 0)
    then r else r-1
  split
  · exact le
  rename_i neg
  by_cases eq : X.length = r
  · exfalso
    apply neg
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro d hd
    apply beq_iff_eq.mpr
    rw [← eq]
    apply card_step cl.nd cl.small
    intro h hh
    exact (covered_degree cl hh (ready i).cut (rest i) (ih _ hi)).2
      ((count _ hh).2 eq i hi) d hd
  · omega

theorem palette_bound {T : Table}
    (ready : ∀ i, Ready c i (getStat D i)) (h : Uses c T)
    (nd : A.Nodup) (len : A.length = n) : Bound c A (maxSize D T n A) := by
  induction n generalizing A with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst A
    exact empty_bound c
  | succ n ih =>
    have step : Bound c A (addOne D (maxSize D T n) A) := by
      apply addOne_sound ready
      intro i hi
      apply ih (nd.erase _)
      rw [List.length_erase_of_mem hi,len]
      omega
    match A with
    | [i] => exact (ready i).mono
    | [i,j] => exact two_sound h step (ready i) (ready j)
    | [] | _::_::_::_ => exact step

theorem rule_out {T : Table} (hD : checked D B = true)
    (ht : ∀ c, Model c B → Uses c T)
    (small : maxSize D T 5 (List.finRange 5) < 546) : Impossible B := by
  intro c m
  have all : Clique c (List.finRange 5) (List.range 546) :=
    ⟨List.nodup_range,fun _ hx => List.mem_range.mp hx,by simp⟩
  have e := palette_bound (m.ready hD) (ht c m) (List.nodup_finRange 5)
    (by simp : (List.finRange 5).length = 5) _ all
  rw [List.length_range] at e
  omega

end ClassicalSchur.Row
