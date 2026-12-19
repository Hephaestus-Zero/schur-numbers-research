/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Seven
import ClassicalSchur.ThreeSplitFrame

/-!
# A single exceptional colour

An eight-element link cover leaves either a single pair bound of ten
or, on the cover of `Seven`, two such bounds. The other pairs with the
exceptional colour have bound nine. We count both signs at once at
the last step, leaving the midpoint aside.
-/

namespace ClassicalSchur.Coupled.Lazy
open ThreeSplit.Cycle
variable {c : Colouring} {i j k : Colour} {A B : List Colour} {h n m : Nat}
    {X D : List Nat} {b : Bool}

theorem local_degree (cl : Clique c A X) (hh : h ∈ X) (cover : Cover c i D)
    (rest : ∀ j ∈ A, j ≠ i → j ∈ B) (bound : Bound c B n) :
    (nbr c X h i).length ≤ n + inside X h D := by
  let T := D.filter (fun d => X.contains (shift h d))
  let p := fun x => decide (gap h x ∈ D)
  have nd := nbr_nd (c := c) (h := h) (i := i) cl.nd
  have keep (x : Nat) (m : x ∈ (nbr c X h i).filter p) : gap h x ∈ T := by
    obtain ⟨mx,hit⟩ := List.mem_filter.mp m
    have sub := ((mem_nbr cl.nd).mp mx).1
    exact List.mem_filter.mpr ⟨of_decide_eq_true hit,List.contains_iff_mem.mpr
      (by rw [shift_gap (cl.small _ hh) (cl.small _ sub)]; exact sub)⟩
  have left := (quota (D := T) cl hh ((List.filter_sublist (p := p)).nodup nd)
    (fun {_} hx => ((mem_nbr cl.nd).mp (List.mem_filter.mp hx).1).1) keep).1
  have right := bound _ (omit_colour cl hh (List.filter_sublist.nodup nd)
    (show (nbr c X h i).filter (fun x => !(p x)) ⊆ nbr c X h i from List.filter_sublist.subset)
    rest (by
      intro x hx y hy e
      rcases cover _ _ e with a|a
      · have := (List.mem_filter.mp hx).2
        simp [p,a] at this
      · have := (List.mem_filter.mp hy).2
        simp [p,a] at this))
  change (nbr c X h i).length ≤ n + T.length
  rw [splitLength (nbr c X h i) p]
  omega

theorem tally {L : List (Colour × Nat)} (cl : Clique c A X) (hh : h ∈ X)
    (mem : ∀ i ∈ A, ∃ p ∈ L, p.1 = i)
    (cost : ∀ p ∈ L, (nbr c X h p.1).length ≤ p.2) :
    X.length ≤ 1 + (L.map Prod.snd).sum := by
  have u := (count_cover L (X.erase h)
    (fun p x => decide (c (gap h x) = p.1)) Prod.snd (by
      intro x hx
      have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
      obtain ⟨p,hp,eq⟩ := mem _ (cl.edge _ hh _ (List.mem_of_mem_erase hx) ne)
      exact ⟨p,hp,decide_eq_true eq.symm⟩) cost).1
  rw [List.length_erase_of_mem hh] at u
  omega

private def ramsey : Nat → Nat
  | 0 => 1
  | n+1 => 1 + (n+1) * ramsey n

private theorem plain (all : ∀ a ∈ A, Clean c a) (len : A.length = n) : Bound c A (ramsey n) := by
  induction n generalizing A with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero len]
    exact empty_bound _
  | succ n ih =>
    intro X cl
    by_cases empty : X = []
    · simp [empty]
    obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ empty
    have cost (i : Colour) (m : i ∈ A) : (nbr c X h i).length ≤ ramsey n := by
      have lim : Bound c (A.erase i) (ramsey n) :=
        ih (fun j t => all _ (List.mem_of_mem_erase t)) (by rw [List.length_erase_of_mem m,len]; omega)
      exact Nat.le_trans (covered_degree cl hh (all _ m)
        (fun _ u e => (List.mem_erase_of_ne e).mpr u) lim).1 (by simp)
    have h' := (count_cover A (X.erase h) (fun j x => decide (c (gap h x) = j))
      (fun _ => ramsey n) (by
        intro x hx
        have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
        exact ⟨_,cl.edge _ hh _ (List.mem_of_mem_erase hx) ne,decide_eq_true rfl⟩) cost).1
    rw [List.length_erase_of_mem hh,List.map_const',List.sum_replicate_nat,len] at h'
    rw [ramsey]
    omega

structure Regular (D : List Nat) : Prop where
  len : D.length ≤ 8
  witness : D.length = 8 → ∃ d ∈ D, d % 91 ≠ 0

def Special (n : Nat) := n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 118 ∨ n = 120

theorem Regular.miss (ok : Regular D) (cl : Clique c A X) (size : Special X.length) :
    ∃ h ∈ X, inside X h D ≤ 7 := by
  apply Classical.byContradiction
  intro no
  have sat (h : Nat) (hh : h ∈ X) : 8 ≤ inside X h D := by
    have bad : ¬ inside X h D ≤ 7 := fun a => no ⟨h,hh,a⟩
    omega
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X (by
    intro e; rw [e] at size; simp [Special] at size)
  have len : D.length = 8 :=
    Nat.le_antisymm ok.len (Nat.le_trans (sat h hh) List.filter_sublist.length_le)
  obtain ⟨d,m,hnd⟩ := ok.witness len
  have closed (x : Nat) (hx : x ∈ X) : shift x d ∈ X := by
    let p := fun a => X.contains (shift x a)
    have e : D.filter p = D := List.Sublist.eq_of_length_le List.filter_sublist
      (by rw [len]; exact sat x hx)
    exact List.contains_iff_mem.mp (List.mem_filter.mp (show d ∈ D.filter p by rw [e]; exact m)).2
  have per := card_step cl.nd cl.small closed
  rcases size with r|r|r|r|r <;> rw [r] at per <;> omega


def pair (b : Bool) (i : Colour) := if i = 1 ∨ (b = true ∧ i = 2) then 10 else 9

def triple (b : Bool) (i j : Colour) := 13 + pair b i + pair b j - (if b then 1 else 0)

def raw (b : Bool) (i j k : Colour) := 25 + triple b i j + triple b i k + triple b j k

def four (b : Bool) (i j k : Colour) :=
  let n := raw b i j k
  if n = 118 ∨ n = 120 then n-1 else n

structure Setup (c : Colouring) (D : List Nat) (b : Bool) : Prop where
  sym : Symmetric c
  reg : Regular D
  cover : Cover c 0 D
  clean : ∀ i, i ≠ 0 → Clean c i
  pairs : ∀ i, i ≠ 0 → Bound c [0,i] (pair b i)
  steps : b = true → D = Seven.steps

private theorem other (cl : Clique c A X) (hh : h ∈ X) (clean : Clean c i)
    (bound : Bound c B n) (rest : ∀ j ∈ A, j ≠ i → j ∈ B) :
    (nbr c X h i).length ≤ n := by
  simpa using (covered_degree cl hh clean rest bound).1

theorem Setup.three (p : Setup c D b) (hi : i ≠ 0) (hj : j ≠ 0) :
    Bound c [0,i,j] (triple b i j) := by
  intro X cl
  have le (h : Nat) (hh : h ∈ X) :
      X.length ≤ 6 + inside X h D + pair b j + pair b i := by
    have free : Bound c [i,j] 5 := plain (fun a m => p.clean a (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m; grind)) (n := 2) rfl
    have red := local_degree cl hh p.cover (fun a m e => (List.mem_cons.mp m).resolve_left e) free
    have one := other cl hh (p.clean _ hi) (p.pairs _ hj) (by simp)
    have two := other cl hh (p.clean _ hj) (p.pairs _ hi) (by simp)
    have u := tally (L := [(0,5 + inside X h D),(i,pair b j),(j,pair b i)]) cl hh
      (by simp) (by
        intro t m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact red
        · exact one
        · exact two)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at u
    omega
  have caps : 9 ≤ pair b i ∧ pair b i ≤ 10 ∧ 9 ≤ pair b j ∧ pair b j ≤ 10 := by
    unfold pair
    split <;> split <;> decide
  by_cases empty : X = []
  · simp [empty]
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ empty
  have lt : inside X u D ≤ 8 := Nat.le_trans List.filter_sublist.length_le p.reg.len
  have first : X.length ≤ 13 + pair b i + pair b j := by
    have := le _ hu
    by_cases ok : X.length ≤ 13 + pair b i + pair b j
    · exact ok
    have size : Special X.length := by unfold Special; omega
    obtain ⟨v,hv,small⟩ := p.reg.miss cl size
    have := le _ hv
    omega
  unfold triple
  cases b
  · simp only [Bool.false_eq_true,ite_false,Nat.sub_zero]
    exact first
  by_cases goal : X.length ≤ 13 + pair true i + pair true j - 1
  · exact goal
  have e := p.steps rfl
  have large : 34 ≤ X.length := Seven.large cl.small hu (by
    intro t ht
    have a := le _ ht
    rw [← e]
    omega)
  omega

theorem Setup.four_bound (p : Setup c D b) (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0) :
    Bound c [0,i,j,k] (four b i j k) := by
  intro X cl
  have le (h : Nat) (hh : h ∈ X) :
      X.length + 8 ≤ raw b i j k + inside X h D := by
    have free : Bound c [i,j,k] 16 := plain (fun a m => p.clean a (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m; grind)) (n := 3) rfl
    have red := local_degree cl hh p.cover (fun a m e => (List.mem_cons.mp m).resolve_left e) free
    have a := other cl hh (p.clean _ hi) (p.three hj hk) (by simp)
    have d := other cl hh (p.clean _ hj) (p.three hi hk) (by simp)
    have e := other cl hh (p.clean _ hk) (p.three hi hj) (by simp)
    have u := tally (L := [(0,16 + inside X h D),(i,triple b j k),(j,triple b i k),
      (k,triple b i j)]) cl hh (by simp) (by
        intro t m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl|rfl
        · exact red
        · exact a
        · exact d
        · exact e)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at u
    unfold raw
    omega
  by_cases empty : X = []
  · simp [empty]
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ empty
  have lt : inside X u D ≤ 8 := Nat.le_trans List.filter_sublist.length_le p.reg.len
  have a := le u hu
  change X.length ≤ (if raw b i j k = 118 ∨ raw b i j k = 120 then raw b i j k - 1 else raw b i j k)
  split
  next h =>
    by_cases ok : X.length < raw b i j k
    · omega
    have size : Special X.length := by unfold Special; omega
    obtain ⟨v,hv,small⟩ := p.reg.miss cl size
    have := le _ hv
    omega
  next => omega


def half (c : Colouring) (i : Colour) :=
  (List.range' 1 272).filter (fun x => decide (c x = i))

theorem half_bound (s : Symmetric c) (u : (nbr c (List.range 546) 0 i).length ≤ n) :
    (half c i).length ≤ n / 2 := by
  let L := half c i
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  have info (x : Nat) (m : x ∈ L) : 1 ≤ x ∧ x ≤ 272 ∧ c x = i := by
    obtain ⟨r,e⟩ := List.mem_filter.mp m
    obtain ⟨y,hy,rfl⟩ := List.mem_range'.mp r
    exact ⟨by omega,by omega,of_decide_eq_true e⟩
  have dn : (L ++ L.map opposite).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nd,mapND nd _ ?_,?_⟩
    · intro a ha b hb eq
      have := info _ ha
      have := info _ hb
      unfold opposite at eq
      omega
    · intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
      have := info _ ha
      have := info _ hx
      unfold opposite
      omega
  have sub : L ++ L.map opposite ⊆ nbr c (List.range 546) 0 i := by
    intro a m
    have el (x : Nat) (p : pos x) (e : c x = i) : x ∈ nbr c (List.range 546) 0 i := by
      refine (mem_nbr List.nodup_range).mpr ⟨List.mem_range.mpr p.2, Nat.ne_of_lt p.1,?_⟩
      rwa [show gap 0 x = x by unfold gap pos at *; omega]
    rcases List.mem_append.mp m with m|m
    · have a := info _ m
      exact el _ (by unfold pos; omega) a.2.2
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    have a := info _ hx
    have px : pos x := by unfold pos; omega
    exact el _ px.opp ((s _ px).trans a.2.2)
  have le := Nat.le_trans (dn.length_le_of_subset sub) u
  rw [List.length_append,List.length_map] at le
  change L.length ≤ n / 2
  omega

theorem full_count (c : Colouring) :
    272 ≤ (half c 0).length + (half c 1).length + (half c 2).length +
      (half c 3).length + (half c 4).length := by
  let L : List Colour := [0,1,2,3,4]
  have v : ∀ j : Colour, j ∈ L := by decide +kernel
  have a := (count_cover L (List.range' 1 272) (fun j x => decide (c x = j))
    (fun j => (half c j).length) (fun x _ => ⟨_,v (c x),decide_eq_true rfl⟩)
    (fun _ _ => Nat.le_refl _)).1
  simp only [L,List.length_range',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at a
  omega

theorem Setup.impossible (p : Setup c D b) : False := by
  have cl : Clique c [0,1,2,3,4] (List.range 546) :=
    ⟨List.nodup_range,fun _ m => List.mem_range.mp m, fun _ _ _ _ _ =>
      (by decide +kernel : ∀ i : Colour, i ∈ [0,1,2,3,4]) _⟩
  have hh : 0 ∈ List.range 546 := List.mem_range.mpr (by decide)
  have clean : Bound c [1,2,3,4] 65 :=
    plain (fun i m => p.clean _ ((by decide +kernel :
      ∀ v ∈ ([1,2,3,4] : List Colour), v ≠ 0) _ m)) (n := 4) rfl
  have top := (covered_degree cl hh p.cover
    (fun _ m e => (List.mem_cons.mp m).resolve_left e) clean).1
  have h₀ := half_bound p.sym (Nat.le_trans top (Nat.add_le_add p.reg.len (Nat.le_refl 65)))
  have h₁ := half_bound p.sym (other cl hh (p.clean 1 (by decide))
    (p.four_bound (i := 2) (j := 3) (k := 4) (by decide) (by decide) (by decide)) (by decide +kernel))
  have h₂ := half_bound p.sym (other cl hh (p.clean 2 (by decide))
    (p.four_bound (i := 1) (j := 3) (k := 4) (by decide) (by decide) (by decide)) (by decide +kernel))
  have h₃ := half_bound p.sym (other cl hh (p.clean 3 (by decide))
    (p.four_bound (i := 1) (j := 2) (k := 4) (by decide) (by decide) (by decide)) (by decide +kernel))
  have h₄ := half_bound p.sym (other cl hh (p.clean 4 (by decide))
    (p.four_bound (i := 1) (j := 2) (k := 3) (by decide) (by decide) (by decide)) (by decide +kernel))
  have t : 73 / 2 + four b 2 3 4 / 2 + four b 1 3 4 / 2 + four b 1 2 4 / 2 +
      four b 1 2 3 / 2 < 272 := by cases b <;> decide +kernel
  have v := full_count c
  omega

end ClassicalSchur.Coupled.Lazy
