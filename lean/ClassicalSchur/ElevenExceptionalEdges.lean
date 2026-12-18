/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Ring

/-!
# Exceptional edges on eleven sites

The two good colours are simple triangle-free graphs of maximum degree four.
They are edge-disjoint, and a path taking the first colour then the second
is determined by its ordered endpoints. All other edges are exceptional.

Source: the December 17, 2026 early-witness audit, “At least 22 exceptional
edges on eleven sites” and “Weighted pivots for thirteen and fourteen sites”.
-/

namespace ClassicalSchur.ElevenExceptionalEdges

open Finset

variable {V : Type*}

/-- A simple graph specified by finite neighbour sets. -/
structure Graph (V : Type*) where
  nbr : V → Finset V
  symm : ∀ {x y}, y ∈ nbr x ↔ x ∈ nbr y
  loopless : ∀ x, x ∉ nbr x

def Graph.deg (G : Graph V) (x : V) := #(G.nbr x)

def Graph.deficit (G : Graph V) (x : V) := 4 - G.deg x

/-- Local conditions on a single good colour. -/
structure Good (G : Graph V) : Prop where
  cap : ∀ x, G.deg x ≤ 4
  triangle : ∀ {x y}, y ∈ G.nbr x → Disjoint (G.nbr x) (G.nbr y)

/-- The mixed path condition quantifies over the two possible middle sites. -/
structure Rules (C D : Graph V) : Prop where
  left : Good C
  right : Good D
  separate : ∀ x, Disjoint (C.nbr x) (D.nbr x)
  mixed : ∀ {x y z w}, y ∈ C.nbr x → z ∈ C.nbr x → w ∈ D.nbr y → w ∈ D.nbr z → y = z

variable {C D : Graph V}

theorem Rules.swap (g : Rules C D) : Rules D C where
  left := g.right
  right := g.left
  separate x := (g.separate x).symm
  mixed hy hz hw hv := g.mixed (C.symm.mp hw) (C.symm.mp hv) (D.symm.mp hy) (D.symm.mp hz)

variable [Fintype V] [DecidableEq V]

/-- Pairs of distinct sites joined by neither good colour. -/
def exceptional (C D : Graph V) : Graph V where
  nbr x := univ.erase x \ (C.nbr x ∪ D.nbr x)
  symm := by
    intro x y
    simp only [mem_sdiff, mem_erase, mem_univ, and_true, mem_union]
    rw [C.symm (x := x), D.symm (x := x), ne_comm]
  loopless x := by simp

private theorem transpose (G : Graph V) (f : V → V → ℕ) :
    ∑ x, ∑ y ∈ G.nbr x, f x y = ∑ x, ∑ y ∈ G.nbr x, f y x := by
  have expand (x : V) (g : V → ℕ) :
      ∑ y ∈ G.nbr x, g y = ∑ y, if y ∈ G.nbr x then g y else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [expand]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp only [G.symm (x := y)]

private theorem weighted (G : Graph V) (f : V → ℕ) :
    ∑ x, ∑ y ∈ G.nbr x, f y = ∑ x, G.deg x * f x := by
  rw [transpose G (fun _ y => f y)]
  simp [Graph.deg]

private theorem twice (G : Graph V) : ∃ k, ∑ x, G.deg x = 2 * k := by
  let e := Fintype.equivFin V
  let f := fun x y => if e x < e y then 1 else 0
  refine ⟨∑ x, ∑ y ∈ G.nbr x, f x y, ?_⟩
  rw [two_mul]
  conv_rhs => lhs; rw [transpose G f]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  conv_lhs => unfold Graph.deg; rw [card_eq_sum_ones]
  refine sum_congr rfl fun y hy => ?_
  have hne : e x ≠ e y := fun h => G.loopless y (e.injective h ▸ hy)
  rcases lt_or_gt_of_ne hne with h | h <;> simp [f, h, h.not_gt]

omit [Fintype V] in
private theorem missed (g : Rules C D) (x : V) (hr : C.deg x = 3) :
    ∃ y ∈ C.nbr x, y ∉ (C.nbr x).biUnion D.nbr := by
  obtain ⟨a, b, c, hab, hac, hbc, h⟩ := card_eq_three.mp hr
  have ha : a ∈ C.nbr x := by simp [h]
  have hb : b ∈ C.nbr x := by simp [h]
  have hc : c ∈ C.nbr x := by simp [h]
  have ab : a ∈ D.nbr b ↔ b ∈ D.nbr a := D.symm
  have ac : a ∈ D.nbr c ↔ c ∈ D.nbr a := D.symm
  have bc : b ∈ D.nbr c ↔ c ∈ D.nbr b := D.symm
  have hu := @g.mixed x b c a hb hc
  have hv := @g.mixed x a c b ha hc
  have hw := @g.mixed x a b c ha hb
  have miss (y : V) (hy : y ∈ C.nbr x) :
      y ∉ D.nbr a → y ∉ D.nbr b → y ∉ D.nbr c →
      ∃ z ∈ C.nbr x, z ∉ (C.nbr x).biUnion D.nbr := by
    intro h₁ h₂ h₃
    exact ⟨y, hy, by simp [h, h₁, h₂, h₃]⟩
  by_cases h₁ : a ∈ D.nbr b
  · apply miss c hc <;> grind [Graph.loopless]
  by_cases h₂ : a ∈ D.nbr c
  · apply miss b hb <;> grind [Graph.loopless]
  exact miss a ha (D.loopless a) h₁ h₂

private theorem walks (g : Rules C D) (n : Fintype.card V = 11) (x : V) :
    (∑ y ∈ C.nbr x, D.deg y) + C.deficit x ≤ 10 := by
  have small : (∑ y ∈ C.nbr x, D.deg y) ≤ C.deg x * 4 := by
    simpa [Graph.deg] using
      (sum_le_sum (s := C.nbr x) fun y _ => g.right.cap y)
  have cap := g.left.cap x
  unfold Graph.deficit
  by_cases low : C.deg x ≤ 2
  · omega
  let U := (C.nbr x).biUnion D.nbr
  have hx : x ∉ U := by
    intro hx
    obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hx
    exact disjoint_left.mp (g.separate x) hy (D.symm.mp hxy)
  have hcard : #U = ∑ y ∈ C.nbr x, D.deg y :=
    card_biUnion fun _ hy _ hz hne => disjoint_left.mpr fun _ hw hv =>
      hne (g.mixed hy hz hw hv)
  by_cases three : C.deg x = 3
  · obtain ⟨y, hy, hyU⟩ := missed g x three
    have hne : y ≠ x := by rintro rfl; exact C.loopless _ hy
    have bound := card_le_univ (insert y (insert x U))
    rw [card_insert_of_notMem (by simp [hne, show y ∉ U from hyU]),
      card_insert_of_notMem hx, n] at bound
    omega
  have bound := card_le_univ (insert x U)
  rw [card_insert_of_notMem hx, n] at bound
  omega

omit [Fintype V] [DecidableEq V] in
private theorem deficit_eq (h : Good C) (x : V) : C.deg x + C.deficit x = 4 :=
  Nat.add_sub_of_le (h.cap x)

private theorem deficit_sum (g : Rules C D) (n : Fintype.card V = 11) :
    (∑ x, (exceptional C D).deg x) = (∑ x, C.deficit x) + (∑ x, D.deficit x) + 22 := by
  have each (x : V) : (exceptional C D).deg x = C.deficit x + D.deficit x + 2 := by
    have sub : C.nbr x ∪ D.nbr x ⊆ univ.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨by
        rintro rfl
        exact (mem_union.mp hy).elim (C.loopless _) (D.loopless _), mem_univ _⟩
    change #(univ.erase x \ (C.nbr x ∪ D.nbr x)) = _
    rw [card_sdiff_of_subset sub, card_erase_of_mem (mem_univ x), card_univ, n,
      card_union_of_disjoint (g.separate x)]
    change 11 - 1 - (C.deg x + D.deg x) = _
    have := deficit_eq g.left x
    have := deficit_eq g.right x
    omega
  simp [each, sum_add_distrib, n]

omit [DecidableEq V] in
private theorem product_sum (g : Rules C D) (n : Fintype.card V = 11) :
    (∑ x, C.deg x * D.deg x) + 4 * ((∑ x, C.deficit x) + ∑ x, D.deficit x) =
      176 + ∑ x, C.deficit x * D.deficit x := by
  have each (x : V) : C.deg x * D.deg x + 4 * (C.deficit x + D.deficit x) =
      16 + C.deficit x * D.deficit x := by
    calc
      _ = C.deg x * D.deg x + (D.deg x + D.deficit x) * C.deficit x +
            (C.deg x + C.deficit x) * D.deficit x := by
        rw [deficit_eq g.left, deficit_eq g.right]; ring
      _ = (C.deg x + C.deficit x) * (D.deg x + D.deficit x) +
            C.deficit x * D.deficit x := by ring
      _ = _ := by rw [deficit_eq g.left, deficit_eq g.right]
  have h := sum_congr (s₁ := univ) rfl (fun x _ => each x)
  simpa [sum_add_distrib, ← mul_sum, n] using h

private theorem walk_sum (g : Rules C D) (n : Fintype.card V = 11) :
    (∑ x, C.deg x * D.deg x) + (∑ x, C.deficit x) ≤ 110 := by
  have h := sum_le_sum (s := univ) fun x _ => walks g n x
  rw [sum_add_distrib, weighted] at h
  simpa [n] using h

private theorem full_neighbours (g : Rules C D) (n : Fintype.card V = 11)
    (x : V) (hx : C.deficit x = 0) : 6 ≤ ∑ y ∈ C.nbr x, D.deficit y := by
  have h := sum_congr (s₁ := C.nbr x) rfl (fun y _ => deficit_eq g.right y)
  have hdeg : #(C.nbr x) = 4 := by simpa [Graph.deg, hx] using deficit_eq g.left x
  rw [sum_add_distrib, sum_const, hdeg, nsmul_eq_mul] at h
  have := walks g n x
  omega

omit [DecidableEq V] in
private theorem sum_subset (s : Finset V) (f : V → ℕ) :
    ∑ x ∈ s, f x ≤ ∑ x, f x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)

private theorem exclude_small (g : Rules C D) (n : Fintype.card V = 11)
    (hB : (∑ x, D.deficit x) ≤ 10)
    (hT : (∑ x, C.deficit x * D.deficit x) ≤ 4)
    (hlt : (∑ x, C.deficit x * D.deficit x) < ∑ x, D.deficit x) : False := by
  have mul (y : V) (hy : C.deficit y ≠ 0) :
      D.deficit y ≤ C.deficit y * D.deficit y :=
    Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hy)
  obtain ⟨x, hx⟩ : ∃ x, C.deficit x = 0 := by
    by_contra! h
    exact hlt.not_ge (sum_le_sum fun y _ => mul y (h y))
  have six := full_neighbours g n x hx
  have pos (y : V) (hy : y ∈ C.nbr x) : C.deficit y ≠ 0 := by
    intro hzero
    have bound := sum_subset (C.nbr x ∪ C.nbr y) D.deficit
    rw [sum_union (g.left.triangle hy)] at bound
    have := full_neighbours g n y hzero
    omega
  have up := (sum_le_sum fun y hy => mul y (pos y hy)).trans
    (sum_subset (C.nbr x) fun y => C.deficit y * D.deficit y)
  omega

/-- At least 44 ordered pairs, hence at least 22 undirected edges, are exceptional. -/
theorem exceptional_degree_sum (g : Rules C D) (n : Fintype.card V = 11) :
    44 ≤ ∑ x, (exceptional C D).deg x := by
  have h := deficit_sum g n
  have p := product_sum g n
  have a := walk_sum g n
  have b := walk_sum g.swap n
  simp_rw [mul_comm (D.deg _) (C.deg _)] at b
  obtain ⟨k, hk⟩ := twice (exceptional C D)
  by_contra! small
  by_cases hB : (∑ x, D.deficit x) ≤ 10
  · exact exclude_small g n hB (by omega) (by omega)
  have swap : (∑ x, D.deficit x * C.deficit x) = ∑ x, C.deficit x * D.deficit x :=
    sum_congr rfl fun _ _ => mul_comm _ _
  exact exclude_small g.swap n (by omega) (by omega) (by omega)

private theorem square (h : ℕ) :
    12 + Nat.dist h 4 ^ 2 + 7 * h = h * (h - 1) + 28 := by
  by_cases large : 4 ≤ h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le large
    rw [Nat.dist_eq_sub_of_le_right large, Nat.add_sub_cancel_left,
      show 4 + k - 1 = 3 + k by omega]
    ring
  have : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- Some pivot has at least `12 + (h - 4)²` non-returning exceptional two-step
walks, where `h` is the pivot's exceptional degree. The pivot need not be chosen
to maximize the degree. -/
theorem exceptional_pivot (g : Rules C D) (n : Fintype.card V = 11) :
    let F := exceptional C D
    ∃ x, 12 + Nat.dist (F.deg x) 4 ^ 2 ≤ ∑ y ∈ F.nbr x, (F.deg y - 1) := by
  intro F
  have total : 44 ≤ ∑ x, F.deg x := exceptional_degree_sum g n
  by_contra! bad
  have nonempty : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ, n]; decide)
  have local_lt (x : V) :
      (∑ y ∈ F.nbr x, (F.deg y - 1)) + 7 * F.deg x < F.deg x * (F.deg x - 1) + 28 := by
    rw [← square]
    exact Nat.add_lt_add_right (bad x) _
  have strict := sum_lt_sum_of_nonempty nonempty fun x _ => local_lt x
  rw [sum_add_distrib, weighted F (fun y => F.deg y - 1), ← mul_sum, sum_add_distrib,
    sum_const, card_univ, n, nsmul_eq_mul] at strict
  omega

end ClassicalSchur.ElevenExceptionalEdges

/-! ## Sharpness of both bounds

In the cyclic group of order 11 take steps ±1, ±3 for one graph and
±4 for the other. This example concerns the abstract graph rules.
Realization by a projected Schur colouring is a separate question.
-/

namespace ClassicalSchur.ElevenExceptionalEdges.Sharp

open Finset

abbrev V := Fin 11
def A : Finset V := {1, 3, 8, 10}
def B : Finset V := {4, 7}

def graph (S : Finset V) (rev : ∀ a : V, a ∈ S ↔ -a ∈ S) (zero : 0 ∉ S) : Graph V where
  nbr x := univ.filter fun y => y - x ∈ S
  symm := by
    intro x y
    simp only [mem_filter, mem_univ, true_and]
    simpa only [neg_sub] using (rev (y - x))
  loopless x := by simp [zero]

def C : Graph V := graph A (by decide) (by decide)
def D : Graph V := graph B (by decide) (by decide)

theorem good (S : Finset V) (r z) (cap : ∀ x, (graph S r z).deg x ≤ 4)
    (diff : ∀ a ∈ S, ∀ b ∈ S, b - a ∉ S) : Good (graph S r z) := by
  refine ⟨cap, ?_⟩
  intro x y xy
  apply disjoint_left.mpr
  intro w xw yw
  simp only [graph, mem_filter, mem_univ, true_and] at xy xw yw
  exact diff _ xy _ xw (by rwa [sub_sub_sub_cancel_right])

theorem rules : Rules C D := by
  refine ⟨good A _ _ (by decide) (by decide), good B _ _ (by decide) (by decide), ?_, ?_⟩
  · intro x
    apply disjoint_left.mpr
    intro y hy hz
    exact disjoint_left.mp (show Disjoint A B by decide) (mem_filter.mp hy).2 (mem_filter.mp hz).2
  · intro x y z w hy hz hw hv
    simp only [C, D, graph, mem_filter, mem_univ, true_and] at hy hz hw hv
    have sep : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ B, ∀ d ∈ B, a - b = d - c → a = b := by decide
    exact sub_left_inj.mp (sep _ hy _ hz _ hw _ hv (by rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]))

/-- The graph rules permit equality in both eleven-site bounds. -/
theorem sharp : Rules C D ∧ (∑ x, (exceptional C D).deg x) = 44 ∧
    ∀ x, (exceptional C D).deg x = 4 ∧
      (∑ y ∈ (exceptional C D).nbr x, ((exceptional C D).deg y - 1)) = 12 := by
  have four : ∀ x, (exceptional C D).deg x = 4 := by decide
  refine ⟨rules, ?_, fun x => ⟨four x, ?_⟩⟩
  · simp [four, V]
  · simp only [four, sum_const, nsmul_eq_mul]
    change (exceptional C D).deg x * (4 - 1) = 12
    rw [four]

end ClassicalSchur.ElevenExceptionalEdges.Sharp
