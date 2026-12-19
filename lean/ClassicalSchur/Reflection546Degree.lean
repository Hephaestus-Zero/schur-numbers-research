/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Std

/-!
# Neighbourhood bounds for the four-split reduction

At a vertex, remove a short list meeting every monochromatic triangle
of colour i through that vertex. The remaining i-neighbours form a
clique on the other colours. The same recursion works with empty lists
on translates containing no monochromatic triangle.
-/

namespace ClassicalSchur.Reflection546.Degree

variable {V C I : Type}

private theorem sumBound (L : List I) (f g : I → Nat)
    (h : ∀ i ∈ L, f i ≤ g i) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem addPoint (T : List I) (hit : I → V → Bool) (x : V) (X : List V) :
    (T.map fun i => ((x :: X).filter (hit i)).length).sum =
      (T.filter (fun i => hit i x)).length + (T.map fun i => (X.filter (hit i)).length).sum := by
  induction T with
  | nil => simp
  | cons i T ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases hx : hit i x <;> simp [hx] <;> omega

/-- Count incidences when every vertex is marked at least p times. -/
private theorem coverBound (T : List I) (X : List V) (hit : I → V → Bool)
    (p : Nat) (cost : I → Nat)
    (covers : ∀ x ∈ X, p ≤ (T.filter (fun i => hit i x)).length)
    (limited : ∀ i ∈ T, (X.filter (hit i)).length ≤ cost i) :
    X.length * p ≤ (T.map cost).sum := by
  apply Nat.le_trans _ (sumBound T (fun i => (X.filter (hit i)).length) cost limited)
  clear limited
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, addPoint]
    exact Nat.add_le_add (covers x (by simp)) (ih (fun y hy => covers y (by simp [hy])))

variable [DecidableEq C]

private def fibre (f : V → C) (i : C) (X : List V) := X.filter fun x => decide (f x = i)

private theorem in_fibre {f : V → C} {i : C} {X : List V} {x : V} :
    x ∈ fibre f i X ↔ x ∈ X ∧ f x = i := by simp [fibre]

private theorem partitionBound (X : List V) (A : List C) (f : V → C) (cost : C → Nat)
    (covered : ∀ x ∈ X, f x ∈ A)
    (limited : ∀ i ∈ A, (fibre f i X).length ≤ cost i) : X.length ≤ (A.map cost).sum := by
  have h := coverBound A X (fun i x => decide (f x = i)) 1 cost (by
    intro x hx
    exact List.length_pos_of_mem (a := f x) (by simp [covered x hx])) limited
  simpa using h

/-- The edges between distinct vertices of X have colours in A. -/
def Uses (c : V → V → C) (A : List C) (X : List V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c x y ∈ A

private theorem splitLength (X : List V) (p : V → Bool) :
    X.length = (X.filter p).length + (X.filter fun x => !(p x)).length := by
  induction X with
  | nil => simp
  | cons x X ih =>
    cases h : p x <;> simp [h] <;> omega

variable [DecidableEq V]

/-- The deletion list at h covers every colour-i triangle through h.
    The list may also contain vertices not in the set being estimated. -/
def LinkCover (c : V → V → C) (X : List V) (h : V) (i : C) (L : List V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, h ≠ x → h ≠ y → x ≠ y → c h x = i → c h y = i → c x y = i →
    x ∈ L ∨ y ∈ L

/-- Partition the neighbours by colour and discard the covering vertices
before bounding each remaining clique on the smaller palette. -/
private theorem linkBound (c : V → V → C) (A : List C) (X : List V)
    (d : X.Nodup) (uses : Uses c A X)
    (links : V → C → List V) (cost loss : C → Nat)
    (covers : ∀ h ∈ X, ∀ i ∈ A, LinkCover c X h i (links h i))
    (small : ∀ h ∈ X, ∀ i ∈ A, (links h i).length ≤ loss i)
    (children : ∀ i ∈ A, ∀ Y, Y ⊆ X → Y.Nodup → Uses c (A.erase i) Y → Y.length ≤ cost i) :
    X.length ≤ 1 + (A.map fun i => loss i + cost i).sum := by
  cases X with
  | nil => simp
  | cons h X =>
    obtain ⟨hn, dx⟩ := List.nodup_cons.mp d
    have ne : ∀ x ∈ X, h ≠ x := by
      intro x hx e
      exact hn (e.symm ▸ hx)
    have hc : ∀ x ∈ X, c h x ∈ A :=
      fun x hx => uses h (by simp) x (by simp [hx]) (ne x hx)
    rw [List.length_cons, Nat.add_comm]
    apply Nat.add_le_add_left
    apply partitionBound X A (c h) (fun i => loss i + cost i) hc
    intro i hi
    let p := fun x => decide (x ∈ links h i)
    have df : (fibre (c h) i X).Nodup := List.filter_sublist.nodup dx
    rw [splitLength _ p]
    apply Nat.add_le_add
    · apply Nat.le_trans _ (small h (by simp) i hi)
      apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup df)
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · refine children i hi _ ?_ (List.filter_sublist.nodup df) ?_
      · intro x hx
        exact List.mem_cons_of_mem _ (in_fibre.mp (List.mem_filter.mp hx).1).1
      intro x hx y hy hxy
      obtain ⟨mx, nx⟩ := List.mem_filter.mp hx
      obtain ⟨my, ny⟩ := List.mem_filter.mp hy
      obtain ⟨ax, ex⟩ := in_fibre.mp mx
      obtain ⟨ay, ey⟩ := in_fibre.mp my
      have neq : c x y ≠ i := by
        intro e
        rcases covers h (by simp) i hi x (by simp [ax]) y (by simp [ay])
          (ne x ax) (ne y ay) hxy ex ey e with r | r
        · simp [p, r] at nx
        · simp [p, r] at ny
      exact (List.mem_erase_of_ne neq).mpr (uses x (by simp [ax]) y (by simp [ay]) hxy)

/-- The ordinary triangle bound with a separate deletion budget per colour. -/
def capacity (loss : C → Nat) : Nat → List C → Nat
  | 0, _ => 1
  | n+1, A => 1 + (A.map fun i => loss i + capacity loss n (A.erase i)).sum

private theorem capacity_bound (c : V → V → C) (A : List C) (X : List V)
    (d : X.Nodup) (uses : Uses c A X) (links : V → C → List V) (loss : C → Nat)
    (covers : ∀ h ∈ X, ∀ i ∈ A, LinkCover c X h i (links h i))
    (small : ∀ h ∈ X, ∀ i ∈ A, (links h i).length ≤ loss i)
    (n : Nat) (len : A.length = n) : X.length ≤ capacity loss n A := by
  induction n generalizing A X with
  | zero =>
    have nil : A = [] := List.eq_nil_of_length_eq_zero len
    subst A
    simpa [capacity] using linkBound c [] X d uses links (fun _ => 0) loss covers small
      (by simp)
  | succ n ih =>
    rw [capacity]
    apply linkBound c A X d uses links (fun i => capacity loss n (A.erase i)) loss covers small
    intro i hi Y sub dy u
    apply ih _ _ dy u
    · intro v hv j hj x hx y hy
      exact covers v (sub hv) j (List.erase_subset hj) x (sub hx) y (sub hy)
    · exact fun v hv j hj => small v (sub hv) j (List.erase_subset hj)
    · rw [List.length_erase_of_mem hi,len,Nat.succ_sub_one]

-- Deleting the red neighbours' cover leaves a clique without red.
-- For each other colour, count incidences with the 21 clean translates.
private def extra (b i : Fin 6) := if i = b then 1 else 0

private def cost (A : List (Fin 6)) (r b i : Fin 6) :=
  if i = r then capacity (extra b) 4 (A.erase i)
  else 21 * capacity (fun _ => 0) 4 (A.erase i) / 12

private def loss (r b i : Fin 6) := if i = r then 8 else extra b i

set_option maxHeartbeats 4000000 in
/-- The clean four-colour bound is 65. With one exceptional colour it is
at most 81. Thus the red degree is at most 8 + 81. The other four total
at most 1 + 4 * (21 * 65 / 12), with integer division. -/
private theorem degree_sum : ∀ L r b : Fin 6, r ≠ L →
    let A := (List.finRange 6).erase L
    1 + (A.map fun i => loss r b i + cost A r b i).sum < 546 := by decide +kernel

/-- The five degrees sum to at most 542, but each vertex needs 545 neighbours. -/
theorem impossible {c : V → V → Fin 6} {X : List V} (d : X.Nodup) (size : X.length = 546)
    {L r b : Fin 6} (hr : r ≠ L) (uses : Uses c ((List.finRange 6).erase L) X)
    (red : V → List V) (step : V → V) (hit : Nat → V → Bool)
    (redLength : ∀ v, (red v).length ≤ 8)
    (many : ∀ x, 12 ≤ ((List.range 21).filter fun i => hit i x).length)
    (tri : ∀ v x y, v ≠ x → v ≠ y → x ≠ y → c v x = c v y → c v x = c x y →
      (c v x = r ∨ c v x = b ∧ (x = step v ∨ y = step v)) ∧
      (x ∈ red v ∨ y ∈ red v) ∧
      ∀ i, hit i v = true → hit i x = true → hit i y = true → False) : False := by
  let A := (List.finRange 6).erase L
  let links := fun v i => if i = b then [step v] else []
  have other (v : V) (i : Fin 6) (ne : i ≠ r) : LinkCover c X v i (links v i) := by
    intro x _ y _ vx vy xy ex ey ez
    have h := (tri v x y vx vy xy (ex.trans ey.symm) (ex.trans ez.symm)).1
    rw [ex] at h
    obtain ⟨e,h⟩ := h.resolve_left ne
    simpa only [links,e,↓reduceIte,List.mem_singleton] using h
  have len (v : V) (i : Fin 6) : (links v i).length ≤ extra b i := by
    by_cases e : i = b <;> simp [links,extra,e]
  have bound := linkBound c A X d uses (fun v i => if i = r then red v else links v i)
    (cost A r b) (loss r b)
    (by
      intro v _ i _
      by_cases e : i = r
      · simp only [e,↓reduceIte]
        intro x _ y _ vx vy xy ex ey ez
        exact (tri v x y vx vy xy (ex.trans ey.symm) (ex.trans ez.symm)).2.1
      · simpa [e] using other v i e)
    (by
      intro v _ i _
      by_cases e : i = r
      · simpa [loss,e] using redLength v
      · simpa [loss,e] using len v i)
    (by
      intro i hi Y sub dy u
      have le : (A.erase i).length = 4 := by
        rw [List.length_erase_of_mem hi]
        simp [A,List.length_erase_of_mem]
      unfold cost
      split
      · next e =>
        subst i
        apply capacity_bound c _ Y dy u links _ _ (fun v _ j _ => len v j) _ le
        intro v _ j hj x hx y hy
        have ne : j ≠ r := by
          intro eq
          exact (List.nodup_finRange 6 |>.erase L).not_mem_erase (eq ▸ hj)
        exact other v j ne x (sub hx) y (sub hy)
      · apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
        have h := coverBound (List.range 21) Y hit 12
          (fun _ => capacity (fun _ => 0) 4 (A.erase i)) (fun x _ => many x) (by
            intro k _
            apply capacity_bound c _ _ (List.filter_sublist.nodup dy) _
              (fun _ _ => []) _ _ (by simp) _ le
            · exact fun x hx y hy => u x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1
            · intro v hv j _ x hx y hy vx vy xy ex ey ez
              exact False.elim ((tri v x y vx vy xy (ex.trans ey.symm) (ex.trans ez.symm)).2.2 k
                (List.mem_filter.mp hv).2 (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2))
        simpa only [List.map_const',List.sum_replicate_nat,List.length_range] using h)
  exact Nat.not_lt_of_ge (size ▸ bound) (degree_sum L r b hr)

end ClassicalSchur.Reflection546.Degree
