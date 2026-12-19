/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Conditional.Cut
import Coupled.Concentrated

/-!
# Large three-colour cliques lie in one row

If k is triangle-free, its neighbourhoods in an i,j,k clique use
only i and j. Large such neighbourhoods are individually in one row.
An edge in a single row forces all other vertices into that row once
three neighbourhoods cannot be disjoint.
-/

namespace ClassicalSchur.Coupled.Locality
open ThreeSplit.Cycle

variable {c : Colouring} {i j k : Colour} {u v w x y z n m a b t : Nat}
    {A : List Colour} {X Y Z H : List Nat} {row : Nat → Nat}

def Internal (c : Colouring) (i j : Colour) (row : Nat → Nat) :=
  ∀ x y z, x < 546 → y < 546 → z < 546 → x ≠ y → x ≠ z → y ≠ z →
    c (gap x y) ∈ [i,j] → c (gap x y) = c (gap x z) →
    c (gap x y) = c (gap y z) → row x = row y ∧ row x = row z

def cross (a b : Nat) := max (max 5 (2*a)) (max (2*b) (1+a+b))

theorem within (int : Internal c i j row) (s : Symmetric c) (cl : Clique c [i,j] X)
    (mi : Bound c [i] a) (mj : Bound c [j] b) (ai : 2 ≤ a) (bj : 2 ≤ b)
    (size : cross a b < X.length) (hu : u ∈ X) (hv : v ∈ X) : row u = row v := by
  apply Classical.byContradiction
  intro ne
  have bds : 2*a ≤ cross a b ∧ 2*b ≤ cross a b ∧ 1+a+b ≤ cross a b := by
    unfold cross; omega
  apply Nat.not_le_of_gt size
  apply Row.across_bound cl s mi mj ai bj bds.1 bds.2.1 bds.2.2
    (fun z => decide (row u = row z))
  · intro x hx y hy z hz xy xz yz e f
    obtain ⟨p,q⟩ := int x y z (cl.small _ hx) (cl.small _ hy) (cl.small _ hz)
      xy xz yz (cl.edge _ hx _ hy xy) e f
    simp only [← p,← q,and_self]
  · exact ⟨u,hu,by simp⟩
  · exact ⟨v,hv,by simp [ne]⟩

theorem reverse (s : Symmetric c) (cl : Clique c A X) (hx : x ∈ X)
    (hy : y ∈ nbr c X x k) : x ∈ nbr c X y k := by
  obtain ⟨m,ne,e⟩ := (mem_nbr cl.nd).mp hy
  exact (mem_nbr cl.nd).mpr
    ⟨hx,ne.symm,(Row.reverse_edge s (cl.small _ hx) (cl.small _ m) ne).trans e⟩

theorem clean_neighbours (cl : Clique c [k,i,j] X) (clean : Clean c k) (hx : x ∈ X) :
    Clique c [i,j] (nbr c X x k) := by
  apply omit_colour cl hx (nbr_nd cl.nd) (List.Subset.refl _)
    (fun _ m e => (List.mem_cons.mp m).resolve_left e)
  intro u _ v _ l
  simpa using clean _ _ l

def Disj (X Y : List Nat) := ∀ x ∈ X, x ∉ Y

private theorem disjoint (cl : Clique c [k,i,j] X) (clean : Clean c k)
    (hx : x ∈ X) (e : y ∈ nbr c X x k) : Disj (nbr c X x k) (nbr c X y k) := by
  intro z a d
  obtain ⟨hz,yz,col⟩ := (mem_nbr cl.nd).mp d
  have l := link_of_nbr cl hx e a yz col
  simpa using clean _ _ l

private theorem disj_length (nd : X.Nodup) (md : Y.Nodup) (d : Disj X Y)
    (sub : X ⊆ Z) (sup : Y ⊆ Z) : X.length + Y.length ≤ Z.length := by
  have h : (X ++ Y).Nodup := List.nodup_append.mpr ⟨nd,md,by
    intro x hx y hy e; exact d x hx (e.symm ▸ hy)⟩
  rw [← List.length_append]
  exact h.length_le_of_subset (List.append_subset.mpr ⟨sub,sup⟩)

private theorem three_length (nd : X.Nodup) (md : Y.Nodup) (pd : Z.Nodup)
    (xy : Disj X Y) (xz : Disj X Z) (yz : Disj Y Z) {W : List Nat}
    (a : X ⊆ W) (b : Y ⊆ W) (c : Z ⊆ W) :
    X.length + Y.length + Z.length ≤ W.length := by
  have dn : (X ++ Y).Nodup := List.nodup_append.mpr ⟨nd,md,by
    intro x hx y hy e; exact xy x hx (e.symm ▸ hy)⟩
  rw [← List.length_append]
  exact disj_length dn pd (fun x m => (List.mem_append.mp m).elim (xz x) (yz x))
    (List.append_subset.mpr ⟨a,b⟩) c

private theorem same_edge (cl : Clique c [k,i,j] X) (pair : Bound c [i,j] m)
    (large : 2*m < X.length) (tag : Nat → Bool) :
    ∃ x ∈ X, ∃ y ∈ nbr c X x k, tag x = tag y := by
  apply Classical.byContradiction
  intro no
  have part (p : Nat → Bool) (eq : ∀ u v, p u = true → p v = true → tag u = tag v) :
      (X.filter p).length ≤ m := by
    apply pair
    refine ⟨List.filter_sublist.nodup cl.nd,fun _ h => cl.small _ (List.mem_filter.mp h).1,?_⟩
    intro u hu v hv ne
    obtain ⟨a,b⟩ := List.mem_filter.mp hu
    obtain ⟨d,e⟩ := List.mem_filter.mp hv
    apply (List.mem_cons.mp (cl.edge _ a _ d ne)).resolve_left
    intro z
    exact no ⟨_,a,_,(mem_nbr cl.nd).mpr ⟨d,ne,z⟩,eq u v b e⟩
  have a := part tag (by simp_all)
  have b := part (fun x => !tag x) (by simp_all)
  have e := splitLength X tag
  omega


theorem single_row (cl : Clique c [k,i,j] X) (int : Internal c i j row)
    (s : Symmetric c) (clean : Clean c k) (mi : Bound c [i] a) (mj : Bound c [j] b)
    (ai : 2 ≤ a) (bj : 2 ≤ b) (pair : Bound c [i,j] m) (large : 2*m < X.length)
    (min_deg : ∀ x ∈ X, t ≤ (nbr c X x k).length) (high : cross a b < t)
    (many : X.length < 3*t) (hu : u ∈ X) (hv : v ∈ X) : row u = row v := by
  have meet {x y z : Nat} (hx : x ∈ X) (hy : y ∈ X)
      (xz : z ∈ nbr c X x k) (yz : z ∈ nbr c X y k) : row x = row y := by
    have hz := ((mem_nbr cl.nd).mp xz).1
    exact within int s (clean_neighbours cl clean hz) mi mj ai bj
      (Nat.lt_of_lt_of_le high (min_deg z hz)) (reverse s cl hx xz) (reverse s cl hy yz)
  let tag := fun x => decide (row x = row u)
  obtain ⟨x,hx,y,xy,same⟩ := same_edge cl pair large tag
  have hy := ((mem_nbr cl.nd).mp xy).1
  have sub (w : Nat) : nbr c X w k ⊆ X := fun {_} m => ((mem_nbr cl.nd).mp m).1
  have uniform (z : Nat) (hz : z ∈ X) : tag x = tag z := by
    apply Classical.byContradiction
    intro ne
    have xz : Disj (nbr c X x k) (nbr c X z k) :=
      fun _ a b => ne (by simp [tag,meet hx hz a b])
    have yz : Disj (nbr c X y k) (nbr c X z k) :=
      fun _ a b => ne (same.trans (by simp [tag,meet hy hz a b]))
    have len := three_length (nbr_nd cl.nd) (nbr_nd cl.nd) (nbr_nd cl.nd)
      (disjoint cl clean hx xy) xz yz (sub x) (sub y) (sub z)
    have := min_deg x hx
    have := min_deg y hy
    have := min_deg z hz
    omega
  have e := (uniform v hv).symm.trans (uniform u hu)
  exact (of_decide_eq_true (show decide (row v = row u) = true by simpa [tag] using e)).symm

structure Rows (row : Nat → Nat) (H : List Nat) : Prop where
  distinct : H.Nodup
  small : ∀ x ∈ H, x < 546
  diff : ∀ x ∈ H, ∀ y ∈ H, gap x y ∈ H
  add : ∀ x ∈ H, ∀ y ∈ H, shift x y ∈ H
  translate : ∀ x y, x < 546 → y < 546 → row x = row y → gap x y ∈ H

theorem dense (rows : Rows row H) (cl : Clique c A Y) (sub : Y ⊆ H)
    (many : H.length < 2*Y.length) : Clique c A H := by
  refine ⟨rows.distinct,rows.small,?_⟩
  intro u hu v hv ne
  let d := gap u v
  have hd : d ∈ H := rows.diff _ hu _ hv
  have pd : pos d := gap_pos (rows.small _ hu) (rows.small _ hv) ne
  let Z := Y.map (shift · d)
  have nd : Z.Nodup := mapND cl.nd _ (by
    intro x hx y hy e
    have a := cl.small _ hx
    have b := cl.small _ hy
    unfold shift at e
    omega)
  have sz : Z ⊆ H := by
    intro z m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact rows.add _ (sub hx) _ hd
  have yes : ∃ x ∈ Y, shift x d ∈ Y := by
    apply Classical.byContradiction
    intro no
    have cut : Disj Z Y := by
      intro z mz my
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mz
      exact no ⟨_,hx,my⟩
    have le := disj_length nd cl.nd cut sz sub
    rw [show Z.length = Y.length from List.length_map _] at le
    omega
  obtain ⟨x,hx,h⟩ := yes
  have e := gap_shift (cl.small _ hx) pd.2
  have n : x ≠ shift x d := by
    intro a
    rw [← a] at e
    have := pd.1
    rw [show gap x x = 0 by unfold gap; omega] at e
    omega
  have a := cl.edge _ hx _ h n
  rwa [e] at a

theorem fill (rows : Rows row H) (cl : Clique c A X)
    (equal : ∀ u ∈ X, ∀ v ∈ X, row u = row v) :
    X.length ≤ H.length ∧ (H.length < 2*X.length → Clique c A H) := by
  by_cases empty : X = []
  · simp [empty]
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X empty
  let Y := X.map (gap h)
  have nd : Y.Nodup := mapND cl.nd _ (by
    intro a ha b hb e
    rw [← shift_gap (cl.small _ hh) (cl.small _ ha),e,shift_gap (cl.small _ hh) (cl.small _ hb)])
  have sub : Y ⊆ H := by
    intro x m
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    exact rows.translate _ _ (cl.small _ hh) (cl.small _ hv) (equal _ hh _ hv)
  have clique : Clique c A Y := by
    refine ⟨nd,fun _ m => rows.small _ (sub m),?_⟩
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    rw [gap_gap (cl.small _ hh) (cl.small _ hu) (cl.small _ hv)]
    exact cl.edge _ hu _ hv (fun e => ne (congrArg _ e))
  rw [← show Y.length = X.length from List.length_map _]
  exact ⟨nd.length_le_of_subset sub,dense rows clique sub⟩


def limit (n m a b base order : Nat) : Nat :=
  let outside := max (base + cross a b) (max (3*base/2) (2*m))
  let inside := if n < order then order/2 else order
  min n (max outside inside)

theorem localize {di dj : Nat} (rows : Rows row H) (int : Internal c i j row)
    (s : Symmetric c) (clean : Clean c k) (mi : Bound c [i] a) (mj : Bound c [j] b)
    (ai : 2 ≤ a) (bj : 2 ≤ b) (pair : Bound c [i,j] m)
    (degree : ∀ X, Clique c [k,i,j] X → ∀ h ∈ X,
      (nbr c X h i).length ≤ di ∧ (nbr c X h j).length ≤ dj)
    (upper : Bound c [k,i,j] n) :
    Bound c [k,i,j] (limit n m a b (1+di+dj) H.length) := by
  intro X cl
  let base := 1 + di + dj
  let outer := max (base + cross a b) (max (3*base/2) (2*m))
  let inner := if n < H.length then H.length / 2 else H.length
  have size := upper _ cl
  refine Nat.le_min.mpr ⟨size,?_⟩
  by_cases small : X.length ≤ outer
  · exact Nat.le_trans small (Nat.le_max_left _ _)
  have low (x : Nat) (hx : x ∈ X) : X.length - base ≤ (nbr c X x k).length := by
    obtain ⟨a,b⟩ := degree X cl x hx
    have cap := Lazy.tally (L := [(k,(nbr c X x k).length),(i,di),(j,dj)]) cl hx
      (by simp) (by
        intro t m
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl|rfl|rfl
        · exact Nat.le_refl _
        · exact a
        · exact b)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at cap
    unfold base
    omega
  unfold outer at small
  have equal (u : Nat) (hu : u ∈ X) (v : Nat) (hv : v ∈ X) : row u = row v :=
    single_row cl int s clean mi mj ai bj pair (by omega) low (by omega) (by omega) hu hv
  obtain ⟨le,all⟩ := fill rows cl equal
  suffices X.length ≤ inner from Nat.le_trans this (Nat.le_max_right _ _)
  unfold inner
  split
  next lt =>
    by_cases dense : H.length < 2*X.length
    · exact False.elim (Nat.not_le_of_gt lt (upper H (all dense)))
    omega
  next => exact le

end ClassicalSchur.Coupled.Locality
