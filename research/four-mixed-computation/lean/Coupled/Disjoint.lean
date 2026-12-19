/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitFrame

/-!
# Seven points force two triangles of one colour sharing a vertex

In each colour separately suppose every vertex lies in at most one
monochromatic triangle. Four neighbours in one colour would induce at
most one edge of that colour. The other colour would then contain two
triangles sharing an edge. The final obstruction is parity.
-/

namespace ClassicalSchur.Coupled
open ThreeSplit.Cycle

variable {c : Colouring} {A : List Colour} {X Y : List Nat}
    {i j : Colour} {h a b x y n : Nat}

theorem back (s : Symmetric c) (ha : a < 546) (hb : b < 546) (ne : a ≠ b) :
    c (gap b a) = c (gap a b) := by
  rw [show gap b a = opposite (gap a b) by unfold opposite gap; omega]
  exact s _ (gap_pos ha hb ne)

def Disjoint (c : Colouring) (i : Colour) (X : List Nat) :=
  ∀ h ∈ X, ∃ a b, ∀ x ∈ nbr c X h i, ∀ y ∈ nbr c X h i,
    x ≠ y → c (gap x y) = i → x = a ∨ x = b

theorem Disjoint.degree (p : Disjoint c i X)
    (s : Symmetric c) (cl : Clique c A X) (hh : h ∈ X)
    {B : List Colour} (rest : ∀ j ∈ A, j ≠ i → j ∈ B) (bound : Bound c B n) :
    (nbr c X h i).length ≤ 1+n := by
  obtain ⟨u,v,d⟩ := p h hh
  let N := nbr c X h i
  suffices (N.erase u).length ≤ n by
    by_cases m : u ∈ N
    · rw [List.length_erase_of_mem m] at this
      change N.length ≤ 1+n
      omega
    · rw [List.erase_of_not_mem m] at this
      exact Nat.le_trans this (by omega)
  apply bound
  have nd : N.Nodup := nbr_nd cl.nd
  have into (x : Nat) (m : x ∈ N.erase u) : x ∈ N ∧ x ≠ u ∧ x ∈ X := by
    have h₁ := List.mem_of_mem_erase m
    exact ⟨h₁,fun e => nd.not_mem_erase (a := u) (e ▸ m), ((mem_nbr cl.nd).mp h₁).1⟩
  refine ⟨nd.erase _,fun a h => cl.small _ (into a h).2.2,?_⟩
  intro x hx y hy ne
  obtain ⟨mx,nx,fx⟩ := into x hx
  obtain ⟨my,ny,fy⟩ := into y hy
  apply rest _ (cl.edge _ fx _ fy ne)
  intro e
  have a := (d x mx y my ne e).resolve_left nx
  have b := (d y my x mx ne.symm ((back s (cl.small _ fx) (cl.small _ fy) ne).trans e)).resolve_left ny
  exact ne (a.trans b.symm)

private theorem beyond (nd : X.Nodup) (big : 4 ≤ X.length) (a b : Nat) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  let F := X.filter fun z => decide (z = a ∨ z = b)
  let O := X.filter fun z => !(decide (z = a ∨ z = b))
  have small : F.length ≤ 2 := by
    have h : F.Nodup := List.filter_sublist.nodup nd
    exact h.length_le_of_subset (show F ⊆ [a,b] by intro z m; simpa using of_decide_eq_true (List.mem_filter.mp m).2)
  have e : X.length = F.length + O.length := splitLength _ _
  have far : 2 ≤ O.length := by omega
  have n : O.Nodup := List.filter_sublist.nodup nd
  have inc (z : Nat) (m : z ∈ O) : z ∈ X ∧ z ≠ a ∧ z ≠ b := by
    simpa [O] using m
  match O with
  | [] | [_] => simp at far
  | x::y::L =>
    have ax := inc x (by simp)
    have ay := inc y (by simp)
    exact ⟨_,ax.1,_,ay.1,fun h => (List.nodup_cons.mp n).1 (by simp [h]),ax.2.1,ax.2.2,ay.2⟩

theorem three_at (s : Symmetric c) (q : Disjoint c j X)
    (cl : Clique c [i,j] X)
    (p : ∃ u v, ∀ x ∈ nbr c X h i, ∀ y ∈ nbr c X h i,
      x ≠ y → c (gap x y) = i → x = u ∨ x = v) : (nbr c X h i).length ≤ 3 := by
  let N := nbr c X h i
  have nd : N.Nodup := nbr_nd cl.nd
  have sub (z : Nat) (m : z ∈ N) : z ∈ X := ((mem_nbr cl.nd).mp m).1
  obtain ⟨u,v,d⟩ := p
  apply Nat.le_of_not_lt
  intro big
  obtain ⟨x,hx,y,hy,ne,nx,mx,ny,my⟩ := beyond nd big u v
  have join (x : Nat) (hx : x ∈ N) (nu : x ≠ u) (nv : x ≠ v) (a : Nat)
      (ha : a ∈ N) (dif : x ≠ a) : c (gap x a) = j := by
    apply List.mem_singleton.mp
    apply (List.mem_cons.mp (cl.edge _ (sub _ hx) _ (sub _ ha) dif)).resolve_left
    exact fun e => (d x hx a ha dif e).elim nu nv
  have nb (z : Nat) (hz : z ∈ N) (xz : x ≠ z) : z ∈ nbr c X x j :=
    (mem_nbr cl.nd).mpr ⟨sub _ hz,xz,join x hx nx mx z hz xz⟩
  obtain ⟨a,b,joint⟩ := q x (sub _ hx)
  have cover : N ⊆ [x,a,b] := by
    intro z hz
    by_cases xz : x = z
    · simp [xz]
    have hit : z = a ∨ z = b := by
      by_cases yz : y = z
      · subst z
        obtain ⟨k,hk,nk⟩ : ∃ k ∈ N, k ≠ x ∧ k ≠ y := by
          apply Classical.byContradiction
          intro no
          have le := nd.length_le_of_subset (show N ⊆ [x,y] by
            intro k hk
            by_cases kx : k = x
            · simp [kx]
            have ky : k = y := Classical.byContradiction (fun ky => no ⟨_,hk,kx,ky⟩)
            simp [ky])
          exact Nat.not_le_of_gt big (Nat.le_trans le (by simp))
        exact joint y (nb y hy ne) k (nb k hk nk.1.symm) nk.2.symm (join y hy ny my k hk nk.2.symm)
      exact joint z (nb z hz xz) y (nb y hy ne) (Ne.symm yz)
        ((back s (cl.small _ (sub _ hy)) (cl.small _ (sub _ hz)) yz).trans (join y hy ny my z hz yz))
    simp [hit]
  exact Nat.not_le_of_gt big (nd.length_le_of_subset cover)

theorem three (s : Symmetric c) (p : Disjoint c i X) (q : Disjoint c j X)
    (cl : Clique c [i,j] X) (hh : h ∈ X) : (nbr c X h i).length ≤ 3 :=
  three_at s q cl (p h hh)

/-- Count a symmetric zero-diagonal matrix twice. -/
private theorem hand (E : Nat → Nat → Nat)
    (sym : ∀ a ∈ X, ∀ b ∈ X, E a b = E b a)
    (zero : ∀ a ∈ X, E a a = 0) :
    2 ∣ (X.map fun a => (X.map (E a)).sum).sum := by
  induction X with
  | nil => simp
  | cons a X ih =>
    have incl : ∀ x ∈ X, x ∈ a :: X := fun _ h => List.mem_cons_of_mem _ h
    obtain ⟨k,hk⟩ := ih (fun x hx y hy => sym _ (incl _ hx) _ (incl _ hy))
      (fun x hx => zero _ (incl _ hx))
    have add (Y : List Nat) (s : Y ⊆ X) :
        (Y.map (fun b => E b a + (X.map (E b)).sum)).sum =
        (Y.map (E a)).sum + (Y.map fun b => (X.map (E b)).sum).sum := by
      induction Y with
      | nil => simp
      | cons b Y ih =>
        simp only [List.map_cons,List.sum_cons]
        rw [ih (fun {_} h => s (List.mem_cons_of_mem _ h)),
          sym b (incl _ (s (by simp))) a (by simp)]
        omega
    refine ⟨k+(X.map (E a)).sum,?_⟩
    simp only [List.map_cons,List.sum_cons,zero a (by simp)]
    rw [add X (by exact List.Subset.refl X)]
    omega

private def unitEdge (c : Colouring) (i : Colour) (a b : Nat) : Nat :=
  if a ≠ b ∧ c (gap a b) = i then 1 else 0

private theorem degree_eq (nd : X.Nodup) :
    (X.map (unitEdge c i h)).sum = (nbr c X h i).length := by
  induction X with
  | nil => simp [nbr]
  | cons x X ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.sum_cons,ih nd]
    by_cases e : h = x
    · subst x
      simp [unitEdge,nbr,List.erase_of_not_mem nx]
    · have dif : (x == h) = false := by simp [Ne.symm e]
      simp only [nbr,List.erase_cons,dif,unitEdge]
      split <;> simp_all [Nat.add_comm]

theorem even (s : Symmetric c) (cl : Clique c A X) (i : Colour) :
    2 ∣ (X.map fun h => (nbr c X h i).length).sum := by
  simp only [← degree_eq cl.nd]
  apply hand
  · intro a ha b hb
    by_cases e : a = b
    · rw [e]
    · simp [unitEdge,e,Ne.symm e,back s (cl.small _ ha) (cl.small _ hb) e]
  · simp [unitEdge]

theorem swap (cl : Clique c [i,j] X) : Clique c [j,i] X := by
  refine ⟨cl.nd,cl.small,?_⟩
  intro x hx y hy ne
  have m := cl.edge x hx y hy ne
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
  exact m.symm

theorem both (cl : Clique c [i,j] X) (hh : h ∈ X) :
    X.length ≤ 1+(nbr c X h i).length+(nbr c X h j).length := by
  simpa using at_vertex cl hh (nbr c X h j).length (by simp)

theorem six (s : Symmetric c) (p : Disjoint c i X) (q : Disjoint c j X)
    (cl : Clique c [i,j] X) : X.length ≤ 6 := by
  apply Nat.le_of_not_lt
  intro large
  have size (h : Nat) (hh : h ∈ X) : X.length = 7 ∧ (nbr c X h i).length = 3 := by
    have := three s p q cl hh
    have := three s q p (swap cl) hh
    have := both cl hh
    omega
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil X (fun e => by simp [e] at large)
  have hs := (size h hh).1
  have e := even s cl i
  rw [List.map_congr_left (g := fun _ => 3) (fun a ha => (size a ha).2),
    List.map_const',hs,List.sum_replicate_nat] at e
  omega

end ClassicalSchur.Coupled
