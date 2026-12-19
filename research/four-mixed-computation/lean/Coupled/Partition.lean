/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Disjoint

/-! # Saturation by disjoint monochromatic triangles

If every point has too many neighbours of a passive colour for that
neighbourhood to avoid the colour, its triangles partition the clique.
-/

namespace ClassicalSchur.Coupled
open ThreeSplit.Cycle

variable {c : Colouring} {i : Colour} {A B : List Colour} {X Y : List Nat}
  {n : Nat}

private theorem common_block (nd : X.Nodup) (d : Disjoint c i X) (h : Nat) (hh : h ∈ X) :
    ∃ T : List Nat, ∀ Y, Y ⊆ X → h ∈ Y → Clique c [i] Y → Y.length = 3 → Y ⊆ T ∧ T ⊆ Y := by
  obtain ⟨a,b,cov⟩ := d h hh
  refine ⟨[h,a,b],?_⟩
  intro Y sub hy cl sz
  have into : Y ⊆ [h,a,b] := by
    intro x hx
    by_cases same : h = x
    · simp [same]
    obtain ⟨y,hy',ne,ne'⟩ : ∃ y ∈ Y, h ≠ y ∧ x ≠ y := by
      apply Classical.byContradiction
      intro no
      have := cl.nd.length_le_of_subset (show Y ⊆ [h,x] by
        intro y m
        by_cases e : h = y
        · simp [e]
        have eq : x = y := Classical.byContradiction (fun ne => no ⟨y,m,e,ne⟩)
        simp [eq])
      simp [sz] at this
    have near (z : Nat) (m : z ∈ Y) (nz : h ≠ z) : z ∈ nbr c X h i :=
      (mem_nbr nd).mpr ⟨sub m,nz,List.mem_singleton.mp (cl.edge h hy z m nz)⟩
    have := cov x (near x hx same) y (near y hy' ne) ne' (List.mem_singleton.mp (cl.edge x hx y hy' ne'))
    simpa using (Or.inr this : x = h ∨ x = a ∨ x = b)
  exact ⟨into,saturated cl.nd into (by simp [sz])⟩

private theorem partition_three (nd : X.Nodup) (d : Disjoint c i X)
    (S : List Nat) (sub : S ⊆ X) (sn : S.Nodup)
    (all : ∀ h ∈ S, ∃ Y, Y ⊆ S ∧ h ∈ Y ∧ Clique c [i] Y ∧ Y.length = 3) :
    3 ∣ S.length := by
  by_cases nil : S = []
  · simp [nil]
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil S nil
  obtain ⟨Y,ys,_,cy,ly⟩ := all _ hh
  let keep := fun z => decide (z ∈ Y)
  let F := S.filter keep
  let R := S.filter (fun z => !(keep z))
  have split : S.length = F.length + R.length := splitLength S keep
  have count : F.length = 3 := by
    have a : Y ⊆ F := fun {_} hz => List.mem_filter.mpr ⟨ys hz,decide_eq_true hz⟩
    have b : F ⊆ Y := fun {_} hz => of_decide_eq_true (List.mem_filter.mp hz).2
    have : F.Nodup := List.filter_sublist.nodup sn
    exact (Nat.le_antisymm (this.length_le_of_subset b) (cy.nd.length_le_of_subset a)).trans ly
  rw [count] at split
  have rs : R ⊆ S := List.filter_sublist.subset
  have lt : R.length < S.length := by omega
  have smaller : 3 ∣ R.length := by
    apply partition_three nd d R (rs.trans sub) (List.filter_sublist.nodup sn)
    intro z hz
    obtain ⟨Z,zs,zz,cz,lz⟩ := all _ (rs hz)
    refine ⟨Z,?_,zz,cz,lz⟩
    intro t ht
    apply List.mem_filter.mpr
    refine ⟨zs ht,?_⟩
    have out : z ∉ Y := by simpa [keep] using (List.mem_filter.mp hz).2
    have miss : t ∉ Y := by
      intro hit
      obtain ⟨T,r⟩ := common_block nd d t (sub (zs ht))
      exact out ((r Y (ys.trans sub) hit cy ly).2 ((r Z (zs.trans sub) ht cz lz).1 zz))
    simp [keep,miss]
  rw [split]
  exact Nat.dvd_add (Nat.dvd_refl _) smaller
termination_by S.length
decreasing_by exact lt

theorem Disjoint.tiles (d : Disjoint c i X) (s : Symmetric c) (cl : Clique c A X)
    (rest : ∀ j ∈ A, j ≠ i → j ∈ B) (bound : Bound c B n)
    (big : ∀ h ∈ X, n < (nbr c X h i).length) : 3 ∣ X.length := by
  apply partition_three cl.nd d X (List.Subset.refl _) cl.nd
  intro h hh
  obtain ⟨x,hx,y,hy,ne,e⟩ : ∃ x ∈ nbr c X h i, ∃ y ∈ nbr c X h i,
      x ≠ y ∧ c (gap x y) = i := by
    apply Classical.byContradiction
    intro no
    apply Nat.not_le_of_gt (big h hh)
    apply bound
    have sub : nbr c X h i ⊆ X := fun {_} m => ((mem_nbr cl.nd).mp m).1
    refine ⟨nbr_nd cl.nd,fun _ m => cl.small _ (sub m),?_⟩
    exact fun x hx y hy ne => rest _ (cl.edge _ (sub hx) _ (sub hy) ne)
      (fun eq => no ⟨_,hx,_,hy,ne,eq⟩)
  obtain ⟨mx,nx,ex⟩ := (mem_nbr cl.nd).mp hx
  obtain ⟨my,ny,ey⟩ := (mem_nbr cl.nd).mp hy
  have sub : [h,x,y] ⊆ X := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  refine ⟨[h,x,y],sub,by simp,⟨by simp [nx,ny,ne],fun _ m => cl.small _ (sub m),?_⟩,rfl⟩
  have rx := (back s (cl.small _ hh) (cl.small _ mx) nx).trans ex
  have ry := (back s (cl.small _ hh) (cl.small _ my) ny).trans ey
  have re := (back s (cl.small _ mx) (cl.small _ my) ne).trans e
  intro a ha b hb ab
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb ⊢
  grind

end ClassicalSchur.Coupled
