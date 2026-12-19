/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.ThreeShifts

/-! # At 68 signs the second class needs at least 20 signs

The finite premise classifies the large difference complements only.
This file does not assert that the balanced case is impossible.
-/

namespace ClassicalSchur.Residues.Border
open scoped Classical
noncomputable section

variable {A B C Z H : Family} {s : R}

/-- Every missing element is witnessed by two noncentral points. Two
representations suffice because the witnesses come from A itself. -/
def stable (Z : Family) := ∀ d, ¬ Z d →
    2 ≤ size (both Z (shift Z d)) ∧
    ∃ x, Z x ∧ Z (x+d) ∧ x ≠ 91 ∧ x+d ≠ 91

/-- Externally enumerable premise on Z alone. -/
def Catalogue : Prop := ∀ Z : Family, symm Z → sparse Z → evenSite Z →
    60 ≤ size Z → stable Z →
    (size Z = 60 ∧ ∃ p q r v d e f, ThreeShifts.Certificate Z p q r v d e f) ∨
    ∃ cost : R → Nat,
      (∀ s, s ≠ 0 → ∃ L, covers Z s L ∧ 4*L.length ≤ cost s) ∧
      ((size Z = 63 ∧ total cost ≤ 1336) ∨ (size Z = 65 ∧ total cost ≤ 1240))

private theorem arithmetic {k c : Nat} (small : k ≤ 21) (few : c ≤ 38)
    (cap : k*c ≤ 720) : k + c ≤ 56 := by
  have rule (j : Nat) (p : j ≤ k) := Nat.le_trans (Nat.mul_le_mul_right c p) cap
  by_cases e : k ≤ 18
  · omega
  have := rule 19 (by omega)
  by_cases e : k = 19
  · omega
  have := rule 20 (by omega)
  by_cases e : k = 20
  · omega
  have := rule 21 (by omega)
  omega

private theorem price (g : Geometry A B C 136) (few : size C ≤ 38) (s : R) :
    size (both (shift B s) A) + size C ≤ 56 := by
  have eq : both (shift B s) A = both A (shift B s) := by
    funext x
    exact propext And.comm
  rw [eq]
  obtain ⟨u,v,_⟩ := Threshold.intersection g s
  exact arithmetic u few v

theorem holes (g : Geometry A B C 136) (m : System A B C H)
    (b : size B ≤ 38) (c : size C ≤ 38) (e : gap A s) :
    24 ≤ size (both (shift A s) H) := by
  have cov (x : R) (h : shift A s x) : H x ∨ C x ∨ B x := by
    rcases m.cover x with u|u|u|u
    · exact .inl u
    · exact False.elim (e ⟨_,u,h⟩)
    · exact .inr (.inr u)
    · exact .inr (.inl u)
  have l := size_cover cov
  rw [size_shift] at l
  have := price g.swap c s
  have := price g.turn.turn b s
  have := g.covered
  omega

theorem large_gap (g : Geometry A B C 136) (b : size B ≤ 38) (c : size C ≤ 38) :
    60 ≤ size A ∧ inside (gap A) A ∧ sparse (gap A) ∧ stable (gap A) := by
  obtain ⟨H,m,len⟩ := g.holes
  have t := g.covered
  have big : 60 ≤ size A := by omega
  have sub := gap_in g.aa.2.1
  have many (d x : R) (u : gap A x) (v : gap A (x+d)) :
      2 ≤ size (both A (shift A d)) := by
    have p := holes g m b c u
    have q := holes g m b c v
    have k := overlap (H:=H) (X:=shift A x) (Y:=shift A (x+d))
    have l : size (both (both (shift A x) (shift A (x+d))) H) ≤
        size (both (shift A x) (shift A (x+d))) := size_mono fun _ h => h.1
    have f : both (shift A x) (shift A (x+d)) = shift (both A (shift A d)) x := by
      funext i
      simp only [both,shift,plus_assoc]
    have eq := (congrArg size f).trans (size_shift _ x)
    omega
  have inc : inside (gap A) A := by
    rintro d ⟨x,u,v⟩
    exact of_pos (S:=both A (shift A d)) (Nat.lt_of_lt_of_le (by decide) (many d x u v))
  refine ⟨big,inc,fun s hs x hx hy => hs (inc _ ⟨x,hx,hy⟩),?_⟩
  intro d missing
  obtain ⟨x,u,v⟩ := (show diff A d from Classical.byContradiction missing)
  refine ⟨Nat.le_trans (many _ _ (sub _ u) (sub _ v))
    (size_mono fun y k => ⟨sub y k.1,sub _ k.2⟩),x,sub _ u,sub _ v,?_,?_⟩
  · exact fun e => g.aa.2.2.2 (e ▸ u)
  · exact fun e => g.aa.2.2.2 (e ▸ v)

private theorem parity (S : Family) (h : classSet S) (z : symm Z) :
    ∃ i, size (outside S Z) = 2*i := by
  have cls : classSet (outside S Z) :=
    ⟨fun x k => ⟨h.1 x k.1,fun v => k.2 (by simpa only [neg_neg_R] using z _ v)⟩,
      fun _ i _ j u => h.2.1 _ i.1 _ j.1 u.1,
      fun k => h.2.2.1 k.1,fun k => h.2.2.2 k.1⟩
  obtain ⟨L,_,_,_,eq⟩ := sign_count cls
  exact ⟨L.length,eq⟩

theorem cover_case (g : Geometry A B C 136) (b : size B ≤ 38) (c : size C ≤ 38)
    (sub : ∀ x, A x → Z x) (z : symm Z) (inc : inside Z A) {cost : R → Nat}
    (lists : ∀ s, s ≠ 0 → ∃ L, covers Z s L ∧ 4*L.length ≤ cost s)
    (prices : (size Z = 63 ∧ total cost ≤ 1336) ∨ (size Z = 65 ∧ total cost ≤ 1240)) :
    False := by
  obtain ⟨i,hi⟩ := parity B g.bb z
  obtain ⟨j,hj⟩ := parity C g.cc z
  have := include_three g sub
  have := split_count B Z
  have := split_count C Z
  have := g.covered
  have u := double_cover g inc lists
  have h (x y : Nat) (p : x ≤ 38) (q : y ≤ 38) :
      38*x + 38*y ≤ x*y + 38*38 := by
    have w := Nat.mul_le_mul_right (38-y) p
    rw [Nat.mul_sub,Nat.mul_sub] at w
    have le := Nat.mul_le_mul_left x q
    have le' := Nat.mul_le_mul_left 38 q
    rw [Nat.mul_comm x 38] at w le
    omega
  have := h (size (outside B Z)) (size (outside C Z)) (by omega) (by omega)
  omega

theorem small_second (checked : Catalogue) (g : Geometry A B C 136)
    (b : size B ≤ 38) (c : size C ≤ 38) : False := by
  obtain ⟨big,inc,sp,st⟩ := large_gap g b c
  have sub := gap_in g.aa.2.1
  obtain ⟨x,hx,ev⟩ := g.has_even_of (by decide) (by omega)
  have less := size_mono sub
  rcases checked (gap A) (gap_symm A) sp ⟨x,sub _ hx,ev⟩ (by omega) st with
      ⟨sz,p,q,r,v,d,e,f,h⟩ | ⟨cost,lists,prices⟩
  · have eq : gap A = A := by
      have t := split_count (gap A) A
      have u : size A ≤ size (both (gap A) A) := size_mono fun _ k => ⟨sub _ k,k⟩
      funext y
      apply propext
      refine ⟨fun m => Classical.byContradiction (fun k => ?_),sub _⟩
      have one : 1 ≤ size (outside (gap A) A) := by
        rw [← one_point y]
        exact size_mono (S:=fun i => i = y) (fun i w => w.symm ▸ (show outside (gap A) A y from ⟨m,k⟩))
      omega
    rw [eq] at h
    have := g.covered
    exact ThreeShifts.exclude g (by omega) (by omega) h
  · exact cover_case g b c sub (gap_symm A) inc lists prices

theorem second_at_least_twenty (checked : Catalogue) (g : Geometry A B C 136)
    (sorted : size C ≤ size B) : 40 ≤ size B := by
  obtain ⟨_,_,_,_,eq⟩ := sign_count g.bb
  by_cases b : size B ≤ 38
  · exact False.elim (small_second checked g b (by omega))
  omega

end
end ClassicalSchur.Residues.Border
