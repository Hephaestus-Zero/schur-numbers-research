/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Tight
import Residues.Outside
import Residues.Rules

/-! # At least 138 covered residues with a small second class

Two different shifts cannot both be the involution. This saves two
witnesses first, and four after using the original witnesses in A.
-/

namespace ClassicalSchur.Residues.Threshold
open scoped Classical
noncomputable section

variable {A B C Z H : Family} {n : Nat} {s : R}

private theorem arithmetic {k c : Nat} (small : k ≤ 21) (few : c ≤ 40)
    (cap : k*c ≤ 720) (eq : k*c = 720 → s = 91) :
    k + c ≤ 58 ∧ (s ≠ 91 → k + c ≤ 57) := by
  have rule (j : Nat) (p : j ≤ k) := Nat.le_trans (Nat.mul_le_mul_right c p) cap
  by_cases e : k ≤ 17
  · omega
  by_cases e : k = 18
  · subst k
    refine ⟨by omega,?_⟩
    intro ne
    have lt : c ≠ 40 := fun p => ne (eq (by rw [p]))
    omega
  have := rule 19 (by omega)
  by_cases e : k = 19
  · omega
  have := rule 20 (by omega)
  by_cases e : k = 20
  · omega
  have := rule 21 (by omega)
  omega

theorem intersection (g : Geometry A B C n) (s : R) :
    let k := size (both A (shift B s))
    k ≤ 21 ∧ k * size C ≤ 720 ∧ (k * size C = 720 → s = 91) :=
  ⟨(g.third _ (inside.sub fun _ h => h.1)
    ((inside.sub fun _ h => h.2).trans ((inside.self B).shifted s))).1,
    Tight.intersections g.aa.1 g.bb.1 g.ab g.bc g.ca g.four s⟩

private theorem price (g : Geometry A B C n) (few : size C ≤ 40) (s : R) :
    size (both (shift B s) A) + size C ≤ 58 ∧
      (s ≠ 91 → size (both (shift B s) A) + size C ≤ 57) := by
  have eq : both (shift B s) A = both A (shift B s) := by
    funext x
    exact propext And.comm
  rw [eq]
  obtain ⟨u,v,w⟩ := intersection g s
  exact arithmetic u few v w

theorem holes (g : Geometry A B C n) (m : System A B C H)
    (dense : 138 ≤ n) (b : size B ≤ 40) (c : size C ≤ 40)
    (e : gap A s) :
    22 ≤ size (both (shift A s) H) ∧ (s ≠ 91 → 24 ≤ size (both (shift A s) H)) := by
  have cov (x : R) (h : shift A s x) : H x ∨ C x ∨ B x := by
    rcases m.cover x with u|u|u|u
    · exact .inl u
    · exact False.elim (e ⟨_,u,h⟩)
    · exact .inr (.inr u)
    · exact .inr (.inl u)
  have l := size_cover cov
  rw [size_shift] at l
  have v := price g.swap c s
  have u := price g.turn.turn b s
  have t := g.covered
  refine ⟨by omega,?_⟩
  intro ne
  have p := u.2 ne
  have q := v.2 ne
  omega

private theorem common (s d : R) (H A : Family) :
    size (both (shift A s) H) + size (both (shift A (s+d)) H) ≤
      size H + size (both A (shift A d)) := by
  have k := overlap (H:=H) (X:=shift A s) (Y:=shift A (s+d))
  have t : size (both (both (shift A s) (shift A (s+d))) H) ≤
      size (both (shift A s) (shift A (s+d))) := size_mono fun _ h => h.1
  have f : both (shift A s) (shift A (s+d)) = shift (both A (shift A d)) s := by
    funext i
    simp only [both,shift,plus_assoc]
  have eq := (congrArg size f).trans (size_shift _ s)
  omega

theorem large_gap (g : Geometry A B C n) (dense : 138 ≤ n)
    (b : size B ≤ 40) (c : size C ≤ 40) :
    58 ≤ size A ∧ inside (gap A) A ∧ sparse (gap A) ∧ thick (gap A) := by
  obtain ⟨H,m,len⟩ := g.holes
  have t := g.covered
  have big : 58 ≤ size A := by omega
  have sub := gap_in m.fa
  have inc : inside (gap A) A := by
    rintro d ⟨x,u,v⟩
    by_cases z : d = 0
    · subst d
      obtain ⟨a,h⟩ := of_pos (S:=A) (by omega)
      exact ⟨a,h,by simpa only [Fin.add_zero] using h⟩
    have p := holes g m dense b c u
    have q := holes g m dense b c v
    have h := common x d H A
    have ne : x ≠ x+d := by
      intro eq
      apply z
      have w := congrArg (fun t => -x+t) eq
      simp only [← plus_assoc,neg_plus,Fin.zero_add] at w
      exact w.symm
    by_cases k : x = 91
    · have w := q.2 (fun e => ne (k.trans e.symm))
      exact of_pos (S:=both A (shift A d)) (by omega)
    · have w := p.2 k
      exact of_pos (S:=both A (shift A d)) (by omega)
  refine ⟨big,inc,fun s hs x hx hy => hs (inc _ ⟨x,hx,hy⟩),?_⟩
  intro d missed
  obtain ⟨x,u,v⟩ := (show diff A d from Classical.byContradiction missed)
  have p := (holes g m dense b c (sub _ u)).2 (fun e => g.aa.2.2.2 (e ▸ u))
  have q := (holes g m dense b c (sub _ v)).2 (fun e => g.aa.2.2.2 (e ▸ v))
  have h := common x d H A
  exact Nat.le_trans (show 4 ≤ size (both A (shift A d)) by omega)
    (size_mono fun y k => ⟨sub y k.1,sub _ k.2⟩)


/-- Only the large thick patterns (at least 58 residues) are needed. -/
def LargeCover : Prop := ∀ Z : Family, symm Z → sparse Z → evenSite Z →
    58 ≤ size Z → thick Z → ∃ cost : R → Nat,
      (∀ s, s ≠ 0 → ∃ L, covers Z s L ∧ 4*L.length ≤ cost s) ∧
        total cost + 40*size Z < 40*98

theorem product (g : Geometry A B C n) (sub : ∀ x, A x → Z x)
    (dense : 138 ≤ n) (b : size B ≤ 40) (c : size C ≤ 40) :
    40*98 ≤ size (outside B Z) * size (outside C Z) + 40*size Z := by
  have u := include_three g sub
  have v := split_count B Z
  have w := split_count C Z
  have := g.covered
  have l : 138 ≤ size Z + size (outside B Z) + size (outside C Z) := by omega
  have k (x y : Nat) (p : x ≤ 40) (q : y ≤ 40) :
      40*x + 40*y ≤ x*y + 40*40 := by
    have z := Nat.mul_le_mul_right (40-y) p
    rw [Nat.mul_sub,Nat.mul_sub] at z
    have le := Nat.mul_le_mul_left x q
    have le' := Nat.mul_le_mul_left 40 q
    rw [Nat.mul_comm x 40] at z le
    omega
  have := k (size (outside B Z)) (size (outside C Z)) (by omega) (by omega)
  omega

theorem small_second (checked : LargeCover) (g : Geometry A B C n)
    (dense : 138 ≤ n) (b : size B ≤ 40) (c : size C ≤ 40) : False := by
  obtain ⟨large,inc,sp,th⟩ := large_gap g dense b c
  have sub := gap_in g.aa.2.1
  obtain ⟨x,hx,e⟩ := g.has_even_of (by omega) (by omega)
  obtain ⟨cost,lists,less⟩ := checked (gap A) (gap_symm A) sp ⟨x,sub _ hx,e⟩
    (Nat.le_trans large (size_mono sub)) th
  have := double_cover g inc lists
  have := product g sub dense b c
  omega

/-- The remaining search must keep an all-odd second class. -/
def Balanced (k : Nat) : Prop :=
  ∀ L M K : List Nat, L.Nodup → M.Nodup → K.Nodup →
    short L → short M → short K →
    21 ≤ M.length → K.length ≤ M.length → M.length ≤ L.length →
    L.length + M.length + K.length = k →
    evenSite (signed L) →
    ¬Geometry (signed L) (signed M) (signed K) (2*k)

theorem finish {k : Nat} (dense : 69 ≤ k) (small : LargeCover) (balanced : Balanced k)
    (g : Geometry A B C (2*k)) : False := by
  obtain ⟨X,Y,Z,h,zy,yx⟩ := g.sorted
  by_cases e : size Y ≤ 40
  · exact small_second small h (by omega) e (by omega)
  obtain ⟨L,l,sl,lx,sx⟩ := sign_count h.aa
  obtain ⟨M,m,sm,my,sy⟩ := sign_count h.bb
  obtain ⟨K,j,sk,kz,sz⟩ := sign_count h.cc
  have total := h.covered
  subst X Y Z
  exact balanced L M K l m j sl sm sk (by omega) (by omega) (by omega) (by omega)
    (h.has_even_of (by omega) (by omega)) h

theorem deficit {k : Nat} (dense : 69 ≤ k) (covers_ok : LargeCover) (verified : Balanced k)
    {w : Word} (pr : Proper 546 w) (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    91 ≤ (noncentral w).length + k := by
  apply Classical.byContradiction
  intro few
  obtain ⟨_,_,_,g⟩ := trim_to (k:=k) pr ha hb (by omega)
  exact finish dense covers_ok verified g

theorem twenty_one (small : LargeCover) (balanced : Balanced 70)
    {w : Word} (pr : Proper 546 w) (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    21 ≤ (noncentral w).length := by
  have := deficit (by decide) small balanced pr ha hb
  omega

theorem twenty_two (small : LargeCover) (balanced : Balanced 69)
    {w : Word} (pr : Proper 546 w) (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546) :
    22 ≤ (noncentral w).length := by
  have := deficit (by decide) small balanced pr ha hb
  omega

end
end ClassicalSchur.Residues.Threshold
