/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Signs

/-! # Large difference complements and the odd case -/

namespace ClassicalSchur.Residues
open scoped Classical
noncomputable section

def gap (A : Family) : Family := fun d => ¬diff A d

def thick (A : Family) := ∀ d, ¬A d → 4 ≤ size (both A (shift A d))

variable {A B C H S T : Family} {p q r : Nat}

theorem pairCap.flip (h : pairCap A B C) : pairCap B A C :=
  fun X u v => h X v u

theorem Geometry.swap {n : Nat} (g : Geometry A B C n) : Geometry B A C n where
  aa := g.bb
  bb := g.aa
  cc := g.cc
  ab x u v := g.ab x v u
  bc x u v := g.ca x v u
  ca x u v := g.bc x v u
  first := g.second.flip
  second := g.first.flip
  third := g.third.flip
  four X v u z := g.four X u v z
  covered := by have := g.covered; omega

theorem Geometry.sorted {n : Nat} (g : Geometry A B C n) :
    ∃ X Y Z, Geometry X Y Z n ∧ size Z ≤ size Y ∧ size Y ≤ size X := by
  by_cases ab : size B ≤ size A
  · by_cases bc : size C ≤ size B
    · exact ⟨_,_,_,g,bc,ab⟩
    by_cases ac : size C ≤ size A
    · exact ⟨_,_,_,g.turn.turn.swap,by omega,ac⟩
    · exact ⟨_,_,_,g.turn.turn,by omega,by omega⟩
  · by_cases ca : size C ≤ size A
    · exact ⟨_,_,_,g.swap,ca,by omega⟩
    by_cases cb : size C ≤ size B
    · exact ⟨_,_,_,g.turn,by omega,cb⟩
    · exact ⟨_,_,_,g.turn.swap,by omega,by omega⟩

theorem incl_overlap (a : ∀ x, A x → S x) (b : ∀ x, B x → S x) :
    size A + size B ≤ size S + size (both A B) := by
  have h := overlap (X:=A) (Y:=B) (H:=S)
  rw [show both A S = A by funext x; exact propext ⟨And.left,fun m => ⟨m,a _ m⟩⟩,
      show both B S = B by funext x; exact propext ⟨And.left,fun m => ⟨m,b _ m⟩⟩] at h
  have le : size (both (both A B) S) ≤ size (both A B) := size_mono fun _ m => m.1
  omega

theorem even_count : size (fun x => x.val % 2 = 0) = 91 := by
  let E : Family := fun x => x.val % 2 = 0
  have h (x : R) : hit (E x) + hit (shift E 1 x) = 1 := by
    unfold hit shift E
    simp only [Fin.val_add,Fin.val_one]
    split <;> split <;> omega
  have s : size E + size (shift E 1) = 182 := by
    unfold size
    rw [← total_add]
    simp only [h,total_const]
  rw [size_shift] at s
  change size E = 91
  omega

def evens : Family := fun x => x.val % 2 = 0

private theorem odd_diff (big : 46 ≤ size A) (all : ¬evenSite A) : inside evens A := by
  rintro d ⟨x,hx,hy⟩
  have odd (v : R) (m : A v) : v.val % 2 ≠ 0 := fun e => all ⟨_,m,e⟩
  have f (x : R) : hit (evens x) + hit (¬evens x) = 1 := by
    by_cases e : evens x <;> simp [hit,e]
  have count : size evens + size (fun x => ¬evens x) = 182 := by
    unfold size
    rw [← total_add]
    simp only [f,total_const]
  have le := incl_overlap (S:=fun x => ¬evens x) (A:=A) (B:=shift A d) odd (by
    intro v m
    have e := odd (v+d) m
    unfold evens at hx hy ⊢
    simp only [Fin.val_add] at hy e
    omega)
  have eq : size evens = 91 := even_count
  rw [size_shift] at le
  exact of_pos (S:=both A (shift A d)) (by omega)

theorem Geometry.has_even_of {k : Nat} (g : Geometry A B C k)
    (dense : 134 ≤ k) (big : 46 ≤ size A) : evenSite A := by
  apply Classical.byContradiction
  intro all
  obtain ⟨H,m,n⟩ := g.holes
  have inA := odd_diff big all
  have cov : ∀ x, evens x → H x ∨ B x ∨ C x := by
    intro x hx
    rcases m.cover x with h|h|h|h
    · exact .inl h
    · exact False.elim (all ⟨_,h,hx⟩)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have u := (g.third (both evens B)
    ((inside.sub (fun _ m => m.1)).trans inA) (inside.sub fun _ m => m.2)).1
  have v := (g.second (both evens C)
    (inside.sub fun _ m => m.2) ((inside.sub (fun _ m => m.1)).trans inA)).1
  have t := size_cover cov
  have y : size (both evens H) ≤ size H := size_mono fun _ h => h.2
  have e : size evens = 91 := even_count
  omega

theorem Geometry.has_even (g : Geometry A B C) (big : 46 ≤ size A) : evenSite A :=
  g.has_even_of (by decide) big

theorem peak_count (m : pairCap B C A) : ∃ p, Peak B C p ∧ p * size A ≤ 728 := by
  have bound (u v : R) := m (joint B C u v)
    ((inside.sub (fun _ h => h.1)).trans ((inside.self B).shifted u))
    ((inside.sub (fun _ h => h.2)).trans ((inside.self C).shifted v))
  obtain ⟨p,h⟩ := peak_exists (B:=C) (A:=B) (fun u v => (bound u v).1)
  obtain ⟨u,v,e⟩ := h.atPeak
  exact ⟨p,h,by rw [← e]; exact (bound u v).2⟩

theorem gap_symm (A : Family) : symm (gap A) := by
  rintro s h ⟨v,hv,ht⟩
  exact h ⟨v + -s,ht,by rw [plus_assoc,neg_plus,Fin.add_zero]; exact hv⟩

theorem gap_in (s : sparse A) : ∀ x, A x → gap A x := by
  rintro x h ⟨a,b,c⟩
  exact s x h a b c

private theorem local_gap (m : System A B C H) (qb : Peak C A q) (rc : Peak A B r)
    {d : R} (e : gap A d) : size A ≤ size (both (shift A d) H) + q + r := by
  have cov (x : R) (h : shift A d x) : H x ∨ C x ∨ B x := by
    rcases m.cover x with u|u|u|u
    · exact .inl u
    · exact False.elim (e ⟨_,u,h⟩)
    · exact .inr (.inr u)
    · exact .inr (.inl u)
  have u : size (both (shift A d) C) ≤ q := by
    simpa only [joint,show shift C 0 = C by funext x; simp [shift]] using qb.rev.le d 0
  have v : size (both (shift A d) B) ≤ r := by
    simpa only [joint,show shift B 0 = B by funext x; simp [shift]] using rc.le d 0
  have b := size_cover cov
  rw [size_shift] at b
  omega

/-- Two translates indexed by the gap both place many points in H.
The overlap gives a lower bound on a specified difference count. -/
theorem representations (m : System A B C H) (qb : Peak C A q) (rc : Peak A B r)
    {d : R} (e : diff (gap A) d) :
    2*size A ≤ size (both A (shift A d)) + size H + 2*q + 2*r := by
  obtain ⟨x,u,v⟩ := e
  have a := local_gap m qb rc u
  have b := local_gap m qb rc v
  have k := overlap (H:=H) (X:=shift A x) (Y:=shift A (x+d))
  have t : size (both (both (shift A x) (shift A (x+d))) H) ≤
      size (both (shift A x) (shift A (x+d))) := size_mono fun _ h => h.1
  have f : both (shift A x) (shift A (x+d)) = shift (both A (shift A d)) x := by
    funext i
    simp only [both,shift,plus_assoc]
  have eq := (congrArg size f).trans (size_shift _ x)
  omega

theorem gap_rule (m : System A B C H) (qb : Peak C A q) (rc : Peak A B r)
    {k : Nat} (pos : 1 ≤ k) (level : size H + 2*q + 2*r + k ≤ 2*size A) :
    inside (gap A) A ∧ sparse (gap A) ∧
      ∀ d, ¬gap A d → k ≤ size (both (gap A) (shift (gap A) d)) := by
  have next (d : R) (e : diff (gap A) d) : k ≤ size (both A (shift A d)) := by
    have := representations m qb rc e
    omega
  have inc : inside (gap A) A := fun d h => of_pos (S:=both A (shift A d))
    (Nat.le_trans pos (next d h))
  have sub := gap_in m.fa
  refine ⟨inc,fun s hs x hx hy => hs (inc _ ⟨x,hx,hy⟩),?_⟩
  intro d h
  have t : diff A d := Classical.byContradiction h
  exact Nat.le_trans (next d (inside.sub sub d t))
    (size_mono fun x u => ⟨sub x u.1,sub _ u.2⟩)

private theorem one_cap {a b p : Nat} (big : 54 ≤ a) (s : 98 ≤ a+b)
    (l : p ≤ 21) (m : p*b ≤ 728) : 2*p+22 ≤ a := by
  have rule (j : Nat) (le : j ≤ p) := Nat.le_trans (Nat.mul_le_mul_right b le) m
  by_cases t : p ≤ 16
  · omega
  have h := rule 17 (by omega)
  by_cases t : p ≤ 17
  · omega
  have h := rule 18 (by omega)
  by_cases t : p ≤ 18
  · omega
  have h := rule 19 (by omega)
  by_cases t : p ≤ 19
  · omega
  have h := rule 20 (by omega)
  by_cases t : p ≤ 20
  · omega
  have h := rule 21 (by omega)
  omega

theorem Geometry.large_gap (g : Geometry A B C) (b : size B ≤ 44) (c : size C ≤ 44) :
    54 ≤ size A ∧ inside (gap A) A ∧ sparse (gap A) ∧ thick (gap A) := by
  obtain ⟨H,m,len⟩ := g.holes
  obtain ⟨q,qb,bq⟩ := peak_count g.second
  obtain ⟨r,rc,cr⟩ := peak_count g.third
  have t := g.covered
  have u := one_cap (a:=size A) (by omega) (by omega) qb.small bq
  have v := one_cap (a:=size A) (by omega) (by omega) rc.small cr
  exact ⟨by omega,gap_rule m qb rc (k:=4) (by decide) (by omega)⟩

end
end ClassicalSchur.Residues
