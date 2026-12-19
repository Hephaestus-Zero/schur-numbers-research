/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Signs

/-! # Two missing translates and the equality case

For X = A ∩ (B − s) the translates of C by 0 and s miss X. At
equality in the remaining 180 four-point bounds, the sets X and
Y = B ∩ (A − s) alternate along s, so 2s preserves X.
-/

namespace ClassicalSchur.Residues.Tight
open scoped Classical
noncomputable section

variable {A B C X Y : Family} {s : R}

private theorem pick (f : R → Nat) (s : R) :
    total (fun t => hit (t = s) * f t) = f s := by
  have eq : (fun t => hit (t = s) * f t) = (fun t => hit (t = s) * f s) := by
    funext t
    by_cases h : t = s
    · rw [h]
    · rw [no h,Nat.zero_mul,Nat.zero_mul]
  rw [eq,total_mul,one_point,Nat.one_mul]

private theorem reflect (f : R → Nat) :
    total (fun x => f (-x)) = total f := by
  have eq : (fun x => f (-x)) = (fun x => total (fun y => hit (y = -x) * f y)) :=
    funext fun x => (pick f (-x)).symm
  rw [eq,total_swap (fun x y => hit (y = -x) * f y)]
  apply congrArg total
  funext y
  have e : (fun x => hit (y = -x) * f y) = (fun x => hit (x = -y) * f y) := by
    funext x
    have h : y = -x ↔ x = -y := by
      constructor
      · intro a; rw [a,neg_neg_R]
      · intro a; rw [a,neg_neg_R]
    rw [h]
  rw [e,total_mul,one_point,Nat.one_mul]

private theorem rev_size (a : symm A) (b : symm B) (s : R) :
    size (both A (shift B s)) = size (both B (shift A s)) := by
  have rev {S : Family} (e : symm S) (x : R) : S (-x) ↔ S x :=
    ⟨fun h => by simpa only [neg_neg_R] using e _ h,e _⟩
  let Y := both B (shift A s)
  have eq : (fun x => hit (both A (shift B s) x)) =
      (fun x => hit (Y (-(x+s)))) := by
    funext x
    have h : -(x+s)+s = -x := by
      apply Fin.ext
      simp only [Fin.val_add,Fin.neg_def]
      omega
    simp only [Y,both,shift,h,rev a,rev b,And.comm]
  unfold size
  rw [eq,total_shift (fun x => hit (Y (-x))) s]
  exact reflect (fun x => hit (Y x))

/-- Equality between a sum and a pointwise upper bound forces equality
at every residue. -/
private theorem every {f : R → Nat} (ub : ∀ t, f t ≤ 4)
    (eq : total f = 728) (t : R) : f t = 4 := by
  apply Classical.byContradiction
  intro bad
  have le : total (fun x => f x + hit (x = t)) ≤ total (fun _ => 4) := by
    apply total_mono
    intro x
    by_cases h : x = t
    · subst x
      have := ub t
      rw [yes rfl]
      omega
    · rw [no h,Nat.add_zero]; exact ub x
  rw [total_add,one_point,total_const] at le
  omega

def row (X C : Family) (t : R) := size (both X (shift C t))

def allowance (s t : R) := hit (t = 0) * 4 + hit (t = s) * 4

theorem row_bound (bc : separate B C) (ca : separate C A)
    (cap : ∀ t, row (both A (shift B s)) C t ≤ 4) (ne : s ≠ 0) (t : R) :
    row (both A (shift B s)) C t + allowance s t ≤ 4 := by
  unfold allowance
  by_cases z : t = 0
  · subst t
    have zero : row (both A (shift B s)) C 0 = 0 := by
      refine size_zero ?_
      rintro x ⟨⟨u,_⟩,v⟩
      exact ca x (by simpa only [shift,Fin.add_zero] using v) u
    rw [zero,yes rfl,no (Ne.symm ne)]; decide
  by_cases h : t = s
  · subst t
    have zero : row (both A (shift B s)) C s = 0 := by
      refine size_zero ?_
      rintro x ⟨⟨_,u⟩,v⟩
      exact bc _ u v
    rw [zero,no ne,yes rfl]; decide
  rw [no z,no h,Nat.zero_mul,Nat.add_zero]
  exact cap t

private theorem sum_rows (X C : Family) (s : R) :
    total (fun t => row X C t + allowance s t) = size X * size C + 8 := by
  unfold row allowance
  rw [total_add,incidences,total_add,total_mul,total_mul,one_point,one_point]


/-- The two empty translates cost eight incidences. -/
theorem capacity (ab : separate A B) (bc : separate B C) (ca : separate C A)
    (cap : ∀ t, row (both A (shift B s)) C t ≤ 4) :
    size (both A (shift B s)) * size C ≤ 720 := by
  by_cases z : s = 0
  · subst s
    have empty : size (both A (shift B 0)) = 0 := by
      refine size_zero ?_
      rintro x ⟨u,v⟩
      exact ab x u (by simpa only [shift,Fin.add_zero] using v)
    rw [empty,Nat.zero_mul]
    decide
  have ub := total_mono (row_bound bc ca cap z)
  rw [sum_rows,total_const] at ub
  omega

private theorem tight (bc : separate B C) (ca : separate C A)
    (cap : ∀ t, row (both A (shift B s)) C t ≤ 4) (ne : s ≠ 0)
    (eq : size (both A (shift B s)) * size C = 720) :
    ∀ t, row (both A (shift B s)) C t + allowance s t = 4 := by
  apply every (row_bound bc ca cap ne)
  rw [sum_rows,eq]

private theorem exchange (X Y C : Family) (v : R) :
    total (fun x => hit (X x) * row Y C (x+v)) =
    total (fun y => hit (Y y) * row X C (y+v)) := by
  have write (U V : Family) :
      (fun x => hit (U x) * row V C (x+v)) =
        (fun x => total (fun y => hit (U x ∧ V y ∧ C (y+(x+v))))) := by
    funext x
    by_cases h : U x
    · simp only [row,size,both,shift,h,true_and,yes,Nat.one_mul]
    · simp [h,hit,total_const]
  rw [write X Y,write Y X,total_swap (fun x y => hit (X x ∧ Y y ∧ C (y+(x+v))))]
  apply congrArg total
  funext y
  apply congrArg total
  funext x
  rw [← plus_assoc,plus_comm y x,plus_assoc,and_left_comm]

private theorem count_at (full : ∀ t, row Y C t + allowance s t = 4) (X : Family) (z : R) :
    total (fun x => hit (X x) * row Y C (x + -z)) +
    (hit (X z) + hit (X (z+s))) * 4 = size X * 4 := by
  have eq (t x : R) : x + -z = t ↔ x = z+t := by
    constructor
    · intro e; rw [← e, ← plus_assoc,plus_comm z x,plus_assoc,plus_neg,Fin.add_zero]
    · intro e; rw [e,plus_comm z,plus_assoc,plus_neg,Fin.add_zero]
  have aux (x : R) :
      hit (X x) * row Y C (x + -z) +
      (hit (x = z) * hit (X x) + hit (x = z+s) * hit (X x)) * 4 =
        hit (X x) * 4 := by
    have r := full (x + -z)
    unfold allowance at r
    rw [eq,eq,Fin.add_zero] at r
    by_cases h : X x
    · simp only [yes h,Nat.one_mul,Nat.mul_one,Nat.add_mul]
      exact r
    · simp only [no h,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]
  have t := congrArg total (funext aux)
  rw [total_add,total_mul,total_add,pick,pick,total_mul] at t
  exact t


/-- Summing the point coordinates of a translation-invariant set
gives its order constraint without any choice of orbit representatives. -/
theorem period (X : Family) (d : R) (inv : ∀ x, X x ↔ X (x+d)) :
    ∃ k, size X * d.val = k * 182 := by
  let f (x : R) := hit (X x) * x.val
  let carries (x : R) := hit (X x ∧ 182 ≤ x.val+d.val)
  have eq (x : R) :
      f x + hit (X x) * d.val = f (x+d) + carries x * 182 := by
    unfold f carries
    rw [← inv x]
    by_cases h : X x
    · simp only [h,true_and,yes True.intro,Nat.one_mul,Fin.val_add]
      by_cases le : 182 ≤ x.val + d.val
      · rw [yes le]; omega
      · rw [no le]; omega
    · simp [h,hit]
  have t := congrArg total (funext eq)
  rw [total_add,total_mul,total_add,total_shift,total_mul] at t
  exact ⟨total carries,Nat.add_left_cancel t⟩

theorem alternating (sep : separate X Y) (n : size X = size Y)
    (fx : ∀ t, row X C t + allowance s t = 4)
    (fy : ∀ t, row Y C t + allowance s t = 4) (z : R) :
    X z ↔ X (z+(s+s)) := by
  have flip (t : R) : hit (X t) + hit (X (t+s)) = hit (Y t) + hit (Y (t+s)) := by
    have a := count_at fy X t
    have b := count_at fx Y t
    rw [exchange X Y C, n] at a
    omega
  have p (t : R) : X t ↔ Y (t+s) := by
    have h := flip t
    constructor
    · intro l
      rw [yes l,no (sep _ l)] at h
      apply Classical.byContradiction
      intro bad
      rw [no bad] at h
      omega
    · intro r
      rw [yes r,no (fun x => sep _ x r)] at h
      apply Classical.byContradiction
      intro bad
      rw [no bad] at h
      omega
  rw [← plus_assoc,p z]
  have h := flip (z+s)
  constructor
  · intro l
    rw [yes l,no (fun x => sep _ x l)] at h
    apply Classical.byContradiction
    intro bad
    rw [no bad] at h
    omega
  · intro r
    rw [yes r,no (sep _ r)] at h
    apply Classical.byContradiction
    intro bad
    rw [no bad] at h
    omega

/-- At the extremal product the signed displacement is the involution. -/
theorem equality (a : symm A) (b : symm B) (ab : separate A B)
    (bc : separate B C) (ca : separate C A)
    (cap : ∀ t, row (both A (shift B s)) C t ≤ 4)
    (rev : ∀ t, row (both B (shift A s)) C t ≤ 4)
    (eq : size (both A (shift B s)) * size C = 720) : s = 91 := by
  have ne : s ≠ 0 := by
    rintro rfl
    have z : size (both A (shift B 0)) = 0 := by
      refine size_zero ?_
      rintro x ⟨u,v⟩
      exact ab x u (by simpa only [shift,Fin.add_zero] using v)
    rw [z,Nat.zero_mul] at eq
    contradiction
  have n := rev_size a b s
  have fx := tight bc ca cap ne eq
  have swap_eq : size (both B (shift A s)) * size C = 720 := by rw [← n,eq]
  have fy := tight (A:=B) (B:=A) (C:=C) (fun _ u v => ca _ v u)
    (fun _ u v => bc _ v u) rev ne swap_eq
  have inv := alternating (X:=both A (shift B s)) (Y:=both B (shift A s))
    (fun x u v => ab x u.1 v.1) n fx fy
  obtain ⟨k,h⟩ := period _ _ inv
  have r : 720 * (s+s).val = (size C*k)*182 := by
    rw [← eq,Nat.mul_comm _ (size C),Nat.mul_assoc,h,Nat.mul_assoc]
  have ns : s.val ≠ 0 := fun z => ne (Fin.ext z)
  apply Fin.ext
  rw [Fin.val_add] at r
  change s.val = 91
  omega

theorem intersections (a : symm A) (b : symm B) (ab : separate A B)
    (bc : separate B C) (ca : separate C A) (four : tripleCap A B C) (s : R) :
    let k := size (both A (shift B s)) * size C
    k ≤ 720 ∧ (k = 720 → s = 91) := by
  have forward (t : R) : row (both A (shift B s)) C t ≤ 4 :=
    four _ (inside.sub fun _ h => h.1.1)
      ((inside.sub (fun _ h => h.1.2)).trans ((inside.self B).shifted s))
      ((inside.sub (fun _ h => h.2)).trans ((inside.self C).shifted t))
  have backward (t : R) : row (both B (shift A s)) C t ≤ 4 :=
    four _ ((inside.sub (fun _ h => h.1.2)).trans ((inside.self A).shifted s))
      (inside.sub fun _ h => h.1.1)
      ((inside.sub (fun _ h => h.2)).trans ((inside.self C).shifted t))
  exact ⟨capacity ab bc ca forward,equality a b ab bc ca forward backward⟩

end
end ClassicalSchur.Residues.Tight
