/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Mass

/-! # A missing colour on the even steps

If one colour is absent on all even steps, at least seventeen even
labels among 1, ..., 90 must be deficient. This uses no bound on S(5).
-/

namespace ClassicalSchur.Residues.Even
open scoped Classical
noncomputable section

variable {w : Word} {a b c d : Colour} {A B C : Family}

def core (w : Word) (a : Colour) : Family := both evens (good w a)

def defects (w : Word) : List Nat :=
  (List.range' 1 90).filter fun n => decide (n%2 = 0 ∧ deficient w n)

def cap (A B : Family) := ∀ s, size (both A (shift B s)) ≤ 4

theorem evenCore (pr : Proper 546 w) (a : Colour) : classSet (core w a) := by
  refine ⟨?_,fun _ u _ v h => good_free pr a _ u.2 _ v.2 h.2,
    fun u => u.2.1 rfl,fun u => ?_⟩
  · intro x hx
    refine ⟨?_,good_neg hx.2⟩
    have := hx.1
    simp only [evens, Fin.neg_def] at this ⊢
    omega
  · have e : evens 91 := u.1
    exact (by decide : ¬(91 : R).val % 2 = 0) e

theorem small (pr : Proper 546 w) (absent : avoids w a evens)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : cap (core w b) (core w c) := by
  intro s
  exact three_left pr ab ac bc (absent.sub fun _ h => h.1.1)
    ((good_avoids pr b).sub fun _ h => h.1.2)
    (((good_avoids pr c).shifted s).sub fun _ h => h.2.2)

theorem product (e : cap (core w b) (core w c)) :
    size (core w b) * size (core w c) ≤ 364 := by
  have f (s : R) : size (both (core w b) (shift (core w c) s)) ≤ hit (evens s)*4 := by
    by_cases u : evens s
    · rw [yes u]
      exact e s
    · have z : ∀ x, ¬ both (core w b) (shift (core w c) s) x := by
        intro x h
        have g : evens x := h.1.1
        have k : evens (x+s) := h.2.1
        simp only [evens, Fin.val_add] at g k u
        omega
      rw [size_zero z]
      exact Nat.zero_le _
  have q := total_mono f
  rw [incidences,total_mul] at q
  have t : size evens = 91 := even_count
  unfold size at t
  rw [t] at q
  exact q

private theorem add_cap (pr : Proper 546 w) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (h : cap (core w c) (core w b)) (k : cap (core w d) (core w b)) :
    2*size (core w b) + size (core w c) + size (core w d) ≤ 99 := by
  let X := core w b
  let Y := core w c
  let Z := core w d
  have xy : separate X Y := fun _ u v => bc (unique u.2 v.2)
  have xz : separate X Z := fun _ u v => bd (unique u.2 v.2)
  have yz : separate Y Z := fun _ u v => cd (unique u.2 v.2)
  by_cases zero : size X = 0
  · have z := incl_overlap (S:=evens) (A:=Y) (B:=Z) (fun _ u => u.1) (fun _ u => u.1)
    have eq : size (both Y Z) = 0 := size_zero fun x u => yz x u.1 u.2
    have ev : size evens = 91 := even_count
    change 2*size X + size Y + size Z ≤ 99
    omega
  obtain ⟨s,hs⟩ := of_pos (S:=X) (by omega)
  let U := shift X s
  have eq (x : R) : hit (X x) + hit (Y x) + hit (Z x) + hit (U x) ≤
      hit (evens x) + hit (both Y U x) + hit (both Z U x) := by
    have ex : X x → evens x := fun m => m.1
    have ey : Y x → evens x := fun m => m.1
    have ez : Z x → evens x := fun m => m.1
    have eu : U x → evens x := by
      intro m
      have a : evens (x+s) := m.1
      have b : evens s := hs.1
      simp only [evens,Fin.val_add] at a b ⊢
      omega
    have xu : X x → ¬ U x := (evenCore pr b).2.1 s hs x
    have := xy x
    have := xz x
    have := yz x
    unfold hit both
    split <;> split <;> split <;> split <;> split <;> split <;> split <;> grind
  have p := total_mono eq
  simp only [total_add] at p
  change size X + size Y + size Z + size U ≤
      size evens + size (both Y U) + size (both Z U) at p
  have ux : size U = size X := size_shift _ _
  have ev : size evens = 91 := even_count
  have j : size (both Y U) ≤ 4 := h s
  have l : size (both Z U) ≤ 4 := k s
  change 2*size X + size Y + size Z ≤ 99
  omega

private theorem arithmetic {x y z j : Nat} (a : y ≤ x) (b : z ≤ y)
    (even : y = 2*j) (prod : x*y ≤ 364) (sum : 2*x+y+z ≤ 99) :
    x+y+z ≤ 57 := by
  have bound (r s : Nat) (u : r ≤ x) (v : s ≤ y) : r*s ≤ 364 :=
    Nat.le_trans (Nat.mul_le_mul u v) prod
  apply Classical.byContradiction
  intro few
  have k0 := bound 20 20
  have k1 := bound 22 18
  have k2 := bound 26 16
  have k3 := bound 30 14
  have k4 := bound 34 12
  have k5 := bound 38 10
  omega

private theorem ordered (pr : Proper 546 w) (absent : avoids w a evens)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (x : size (core w c) ≤ size (core w b)) (y : size (core w d) ≤ size (core w c)) :
    size (core w b) + size (core w c) + size (core w d) ≤ 57 := by
  obtain ⟨_,_,_,_,even⟩ := sign_count (evenCore pr c)
  exact arithmetic x y even (product (small pr absent ab ac bc))
    (add_cap pr bc bd cd (small pr absent ac ab bc.symm) (small pr absent ad ab bd.symm))

theorem bound (pr : Proper 546 w) (absent : avoids w a evens)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    size (core w b) + size (core w c) + size (core w d) ≤ 57 := by
  by_cases e : size (core w c) ≤ size (core w b)
  · by_cases t : size (core w d) ≤ size (core w c)
    · exact ordered pr absent ab ac ad bc bd cd e t
    by_cases r : size (core w d) ≤ size (core w b)
    · have := ordered pr absent ab ad ac bd bc cd.symm r (by omega)
      omega
    · have := ordered pr absent ad ab ac bd.symm cd.symm bc (by omega) e
      omega
  · by_cases t : size (core w d) ≤ size (core w b)
    · have := ordered pr absent ac ab ad bc.symm cd bd (by omega) t
      omega
    by_cases r : size (core w d) ≤ size (core w c)
    · have := ordered pr absent ac ad ab cd bc.symm bd.symm r (by omega)
      omega
    · have := ordered pr absent ad ac ab cd.symm bd.symm bc.symm (by omega) (by omega)
      omega

private theorem palette (pr : Proper 546 w) (absent : avoids w a evens) :
    ∃ b c d : Colour, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ∀ x, evens x → holes w x ∨ core w b x ∨ core w c x ∨ core w d x := by
  have h : w 182 ≠ w 364 := pr 182 182 (by decide) (by decide) (by decide) rfl
  have ha : w 182 ≠ a := absent 0 0 rfl rfl 182 (by decide) (by decide) rfl
  have hb : w 364 ≠ a := absent 0 0 rfl rfl 364 (by decide) (by decide) rfl
  let K := (((List.finRange 6).erase (w 182)).erase (w 364)).erase a
  have bm := (List.mem_erase_of_ne h.symm).mpr (List.mem_finRange (w 364))
  have cm := (List.mem_erase_of_ne hb.symm).mpr
    ((List.mem_erase_of_ne ha.symm).mpr (List.mem_finRange a))
  have len : K.length = 3 := by
    unfold K
    rw [List.length_erase_of_mem cm,List.length_erase_of_mem bm,
      List.length_erase_of_mem (List.mem_finRange (w 182))]
    rfl
  have nd : K.Nodup := (((List.nodup_finRange _).erase _).erase _).erase _
  have rem : a ∉ K := by
    have nd0 := ((List.nodup_finRange 6).erase (w 182)).erase (w 364)
    exact nd0.not_mem_erase
  have decomp (s : List Colour) (n : s.length = 3) : ∃ i j k, s = [i,j,k] := by
    rcases s with _ | ⟨i,s⟩
    · simp at n
    rcases s with _ | ⟨j,s⟩
    · simp at n
    obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp (show s.length = 1 by
      simp only [List.length_cons] at n; omega)
    exact ⟨i,j,k,by rw [hk]⟩
  obtain ⟨b,c,d,e⟩ := decomp K len
  rw [e] at nd rem
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd rem
  refine ⟨b,c,d,rem.1,rem.2.1,rem.2.2,nd.1.1,nd.1.2,nd.2.1,?_⟩
  intro x ev
  by_cases some : ∃ i, good w i x
  · obtain ⟨i,g⟩ := some
    have ia : i ≠ a := by
      rintro rfl
      have nv (t : Nat) (p : 0 < t) (l : t ≤ 546) (r : t%2 = 0) : w t ≠ i := by
        have r' : evens (res t) := by simp only [evens,res]; omega
        exact absent 0 _ rfl r' t p l (Fin.add_zero _)
      have pos := positive g.1
      unfold evens at ev
      have n0 := nv x.val (by omega) (by omega) ev
      have n1 := nv (x.val+182) (by omega) (by omega) (by omega)
      rcases g.2 with u | u | u
      · exact n0 u.1.1
      · exact n0 u.1.1
      · exact n1 u.1.1
    obtain ⟨p,q,_⟩ := good_outer pr g
    have m : i ∈ K := (List.mem_erase_of_ne ia).mpr
      ((List.mem_erase_of_ne q.symm).mpr
      ((List.mem_erase_of_ne p.symm).mpr (List.mem_finRange i)))
    rw [e] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inr (.inl ⟨ev,g⟩)
    · exact .inr (.inr (.inl ⟨ev,g⟩))
    · exact .inr (.inr (.inr ⟨ev,g⟩))
  · exact .inl some

theorem missing (pr : Proper 546 w) (absent : avoids w a evens) :
    34 ≤ size (both evens (holes w)) := by
  obtain ⟨b,c,d,ab,ac,ad,bc,bd,cd,f⟩ := palette pr absent
  have k := bound pr absent ab ac ad bc bd cd
  have e (x : R) : hit (evens x) ≤ hit (both evens (holes w) x) +
      hit (core w b x) + hit (core w c x) + hit (core w d x) := by
    by_cases m : evens x
    · rw [yes m]
      rcases f x m with u | u | u | u
      · rw [yes (show both evens (holes w) x from ⟨m,u⟩)]
        omega
      all_goals rw [yes u]; omega
    · rw [no m]
      exact Nat.zero_le _
  have p := total_mono e
  simp only [total_add] at p
  change size evens ≤ size (both evens (holes w)) + size (core w b) +
      size (core w c) + size (core w d) at p
  have n : size evens = 91 := even_count
  omega

private theorem count (w : Word) : size (both evens (holes w)) ≤ 1 + 2*(defects w).length := by
  have nd : (defects w).Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  have sm : short (defects w) := by
    intro n hn
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp (List.mem_filter.mp hn).1
    omega
  have member (x : R) (ex : evens x) (hx : holes w x)
      (lo : 1 ≤ x.val) (hi : x.val ≤ 90) : x.val ∈ defects w := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'.mpr ⟨x.val-1,by omega,by omega⟩,decide_eq_true_iff.mpr ⟨ex,?_⟩⟩
    unfold deficient
    rw [res_val]
    exact hx
  have step (x : R) : hit (both evens (holes w) x) ≤ hit (x = 0) + hit (signed (defects w) x) := by
    by_cases g : both evens (holes w) x
    · rw [yes g]
      by_cases z : x = 0
      · rw [yes z]
        omega
      have pos := positive z
      have s : signed (defects w) x := by
        by_cases h : x.val ≤ 90
        · exact ⟨_,member x g.1 g.2 (by omega) h,.inl (res_val x).symm⟩
        have u : evens x := g.1
        unfold evens at u
        have ev : evens (-x) := by simp only [evens,Fin.neg_def]; omega
        have no : holes w (-x) := by
          rintro ⟨c,hc⟩
          have t := good_neg hc
          rw [neg_neg_R] at t
          exact g.2 ⟨_,t⟩
        have b : 1 ≤ (-x).val ∧ (-x).val ≤ 90 := by
          simp only [Fin.neg_def]
          omega
        refine ⟨_,member _ ev no b.1 b.2,.inr ?_⟩
        rw [res_val,neg_neg_R]
      rw [yes s]
      omega
    · rw [no g]
      exact Nat.zero_le _
  have p := total_mono step
  rw [total_add,one_point] at p
  rw [← signed_length nd sm]
  exact p

theorem seventeen (pr : Proper 546 w) (absent : avoids w a evens) : 17 ≤ (defects w).length := by
  have := missing pr absent
  have := count w
  omega

theorem from_differences (pr : Proper 546 w) (full : inside evens (good w a)) :
    17 ≤ (defects w).length :=
  seventeen pr ((good_avoids pr a).of_inside full)

theorem from_word (pr : Proper 546 w)
    (absent : ∀ t, 0 < t → t ≤ 546 → t%2 = 0 → w t ≠ a) : 17 ≤ (defects w).length := by
  apply seventeen pr (a:=a)
  intro x y ex ey t ht kt eq
  apply absent t ht kt
  have u := congrArg Fin.val eq
  change (t%182 + x.val)%182 = y.val at u
  unfold evens at ex ey
  omega

end
end ClassicalSchur.Residues.Even
