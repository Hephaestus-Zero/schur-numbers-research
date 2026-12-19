/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Packing

/-! # A repeated deficient difference at twelve points

A set whose lifted differences miss two colours has at most eight
neighbours of good difference at any vertex. At the eight-label
deficit this forces repeated edges in one deficient direction.
-/

namespace ClassicalSchur.Residues.Neighbours
open scoped Classical
noncomputable section

variable {w : Word} {a b c : Colour} {X : Family} {x d : R}

def missing (w : Word) : Family := fun d => d ≠ 0 ∧ holes w d

def copies (X : Family) (d : R) := size (both X (shift X d))

theorem number (w : Word) : size (missing w) ≤ 1 + 2*(noncentral w).length := by
  have nd : (noncentral w).Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  have sm : short (noncentral w) := by
    intro n hn
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp (List.mem_filter.mp hn).1
    omega
  have member (x : R) (hx : holes w x) (lo : 1 ≤ x.val) (hi : x.val ≤ 90) :
      x.val ∈ noncentral w := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'.mpr ⟨x.val-1,by omega,by omega⟩,decide_eq_true_iff.mpr ?_⟩
    unfold deficient
    rw [res_val]
    exact hx
  have step (x : R) : hit (missing w x) ≤ hit (x = 91) + hit (signed (noncentral w) x) := by
    by_cases g : missing w x
    · rw [yes g]
      by_cases z : x = 91
      · rw [yes z]
        omega
      have pos := positive g.1
      have nz : x.val ≠ 91 := fun h => z (Fin.ext h)
      have s : signed (noncentral w) x := by
        by_cases h : x.val ≤ 90
        · exact ⟨_,member x g.2 (by omega) h,.inl (res_val x).symm⟩
        have neg : holes w (-x) := by
          rintro ⟨c,hc⟩
          have t := good_neg hc
          rw [neg_neg_R] at t
          exact g.2 ⟨_,t⟩
        have b : 1 ≤ (-x).val ∧ (-x).val ≤ 90 := by
          simp only [Fin.neg_def]
          omega
        refine ⟨_,member _ neg b.1 b.2,.inr ?_⟩
        rw [res_val,neg_neg_R]
      rw [yes s]
      omega
    · rw [no g]
      exact Nat.zero_le _
  have p := total_mono step
  rw [total_add,one_point] at p
  rw [← signed_length nd sm]
  exact p

private theorem forbidden (u : avoids w a X) (hx : X x) (hy : shift X x d)
    (h : good w c d) : c ≠ a := by
  intro eq
  have bad (t : Nat) (p : 0 < t) (q : t ≤ 546) (e : res t = d) : w t ≠ c :=
    fun l => u _ _ hx hy t p q (by rw [e]) (l.trans eq)
  have pos := positive h.1
  have w0 := bad d.val (by omega) (by omega) (res_val d)
  have w1 := bad (d.val+182) (by omega) (by omega)
    (by apply Fin.ext; change (d.val+182)%182 = d.val; omega)
  rcases h.2 with v|v|v
  · exact w0 v.1.1
  · exact w0 v.1.1
  · exact w1 v.1.1

theorem palette (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X)
    (v : avoids w b X) (hx : X x) :
    ∃ c e : Colour, a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e ∧ c ≠ e ∧
      ∀ z, X z → ∀ d, shift X z d → holes w d ∨ good w c d ∨ good w e d := by
  have h : w 182 ≠ w 364 := pr 182 182 (by decide) (by decide) (by decide) rfl
  have absent {i : Colour} (w0 : avoids w i X) : w 182 ≠ i ∧ w 364 ≠ i :=
    ⟨w0 x x hx hx 182 (by decide) (by decide) (Fin.zero_add x),
     w0 x x hx hx 364 (by decide) (by decide) (Fin.zero_add x)⟩
  obtain ⟨ha,hb⟩ := absent u
  obtain ⟨hc,hd⟩ := absent v
  let J := ((List.finRange 6).erase (w 182)).erase (w 364)
  let K := (J.erase a).erase b
  have bm := (List.mem_erase_of_ne h.symm).mpr (List.mem_finRange (w 364))
  have mem {i : Colour} (p : w 182 ≠ i) (q : w 364 ≠ i) : i ∈ J :=
    (List.mem_erase_of_ne q.symm).mpr ((List.mem_erase_of_ne p.symm).mpr (List.mem_finRange i))
  have am := mem ha hb
  have b' : b ∈ J.erase a := (List.mem_erase_of_ne ab.symm).mpr (mem hc hd)
  have js : J.length = 4 := by
    unfold J
    rw [List.length_erase_of_mem bm,List.length_erase_of_mem (List.mem_finRange (w 182))]
    rfl
  have ks : K.length = 2 := by
    unfold K
    rw [List.length_erase_of_mem b', List.length_erase_of_mem am,js]
  have nd : J.Nodup := ((List.nodup_finRange 6).erase _).erase _
  have na : a ∉ K := fun m => nd.not_mem_erase (List.mem_of_mem_erase m)
  have nb : b ∉ K := (nd.erase _).not_mem_erase
  have decomp (s : List Colour) (n : s.length = 2) : ∃ i j, s = [i,j] := by
    rcases s with _|⟨i,s⟩
    · simp at n
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (show s.length = 1 by
      simp only [List.length_cons] at n; omega)
    exact ⟨i,j,by rw [hj]⟩
  obtain ⟨c,e,eq⟩ := decomp K ks
  have nk : K.Nodup := (nd.erase _).erase _
  rw [eq] at na nb nk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at na nb
  refine ⟨c,e,na.1,na.2,nb.1,nb.2,by simpa using nk,?_⟩
  intro z hz d hd
  by_cases some : ∃ i, good w i d
  · obtain ⟨i,g⟩ := some
    obtain ⟨p,q,_⟩ := good_outer pr g
    have m : i ∈ K := (List.mem_erase_of_ne (forbidden v hz hd g)).mpr
      ((List.mem_erase_of_ne (forbidden u hz hd g)).mpr (mem p q))
    rw [eq] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact .inr (.inl g)
    · exact .inr (.inr g)
  · exact .inl some

theorem degree (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X) (v : avoids w b X)
    (hx : X x) : size X ≤ 9 + size (both (shift X x) (missing w)) := by
  obtain ⟨c,e,ac,ae,bc,be,_,cov⟩ := palette pr ab u v hx
  have bound {i : Colour} (p : a ≠ i) (q : b ≠ i) :
      size (both (shift X x) (good w i)) ≤ 4 :=
    three_left pr ab p q ((u.shifted x).sub fun _ m => m.1)
      ((v.shifted x).sub fun _ m => m.1) ((good_avoids pr i).sub fun _ m => m.2)
  have l := size_cover (cov x hx)
  have := bound ac bc
  have := bound ae be
  have h : size (both (shift X x) (holes w)) ≤
      1 + size (both (shift X x) (missing w)) := by
    rw [← one_point 0]
    unfold size
    rw [← total_add]
    apply total_mono
    intro y
    by_cases m : both (shift X x) (holes w) y
    · rw [yes m]
      by_cases z : y = 0
      · rw [yes z]
        omega
      · rw [yes (show both (shift X x) (missing w) y from ⟨m.1,z,m.2⟩)]
        omega
    · rw [no m]
      exact Nat.zero_le _
  rw [size_shift] at l
  omega


/-- Sum over the anchor first, then over the deficient difference. -/
theorem count (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X) (v : avoids w b X)
    {k : Nat} (h : ∀ d, missing w d → copies X d ≤ k) :
    size X * (size X - 9) ≤ (1 + 2*(noncentral w).length)*k := by
  let f := fun x d => hit (X x ∧ missing w d ∧ X (x+d))
  have lower (x : R) : hit (X x) * (size X-9) ≤ total (f x) := by
    by_cases hx : X x
    · have eq : f x = fun d => hit (both (shift X x) (missing w) d) := by
        funext d
        simp only [f,hx,true_and,both,shift,plus_comm x,And.comm]
      rw [eq,yes hx,Nat.one_mul]
      exact Nat.sub_le_iff_le_add'.mpr (degree pr ab u v hx)
    · rw [no hx,Nat.zero_mul]
      exact Nat.zero_le _
  have upper (d : R) : total (fun x => f x d) ≤ hit (missing w d) * k := by
    by_cases hd : missing w d
    · rw [yes hd,Nat.one_mul]
      simp only [f,hd,true_and]
      exact h d hd
    · simp only [f,hd,false_and,and_false,no (not_false),total_const,Nat.mul_zero,
        Nat.zero_mul,Nat.le_refl]
  have p := total_mono lower
  have q := total_mono upper
  rw [total_mul,total_swap] at p
  rw [total_mul] at q
  exact Nat.le_trans (Nat.le_trans p q) (Nat.mul_le_mul_right _ (number w))

theorem repeated (pr : Proper 546 w) (ab : a ≠ b) (u : avoids w a X) (v : avoids w b X)
    (few : (noncentral w).length ≤ 8) (big : 12 ≤ size X) :
    ∃ d, missing w d ∧ 3 ≤ copies X d := by
  apply Classical.byContradiction
  intro none
  have max (d : R) (h : missing w d) : copies X d ≤ 2 := by
    have t : ¬3 ≤ copies X d := fun l => none ⟨d,h,l⟩
    omega
  have l := count pr ab u v max
  have := Nat.mul_le_mul big (show 3 ≤ size X - 9 by omega)
  omega

theorem intersection (pr : Proper 546 w) (ab : a ≠ b) (s : R)
    (few : (noncentral w).length ≤ 8) (big : 12 ≤ size (Packing.cross w a b s)) :
    ∃ d, missing w d ∧ 3 ≤ copies (Packing.cross w a b s) d :=
  repeated pr ab ((good_avoids pr a).sub fun _ m => m.1)
    (((good_avoids pr b).shifted s).sub fun _ m => m.2) few big


/-- Three starts of directed edges of one nonzero length always include
two disjoint edges. The only obstruction would be a cycle of length 3. -/
theorem disjoint (nz : d ≠ 0) (many : 3 ≤ copies X d) :
    ∃ x y, X x ∧ X (x+d) ∧ X y ∧ X (y+d) ∧ x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x := by
  let S := both X (shift X d)
  change 3 ≤ size S at many
  have next (a b : R) : ∃ y, S y ∧ a ≠ y ∧ b ≠ y := by
    apply Classical.byContradiction
    intro none
    have t (y : R) : hit (S y) ≤ hit (y = a) + hit (y = b) := by
      by_cases e : S y
      · rw [yes e]
        by_cases u : y = a
        · rw [yes u]
          omega
        have v : y = b := Classical.byContradiction fun f => none ⟨_,e,Ne.symm u,Ne.symm f⟩
        rw [yes v]
        omega
      · rw [no e]
        exact Nat.zero_le _
    have h := total_mono t
    rw [total_add,one_point,one_point] at h
    exact (show ¬size S ≤ 1+1 by omega) h
  obtain ⟨x,hx⟩ := of_pos (S:=S) (by omega)
  obtain ⟨y,hy,xy,dy⟩ := next x (x+d)
  by_cases e : y+d = x
  · obtain ⟨z,hz,xz,yz⟩ := next x y
    by_cases f : x+d = z
    · refine ⟨y,z,hy.1,hy.2,hz.1,hz.2,yz,by rwa [e],?_⟩
      intro g
      have a := congrArg Fin.val e
      have b := congrArg Fin.val f
      have c := congrArg Fin.val g
      simp only [Fin.val_add] at a b c
      have := positive nz
      omega
    · refine ⟨x,z,hx.1,hx.2,hz.1,hz.2,xz,f,?_⟩
      intro g
      have q := congrArg (fun u => u + -d) (e.trans g.symm)
      simp only [plus_assoc,plus_neg,Fin.add_zero] at q
      exact yz q
  · exact ⟨x,y,hx.1,hx.2,hy.1,hy.2,xy,dy,e⟩

theorem parallelogram (pr : Proper 546 w) (ab : a ≠ b) (s : R)
    (few : (noncentral w).length ≤ 8) (big : 12 ≤ size (Packing.cross w a b s)) :
    let Y := Packing.cross w a b s
    ∃ d x y, missing w d ∧ 3 ≤ copies Y d ∧
      Y x ∧ Y (x+d) ∧ Y y ∧ Y (y+d) ∧ x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x := by
  obtain ⟨d,h,m⟩ := intersection pr ab s few big
  obtain ⟨x,y,ok⟩ := disjoint h.1 m
  exact ⟨d,x,y,h,m,ok⟩

end
end ClassicalSchur.Residues.Neighbours
