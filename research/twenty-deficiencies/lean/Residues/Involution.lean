/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Paths

/-! # The shift by 91

Extract a finite problem on four symmetric sum-free sets from an ordinary
word. The exhaustive nonexistence check is an explicit premise of `ten`.
-/

namespace ClassicalSchur.Residues.Involution
open Neighbours
open scoped Classical
noncomputable section

variable {w : Word} {a b c d : Colour} {A B C D H X : Family}

/-- No reference to a word. The classes may still include residue 91. -/
structure Frame (A B C D H : Family) : Prop where
  shape : ∀ S, S = A ∨ S = B ∨ S = C ∨ S = D → symm S ∧ sparse S ∧ ¬S 0
  ab : separate A B
  ac : separate A C
  ad : separate A D
  bc : separate B C
  bd : separate B D
  cd : separate C D
  miss : ∀ x, H x ↔ x ≠ 0 ∧ ¬A x ∧ ¬B x ∧ ¬C x ∧ ¬D x
  small : size H ≤ 17
  reflects : symm H
  abc : tripleCap A B C
  abd : tripleCap A B D
  acd : tripleCap A C D
  bcd : tripleCap B C D
  all : ∀ Y, inside Y A → inside Y B → inside Y C → inside Y D → size Y ≤ 1

def projected (X : Family) : Prop :=
  (∀ x, X x → ¬X (x+91)) ∧
  (∀ x y z, X x → X y → X z → x+y ≠ z ∧ x+y ≠ z+91)

theorem projection (pr : Proper 546 w) (ab : a ≠ b)
    (m : ∀ x, X x → Packing.cross w a b 91 x) : projected X := by
  constructor
  · exact fun x hx hy => ab (unique (m _ hy).1 (m x hx).2)
  · intro x y z hx hy hz
    constructor
    · intro e
      have h : good w a (x+y) := by rw [e]; exact (m z hz).1
      exact good_free pr a y (m y hy).1 x (m x hx).1 h
    · intro e
      have t : (x+91)+(y+91) = z+91 := by
        rw [plus_assoc x,plus_comm 91 (y+91),plus_assoc y,show (91 : R) + 91 = 0 by decide,
          Fin.add_zero,e]
      have h : good w b ((x+91)+(y+91)) := by rw [t]; exact (m z hz).2
      exact good_free pr b (y+91) (m y hy).2 (x+91) (m x hx).2 h

theorem signs (pr : Proper 546 w) (a b : Colour) :
    classSet (Packing.cross w a b 91) := by
  refine ⟨?_,fun _ m _ n g => good_free pr a _ m.1 _ n.1 g.1,fun m => m.1.1 rfl,?_⟩
  · rintro x ⟨k,l⟩
    refine ⟨good_neg k,?_⟩
    have r := good_neg l
    have e : -(x+(91 : R)) = -x + 91 := by
      apply Fin.ext
      simp only [Fin.neg_def,Fin.val_add]
      change (182 - (x.val + 91)%182)%182 = ((182-x.val)%182 + 91)%182
      omega
    rw [e] at r
    exact r
  · intro m
    have k : good w b (91+91) := m.2
    exact k.1 rfl

theorem six (pr : Proper 546 w) (big : 10 < size (Packing.cross w a b 91)) :
    ∃ L, L.Nodup ∧ short L ∧ L.length = 6 ∧ size (signed L) = 12 ∧
      ∀ x, signed L x → Packing.cross w a b 91 x := by
  obtain ⟨l,nd,sm,e,k⟩ := sign_count (signs pr a b)
  have m : (l.take 6).Sublist l := List.take_sublist _ _
  have u := m.nodup nd
  have v : short (l.take 6) := fun i h => sm _ (m.subset h)
  have len : (l.take 6).length = 6 := by rw [List.length_take]; omega
  refine ⟨l.take 6,u,v,len,by rw [signed_length u v,len],?_⟩
  rintro x ⟨i,h,t⟩
  rw [e]
  exact ⟨i,m.subset h,t⟩

private theorem palette (pr : Proper 546 w) (ab : a ≠ b)
    (x : R) (hx : Packing.cross w a b 91 x) :
    ∃ c d : Colour, Packing.Four w a b c d ∧
      ∀ i z, good w i z → i = a ∨ i = b ∨ i = c ∨ i = d := by
  have h : w 182 ≠ w 364 := pr 182 182 (by decide) (by decide) (by decide) rfl
  let J := ((List.finRange 6).erase (w 182)).erase (w 364)
  let K := (J.erase a).erase b
  have bm := (List.mem_erase_of_ne h.symm).mpr (List.mem_finRange (w 364))
  have mem {i : Colour} {z : R} (g : good w i z) : i ∈ J := by
    obtain ⟨p,q,_⟩ := good_outer pr g
    exact (List.mem_erase_of_ne q.symm).mpr ((List.mem_erase_of_ne p.symm).mpr (List.mem_finRange i))
  have am := mem hx.1
  have b' : b ∈ J.erase a := (List.mem_erase_of_ne ab.symm).mpr (mem hx.2)
  have js : J.length = 4 := by
    unfold J
    rw [List.length_erase_of_mem bm,List.length_erase_of_mem (List.mem_finRange (w 182))]
    rfl
  have ks : K.length = 2 := by
    unfold K
    rw [List.length_erase_of_mem b',List.length_erase_of_mem am,js]
  have nd : J.Nodup := ((List.nodup_finRange 6).erase _).erase _
  have na : a ∉ K := fun m => nd.not_mem_erase (List.mem_of_mem_erase m)
  have nb : b ∉ K := (nd.erase _).not_mem_erase
  have decomp (s : List Colour) (n : s.length = 2) : ∃ i j, s = [i,j] := by
    rcases s with _|⟨i,s⟩
    · simp at n
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (show s.length = 1 by
      simp only [List.length_cons] at n; omega)
    exact ⟨i,j,by rw [hj]⟩
  obtain ⟨c,d,eq⟩ := decomp K ks
  have nk : K.Nodup := (nd.erase _).erase _
  rw [eq] at na nb nk
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at na nb
  refine ⟨c,d,⟨pr,ab,na.1,na.2,nb.1,nb.2,by simpa using nk⟩,?_⟩
  intro i z g
  by_cases ca : i = a
  · exact .inl ca
  by_cases cb : i = b
  · exact .inr (.inl cb)
  have m : i ∈ K := (List.mem_erase_of_ne cb).mpr ((List.mem_erase_of_ne ca).mpr (mem g))
  rw [eq] at m
  exact .inr (.inr (by simpa using m))

private theorem triple (pr : Proper 546 w) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    tripleCap (good w a) (good w b) (good w c) := by
  intro Y u v t
  exact three_left pr ab ac bc ((good_avoids pr a).of_inside u)
    ((good_avoids pr b).of_inside v) ((good_avoids pr c).of_inside t)

theorem frame (pr : Proper 546 w) (ab : a ≠ b) (few : (noncentral w).length ≤ 8)
    (x : R) (hx : Packing.cross w a b 91 x) :
    ∃ C D, Frame (good w a) (good w b) C D (missing w) := by
  obtain ⟨c,d,h,v⟩ := palette pr ab x hx
  have sep {i j : Colour} (e : i ≠ j) : separate (good w i) (good w j) :=
    fun _ f g => e (unique f g)
  refine ⟨good w c,good w d,?_,sep ab,sep h.ac,sep h.ad,sep h.bc,sep h.bd,sep h.cd,
    ?_,by have := number w; omega,Paths.missing_neg _,
    triple pr ab h.ac h.bc,triple pr ab h.ad h.bd,triple pr h.ac h.ad h.cd,
    triple pr h.bc h.bd h.cd,?_⟩
  · rintro S (rfl|rfl|rfl|rfl)
    all_goals exact ⟨fun _ f => good_neg f,good_free pr _,fun f => f.1 rfl⟩
  · intro z
    constructor
    · exact fun g => ⟨g.1,fun m => g.2 ⟨_,m⟩,fun m => g.2 ⟨_,m⟩,
        fun m => g.2 ⟨_,m⟩,fun m => g.2 ⟨_,m⟩⟩
    · rintro ⟨p,i,j,k,l⟩
      refine ⟨p,?_⟩
      rintro ⟨t,g⟩
      rcases v t z g with rfl|rfl|rfl|rfl
      · exact i g
      · exact j g
      · exact k g
      · exact l g
  · intro Y p q r s
    exact two_left pr ab h.ac h.ad h.bc h.bd h.cd ((good_avoids pr a).of_inside p)
      ((good_avoids pr b).of_inside q) ((good_avoids pr c).of_inside r)
      ((good_avoids pr d).of_inside s)

/-- Finite premise checked outside Lean. All five sets live in Z/182. -/
def Exclusion : Prop :=
  ∀ A B C D H, Frame A B C D H →
    ∀ L, L.Nodup → short L → L.length = 6 → projected (signed L) →
      (∀ x, signed L x → A x ∧ B (x+91)) →
      52 ≤ Paths.directed (signed L) H → False

theorem ten (pr : Proper 546 w) (ab : a ≠ b) (few : (noncentral w).length ≤ 8)
    (checked : Exclusion) : size (Packing.cross w a b 91) ≤ 10 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨L,nd,sm,len,twelve,m⟩ := six pr big
  obtain ⟨x,hx⟩ := of_pos (S:=signed L) (by omega)
  obtain ⟨C,D,g⟩ := frame pr ab few x (m x hx)
  apply checked _ _ _ _ _ g L nd sm len (projection pr ab m) m
  have p : avoids w a (signed L) := (good_avoids pr a).sub fun z h => (m z h).1
  have q : avoids w b (signed L) := ((good_avoids pr b).shifted 91).sub fun z h => (m z h).2
  exact Paths.twenty_six pr ab p q (by omega)

end
end ClassicalSchur.Residues.Involution
