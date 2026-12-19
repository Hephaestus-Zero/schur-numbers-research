/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Residues.Differences

/-! # Trim the good pairs before counting residues

The two fixed points 0 and 91 never enter the selection. A selection
of k labels gives exactly 2k residues, including when 91 is good.
-/

namespace ClassicalSchur.Residues
open scoped Classical
noncomputable section

def signed (L : List Nat) : Family :=
  fun x => ∃ n ∈ L, x = res n ∨ x = -res n

def short (L : List Nat) := ∀ n ∈ L, 1 ≤ n ∧ n ≤ 90

variable {L : List Nat} {w : Word} {A B C : Family}

private theorem values {i : Nat} (hi : 1 ≤ i ∧ i ≤ 90) :
    (res i).val = i ∧ (-res i).val = 182-i := by
  simp only [res,Fin.neg_def]
  omega

private theorem bounds (h : short L) (x : R) (m : signed L x) :
    x ≠ 0 ∧ x ≠ 91 := by
  obtain ⟨n,hn,e⟩ := m
  have hn := h n hn
  have eq := values hn
  rcases e with rfl|rfl
  all_goals
    rw [Ne,Ne,Fin.ext_iff,Fin.ext_iff]
    change ¬ _ = 0 ∧ ¬ _ = 91
    omega

theorem neg_neg_R (x : R) : - -x = x := by
  apply Fin.ext
  simp only [Fin.neg_def]
  omega

theorem signed_symm (L : List Nat) : symm (signed L) := by
  rintro _ ⟨n,hn,rfl|rfl⟩
  · exact ⟨n,hn,.inr rfl⟩
  · exact ⟨n,hn,.inl (neg_neg_R _)⟩

theorem signed_length (h : L.Nodup) (sm : short L) : size (signed L) = 2*L.length := by
  induction L with
  | nil => simp [size,signed,hit,total_const]
  | cons i l ih =>
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp h
    have hi := sm i (by simp)
    have sl : short l := fun j hj => sm _ (List.mem_cons_of_mem _ hj)
    have e := values hi
    have ne : res i ≠ -res i := fun u => by have := congrArg Fin.val u; omega
    have disj (x : R) (m : signed l x) : x ≠ res i ∧ x ≠ -res i := by
      obtain ⟨j,hj,w⟩ := m
      have v := sl _ hj
      have eq := values v
      have ij : i ≠ j := fun u => hn (u ▸ hj)
      rcases w with rfl|rfl <;> rw [Ne,Ne,Fin.ext_iff,Fin.ext_iff] <;> omega
    have f (x : R) : hit (signed (i::l) x) =
        hit (signed l x) + hit (x = res i) + hit (x = -res i) := by
      have iff : signed (i::l) x ↔ signed l x ∨ x = res i ∨ x = -res i := by
        simp only [signed,List.mem_cons]
        grind
      rw [iff]
      have := disj x
      unfold hit
      split <;> split <;> split <;> split <;> grind
    have t := ih nd sl
    unfold size at t ⊢
    simp only [f,total_add,one_point,List.length_cons]
    omega

theorem sign_count (h : classSet A) :
    ∃ L, L.Nodup ∧ short L ∧ A = signed L ∧ size A = 2*L.length := by
  let L := (List.range' 1 90).filter (fun i => decide (A (res i)))
  have nd : L.Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  have bounds (i : Nat) : i ∈ L ↔ 1 ≤ i ∧ i ≤ 90 ∧ A (res i) := by
    simp only [L,List.mem_filter,List.mem_range',decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j,w,e⟩,a⟩
      exact ⟨by omega,by omega,a⟩
    · rintro ⟨p,q,a⟩
      exact ⟨⟨i-1,by omega,by omega⟩,a⟩
  have sm : short L := fun i m => ⟨((bounds i).mp m).1,((bounds i).mp m).2.1⟩
  have eq : A = signed L := by
    funext x
    apply propext
    constructor
    · intro m
      have z : x ≠ 0 := fun e => h.2.2.1 (e ▸ m)
      have v : x ≠ 91 := fun e => h.2.2.2 (e ▸ m)
      have pos := positive z
      have nv : x.val ≠ 91 := fun e => v (Fin.ext e)
      by_cases k : x.val ≤ 90
      · exact ⟨x.val,(bounds _).mpr ⟨pos,k,by rw [res_val]; exact m⟩,.inl (res_val _).symm⟩
      · have r : res (182-x.val) = -x := by apply Fin.ext; rfl
        exact ⟨_,(bounds _).mpr ⟨(show 1 ≤ 182-x.val by omega),by omega,
          by rw [r]; exact h.1 x m⟩,.inr (by rw [r,neg_neg_R])⟩
    · rintro ⟨i,hi,rfl|rfl⟩
      · exact ((bounds i).mp hi).2.2
      · exact h.1 _ ((bounds i).mp hi).2.2
  exact ⟨L,nd,sm,eq,by rw [eq,signed_length nd sm]⟩

private theorem choose_signs {k : Nat} (few : (noncentral w).length + k ≤ 90) :
    ∃ L, L.Nodup ∧ short L ∧ L.length = k ∧ ∀ x, signed L x → ∃ c, good w c x := by
  let p := fun i => decide (deficient w i)
  let raw := List.range' 1 90
  have counts (Z : List Nat) :
      (Z.filter p).length + (Z.filter fun i => !p i).length = Z.length := by
    induction Z with
    | nil => rfl
    | cons i t h => cases e : p i <;> simp [e] <;> omega
  let S := raw.filter fun i => !p i
  have cap : k ≤ S.length := by
    have e : (noncentral w).length + S.length = 90 := (counts raw).trans (by simp [raw])
    omega
  have nd : S.Nodup := List.filter_sublist.nodup (List.nodup_range' 1)
  have every {i : Nat} (h : i ∈ S.take k) :
      (1 ≤ i ∧ i ≤ 90) ∧ ∃ c, good w c (res i) := by
    have m := List.mem_filter.mp (List.mem_of_mem_take h)
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp m.1
    refine ⟨⟨by omega,by omega⟩,?_⟩
    exact Classical.byContradiction fun no => by simp [p,deficient,no] at m
  refine ⟨_,(List.take_sublist k S).nodup nd,fun _ m => (every m).1,
    (List.length_take).trans (Nat.min_eq_left cap),?_⟩
  rintro _ ⟨i,hi,rfl|rfl⟩
  · exact (every hi).2
  · obtain ⟨c,m⟩ := (every hi).2
    exact ⟨c,good_neg m⟩

private theorem trimmed (pr : Proper 546 w) (sm : short L) (a : Colour) :
    classSet (both (signed L) (good w a)) :=
  ⟨fun x m => ⟨signed_symm L x m.1,good_neg m.2⟩,
    fun _ hi _ hj h => good_free pr a _ hi.2 _ hj.2 h.2,
    fun m => (bounds sm _ m.1).1 rfl,fun m => (bounds sm _ m.1).2 rfl⟩

private theorem partition {S : Family} (ab : separate A B) (bc : separate B C)
    (ca : separate C A) (cov : ∀ x, S x ↔ A x ∨ B x ∨ C x) :
    size A + size B + size C = size S := by
  unfold size
  rw [← total_add, ← total_add]
  apply congrArg total
  funext x
  have := ab x
  have := bc x
  have := ca x
  rw [cov]
  unfold hit
  split <;> split <;> split <;> split <;> grind

theorem trim_to {k : Nat} (pr : Proper 546 w) (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546)
    (few : (noncentral w).length + k ≤ 90) : ∃ A B C, Geometry A B C (2*k) := by
  obtain ⟨L,nd,sm,len,cov⟩ := choose_signs few
  obtain ⟨a,b,c,ab,ac,bc,palette⟩ := remaining pr ha hb
  let T := fun d => both (signed L) (good w d)
  have sep {i j} (ne : i ≠ j) : separate (T i) (T j) :=
    fun _ m n => ne (unique m.2 n.2)
  have each (x : R) : signed L x ↔ T a x ∨ T b x ∨ T c x := by
    constructor
    · intro s
      rcases palette x with h|h|h|h
      · exact False.elim (h (cov _ s))
      · exact .inl ⟨s,h⟩
      · exact .inr (.inl ⟨s,h⟩)
      · exact .inr (.inr ⟨s,h⟩)
    · rintro (h|h|h) <;> exact h.1
  have v (i : Colour) : avoids w i (T i) := (good_avoids pr i).sub fun _ h => h.2
  refine ⟨T a,T b,T c,trimmed pr sm a,trimmed pr sm b,trimmed pr sm c,
    sep ab,sep bc,sep ac.symm,pair_capacity pr bc ab.symm ac.symm (v b) (v c) (v a),
    pair_capacity pr ac.symm bc.symm ab (v c) (v a) (v b),
    pair_capacity pr ab ac bc (v a) (v b) (v c),
    fun X x y z => three_left pr ab ac bc ((v a).of_inside x)
      ((v b).of_inside y) ((v c).of_inside z),?_⟩
  rw [partition (sep ab) (sep bc) (sep ac.symm) each,signed_length nd sm,len]

theorem trim (pr : Proper 546 w) (ha : w 182 ≠ w 546) (hb : w 364 ≠ w 546)
    (few : (noncentral w).length ≤ 19) : ∃ A B C, Geometry A B C :=
  trim_to (k:=71) pr ha hb (by omega)

end
end ClassicalSchur.Residues
