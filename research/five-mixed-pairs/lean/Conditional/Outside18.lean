/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Std

/-!
# Previous reduction of four mixed pairs to eighteen supports

This is the self-contained part of the earlier Outside18 proof, ending
with the forced low sites. The source file before extraction has SHA-256
1cd0bff89743ce73744bea2c1ac65c97f5650172eb53e6c654725564d1ad90c9.
-/
-- Limit concurrent elaboration of the finite case tables.
set_option Elab.async false

namespace Eser546

namespace CyclicSchur

variable {α : Type} [DecidableEq α]

def Proper (M : Nat) (w : Nat → α) : Prop :=
  ∀ a b, 0 < a → 0 < b → a+b ≤ M → w a = w b → w a ≠ w (a+b)

end CyclicSchur

/-!
A small certificate for moving a hypothetical word to another terminal
set. The lists omit 546 itself. Multiplication is on the projected
differences, never on the original integer word.
-/
namespace CyclicSchur.Transfer

abbrev Ink := Fin 6
abbrev Paint := Nat → Ink

def internal (x : Nat) : Prop := 0 < x ∧ x < 546
def last (S : List Nat) (x : Nat) : Prop := x = 546 ∨ x ∈ S
instance (S : List Nat) (x : Nat) : Decidable (last S x) := by unfold last; infer_instance

/-- One terminal endpoint on each split and no stray terminal sites. -/
def realizes (w : Paint) (S : List Nat) : Prop :=
  Proper 546 w ∧
  (∀ n, internal n → (w n = w 546 ↔ n ∈ S)) ∧
  (∀ n, internal n → n ∉ S → 546-n ∉ S → w n = w (546-n))

def feasible (S : List Nat) : Prop := ∃ w, realizes w S

def sumFree (S : List Nat) : Prop := ∀ a ∈ S, ∀ b ∈ S, ¬ last S (a+b)

def allowed (S : List Nat) (a b c : Nat) : Prop :=
  (a ∈ S ∧ b ∈ S) ∨ (b ∈ S ∧ c ∈ S) ∨ (c ∈ S ∧ a ∈ S) ∨
  (546-a ∈ S ∧ 546-b ∈ S ∧ 546-c ∈ S)

instance (S : List Nat) (a b c : Nat) : Decidable (allowed S a b c) := by
  unfold allowed; infer_instance

def rule (S : List Nat) (f : Paint) : Prop :=
  ∀ a b c, 0 < a → 0 < b → 0 < c → a+b+c = 546 →
    f a = f b → f a = f c → allowed S a b c

structure Projection (S : List Nat) (f : Paint) (L : Ink) : Prop where
  avoids : ∀ x, internal x → f x ≠ L
  mirror : ∀ x, internal x → f x = f (546-x)
  triangles : rule S f

private theorem opp {x : Nat} (h : internal x) : internal (546-x) := by
  unfold internal at *
  omega

private theorem add_rule {w f : Paint} {S : List Nat} (pr : Proper 546 w)
    (mir : ∀ x, internal x → f x = f (546-x))
    (agree : ∀ x, internal x → x ∉ S → f x = w x)
    {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : a+b+c = 546)
    (ab : f a = f b) (ac : f a = f c) (u : a ∉ S) (v : b ∉ S) :
    546-c ∈ S := by
  apply Classical.byContradiction
  intro n
  have p : internal a := ⟨ha,by omega⟩
  have q : internal b := ⟨hb,by omega⟩
  have r : internal c := ⟨hc,by omega⟩
  have s := agree _ (opp r) n
  have m := mir _ r
  apply pr a b ha hb (by omega) (by rw [← agree a p u, ← agree b q v, ab])
  rw [show a+b = 546-c by omega, ← s, ← m, ← agree a p u, ac]

/-- A projection may also come from a split with two nonterminal colours.
It suffices to preserve the original word outside the designated holes. -/
theorem projection_of_agreement {w f : Paint} {L : Ink} {S : List Nat}
    (pr : Proper 546 w) (av : ∀ x, internal x → f x ≠ L)
    (mir : ∀ x, internal x → f x = f (546-x))
    (agree : ∀ x, internal x → x ∉ S → f x = w x)
    (disj : ∀ x, internal x → x ∈ S → 546-x ∉ S) : Projection S f L := by
  refine ⟨av,mir,?_⟩
  intro a b c ha hb hc eq ab ac
  have p := add_rule pr mir agree ha hb hc eq ab ac
  have q := add_rule pr mir agree hb hc ha (by omega) (ab.symm.trans ac) ab.symm
  have r := add_rule pr mir agree hc ha hb (by omega) ac.symm (ac.symm.trans ab)
  have da := disj a ⟨ha,by omega⟩
  have db := disj b ⟨hb,by omega⟩
  have dc := disj c ⟨hc,by omega⟩
  unfold allowed
  grind

theorem project {S : List Nat} (h : feasible S) :
    ∃ f L, Projection S f L := by
  obtain ⟨w,pr,term,eq⟩ := h
  let f := fun n => if n ∈ S then w (546-n) else w n
  have disj (x : Nat) (hx : internal x) (e : x ∈ S) (g : 546-x ∈ S) : False := by
    have a := (term x hx).mpr e
    have b := (term _ (opp hx)).mpr g
    unfold internal at hx
    have z := pr x (546-x) hx.1 (by omega) (by omega) (a.trans b.symm)
    exact z (by rw [show x+(546-x) = 546 by omega,a])
  refine ⟨f, w 546, projection_of_agreement pr ?_ ?_ ?_ disj⟩
  · intro x hx
    unfold f
    split
    · exact fun k => disj x hx (by assumption) ((term _ (opp hx)).mp k)
    · exact fun k => (by assumption : x ∉ S) ((term x hx).mp k)
  · intro x hx
    have e : 546-(546-x) = x := by unfold internal at hx; omega
    by_cases a : x ∈ S
    · have nn : 546-x ∉ S := disj x hx a
      simp [f,a,nn]
    · by_cases b : 546-x ∈ S
      · simp [f,a,b,e]
      · simpa [f,a,b] using eq x hx a b
  · intro x _ n
    simp [f,n]

theorem realize {S : List Nat} {f : Paint} {L : Ink}
    (sf : sumFree S) (p : Projection S f L) : feasible S := by
  let w := fun n => if last S n then L else f n
  have here : w 546 = L := by simp [w,last]
  have aux (x : Nat) (hx : internal x) : w x = L ↔ x ∈ S := by
    have ne : x ≠ 546 := Nat.ne_of_lt hx.2
    by_cases e : x ∈ S <;> simp [w,last,ne,e,p.avoids x hx]
  have outside (x : Nat) (hx : internal x) (e : x ∉ S) : w x = f x := by
    simp [w,last,e,Nat.ne_of_lt hx.2]
  refine ⟨w,?_,fun x hx => by rw [here]; exact aux x hx,?_⟩
  · intro a b ha hb bound ab ac
    have ia : internal a := ⟨ha,by omega⟩
    have ib : internal b := ⟨hb,by omega⟩
    by_cases l : w a = L
    · have ban := sf a ((aux a ia).mp l) b ((aux b ib).mp (ab.symm.trans l))
      apply ban
      rcases Nat.eq_or_lt_of_le bound with z|z
      · exact .inl z
      · exact .inr ((aux _ ⟨by omega,z⟩).mp (ac.symm.trans l))
    · have na := fun g => l ((aux a ia).mpr g)
      have nb := fun g => l (ab.trans ((aux b ib).mpr g))
      have lt : a+b < 546 := Nat.lt_of_le_of_ne bound (by intro e; rw [e,here] at ac; exact l ac)
      have ic : internal (a+b) := ⟨by omega,lt⟩
      have nc := fun g => l (ac.trans ((aux _ ic).mpr g))
      rw [outside a ia na,outside b ib nb] at ab
      rw [outside a ia na,outside _ ic nc] at ac
      have g := p.triangles a b (546-(a+b)) ha hb (by omega) (by omega)
        ab (ac.trans (p.mirror _ ic))
      have e : 546-(546-(a+b)) = a+b := by omega
      unfold allowed at g
      rw [e] at g
      grind
  · intro x hx a b
    rw [outside x hx a, outside _ (opp hx) b, p.mirror _ hx]


def times (u x : Nat) := u*x % 546

private theorem undo {u v : Nat} (h : (u*v)%546 = 1) {x : Nat} (hx : internal x) :
    times u (times v x) = x := by
  unfold times
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← Nat.mod_mul_mod, h, Nat.one_mul,
    Nat.mod_eq_of_lt hx.2]

private theorem valid {u v : Nat} (h : (u*v)%546 = 1) {x : Nat} (hx : internal x) :
    internal (times v x) := by
  refine ⟨?_,Nat.mod_lt _ (by decide)⟩
  have e := undo h hx
  by_cases z : times v x = 0
  · rw [z] at e
    have a : times u 0 = 0 := by simp [times]
    rw [a] at e
    have := hx.1
    omega
  · omega

private theorem flip (v : Nat) {x : Nat} (hx : internal x) (hv : internal (times v x)) :
    times v (546-x) = 546-times v x := by
  have m : v*(546-x)+v*x = v*546 := by rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt hx.2)]
  have k := congrArg (· % 546) m
  rw [Nat.mul_mod_left] at k
  unfold internal times at *
  omega

def accepts (T : List Nat) (a b c : Nat) : Prop :=
  (a+b+c = 546 → allowed T a b c) ∧
  (a+b+c = 1092 → allowed T (546-a) (546-b) (546-c))

instance (T : List Nat) (a b c : Nat) : Decidable (accepts T a b c) := by
  unfold accepts; infer_instance

private theorem accepts.rotate {T : List Nat} {a b c : Nat} (h : accepts T b c a) :
    accepts T a b c := by
  unfold accepts allowed at *
  grind

/-- A pair of terminal positions gives at most one exceptional triangle.
Doubled positions are included. -/
def pairTest (S T : List Nat) (u a b : Nat) : Bool :=
  if a+b < 546 then
    decide (accepts T (times u a) (times u b) (times u (546-(a+b))))
  else if 1092-(a+b) ∈ S then
    decide (accepts T (times u (546-a)) (times u (546-b)) (times u (a+b-546)))
  else true

def transfers (S T : List Nat) (u : Nat) : Bool :=
  S.all fun a => S.all fun b => pairTest S T u a b

private theorem send {S T : List Nat} {u a b c : Nat}
    (test : transfers S T u = true)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : a+b+c = 546)
    (h : allowed S a b c) :
    accepts T (times u a) (times u b) (times u c) := by
  simp only [transfers, List.all_eq_true] at test
  have core (x y z : Nat) (hz : 0 < z) (e : x+y+z = 546) (p : x ∈ S) (q : y ∈ S) :
      accepts T (times u x) (times u y) (times u z) := by
    have val := test x p y q
    have s : x+y < 546 := by omega
    simp only [pairTest, s, ↓reduceIte, decide_eq_true_eq, show 546-(x+y) = z by omega] at val
    exact val
  rcases h with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q,r⟩
  · exact core a b c hc eq p q
  · exact (core b c a ha (by omega) p q).rotate
  · exact (core c a b hb (by omega) p q).rotate.rotate
  · have val := test _ p _ q
    have le : ¬(546-a+(546-b) < 546) := by omega
    simp only [pairTest, le, ↓reduceIte, show 1092-(546-a+(546-b)) = 546-c by omega, r,
      decide_eq_true_eq, show 546-(546-a) = a by omega, show 546-(546-b) = b by omega,
      show 546-a+(546-b)-546 = c by omega] at val
    exact val

theorem pull {S T : List Nat} {u v : Nat} {f : Paint} {L : Ink}
    (inv : u*v%546 = 1) (test : transfers S T u = true) (p : Projection S f L) :
    Projection T (fun x => f (times v x)) L := by
  refine ⟨fun x h => p.avoids _ (valid inv h),?_,?_⟩
  · intro x h
    rw [flip v h (valid inv h)]
    exact p.mirror _ (valid inv h)
  · intro a b c ha hb hc eq e g
    have ia : internal a := ⟨ha,by omega⟩
    have ib : internal b := ⟨hb,by omega⟩
    have ic : internal c := ⟨hc,by omega⟩
    have x := valid inv ia
    have y := valid inv ib
    have z := valid inv ic
    have sum : times v a + times v b + times v c = 546 ∨
        times v a + times v b + times v c = 1092 := by
      have m : (v*a+v*b+v*c)%546 = 0 := by
        rw [← Nat.mul_add, ← Nat.mul_add, eq, Nat.mul_mod_left]
      unfold internal at x y z
      unfold times at x y z ⊢
      omega
    rcases sum with h|h
    · have ok := send test x.1 y.1 z.1 h (p.triangles _ _ _ x.1 y.1 z.1 h e g)
      rw [undo inv ia,undo inv ib,undo inv ic] at ok
      exact ok.1 eq
    · have m : (546-times v a)+(546-times v b)+(546-times v c)=546 := by
        unfold internal at x y z; omega
      have tr := p.triangles _ _ _ (opp x).1 (opp y).1 (opp z).1 m
        ((p.mirror _ x).symm.trans (e.trans (p.mirror _ y)))
        ((p.mirror _ x).symm.trans (g.trans (p.mirror _ z)))
      have ok := send test (opp x).1 (opp y).1 (opp z).1 m tr
      rw [flip u x (by rw [undo inv ia]; exact ia),
        flip u y (by rw [undo inv ib]; exact ib),
        flip u z (by rw [undo inv ic]; exact ic),
        undo inv ia,undo inv ib,undo inv ic] at ok
      have r := ok.2 (by omega)
      rwa [show 546-(546-a) = a by omega,show 546-(546-b) = b by omega,
        show 546-(546-c) = c by omega] at r

def checked (S T : List Nat) (u v : Nat) : Bool :=
  (u*v%546 == 1) && (T.all fun x => T.all fun y => decide (¬last T (x+y))) &&
    transfers S T u

/-- An exclusion of the target proves the exclusion of the source.
This implication has no Schur bound, Ramsey bound or graph-search premise. -/
theorem sound {S T : List Nat} {u v : Nat} (h : checked S T u v = true) :
    feasible S → feasible T := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  intro src
  obtain ⟨f,L,p⟩ := project src
  exact realize h.1.2 (pull (v:=v) h.1.1 h.2 p)

/-- Even for a word that has extra splits, any agreeing projection
on the source side is enough. -/
theorem ofProjection {S T : List Nat} {u v : Nat} {f : Paint} {L : Ink}
    (h : checked S T u v = true) (p : Projection S f L) : feasible T := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact realize h.1.2 (pull (v:=v) h.1.1 h.2 p)

end CyclicSchur.Transfer

/-! A six-site terminal class has five sites below 546. Each forces one
distinct split, so with exactly five splits the projection is compulsory. -/
namespace CyclicSchur.Transfer

def splits (w : Paint) :=
  (List.range' 1 272).filter (fun x => decide (w x ≠ w (546-x)))

def standard (S : List Nat) : Bool :=
  (S.length == 5) && decide S.Nodup && S.all (fun i => decide (0 < i ∧ i < 546))

def exactlyFive (S : List Nat) :=
  ∃ w : Paint, Proper 546 w ∧ (splits w).length = 5 ∧
    ∀ n, internal n → (w n = w 546 ↔ n ∈ S)

def fold (n : Nat) := min n (546-n)

private theorem split_mem {w : Paint} {n : Nat} :
    n ∈ splits w ↔ 0 < n ∧ n ≤ 272 ∧ w n ≠ w (546-n) := by
  simp only [splits,List.mem_filter,List.mem_range',Nat.one_mul,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,ne⟩
    exact ⟨by omega,by omega,ne⟩
  · rintro ⟨hn,kn,ne⟩
    exact ⟨⟨n-1,by omega,by omega⟩,ne⟩

theorem norm_mem {w : Paint} {x : Nat} (hx : internal x) (s : w x ≠ w (546-x)) :
    fold x ∈ splits w := by
  have ne : x ≠ 273 := by intro r; subst x; exact s rfl
  unfold internal at hx
  apply split_mem.mpr
  unfold fold
  refine ⟨by omega, by omega, ?_⟩
  by_cases h : x ≤ 546-x
  · rw [Nat.min_eq_left h]; exact s
  · rw [Nat.min_eq_right (by omega),show 546-(546-x) = x by omega]
    exact s.symm

private theorem core {S : List Nat} {w : Paint} (st : standard S = true)
    (pr : Proper 546 w) (term : ∀ n, internal n → (w n = w 546 ↔ n ∈ S)) :
    (S.map fold).Nodup ∧ S.map fold ⊆ splits w ∧ (S.map fold).length = 5 := by
  simp only [standard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at st
  have ban (i : Nat) (hi : i ∈ S) (j : Nat) (hj : j ∈ S) : i+j ≠ 546 := by
    intro e
    have u := (term i (st.2 i hi)).mpr hi
    have v := (term j (st.2 j hj)).mpr hj
    have z := pr i j (st.2 i hi).1 (st.2 j hj).1 (by omega) (u.trans v.symm)
    exact z (by rw [e,u])
  refine ⟨?_, ?_, by rw [List.length_map, st.1.1]⟩
  · unfold List.Nodup
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ st.1.2
    intro i j hi hj ne eq
    have := ban i hi j hj
    have := st.2 i hi
    have := st.2 j hj
    unfold fold at eq
    omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    have ha := st.2 i hi
    apply norm_mem ha
    intro e
    have hi' := (term i ha).mpr hi
    have h := (term (546-i) ⟨by omega,by omega⟩).mp (e.symm.trans hi')
    exact ban i hi _ h (by omega)

theorem normalForm {S : List Nat} (st : standard S = true) :
    exactlyFive S ↔ feasible S := by
  constructor
  · rintro ⟨w, pr, n, term⟩
    obtain ⟨nd,sub,len⟩ := core st pr term
    refine ⟨w,pr,term,?_⟩
    intro x hx ax bx
    apply Classical.byContradiction
    intro ne
    have new : fold x ∉ S.map fold := by
      intro mm
      obtain ⟨i,hi,eq⟩ := List.mem_map.mp mm
      have ht := st
      simp only [standard, Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq] at ht
      have := ht.2 i hi
      unfold internal at hx
      unfold fold at eq
      have d : i = x ∨ i = 546-x := by omega
      rcases d with rfl|rfl
      · exact ax hi
      · exact bx hi
    have inc : fold x :: S.map fold ⊆ splits w := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact norm_mem hx ne
      · exact sub m
    have z := (List.nodup_cons.mpr ⟨new,nd⟩).length_le_of_subset inc
    rw [List.length_cons,len,n] at z
    omega
  · rintro ⟨w,pr,term,matchw⟩
    obtain ⟨nd,sub,len⟩ := core st pr term
    have inc : splits w ⊆ S.map fold := by
      intro x hx
      obtain ⟨pos,lt,ne⟩ := split_mem.mp hx
      apply List.mem_map.mpr
      by_cases e : x ∈ S
      · exact ⟨x,e,by unfold fold; omega⟩
      · have k : 546-x ∈ S := Classical.byContradiction fun z =>
          ne (matchw x ⟨pos,by omega⟩ e z)
        exact ⟨546-x,k,by unfold fold; omega⟩
    have ns : (splits w).Nodup := List.filter_sublist.nodup (List.nodup_range')
    have l := nd.length_le_of_subset sub
    have r := ns.length_le_of_subset inc
    exact ⟨w,pr,by omega,term⟩

def verifyFive (S T : List Nat) (u v : Nat) : Bool :=
  standard S && standard T && checked S T u v

theorem transferFive {S T : List Nat} {u v : Nat}
    (test : verifyFive S T u v = true) : exactlyFive S → exactlyFive T := by
  simp only [verifyFive,Bool.and_eq_true] at test
  rw [normalForm test.1.1, normalForm test.1.2]
  exact sound test.2

end CyclicSchur.Transfer

/-! A placement specifies the actual splits and the actual sites with the
last colour. The auxiliary list S may include additional sites. A graph
problem with these holes still exists when S is not sum-free. -/
namespace CyclicSchur.Transfer

/-- U includes the final site in the CSV. We only inspect its interior. -/
def placement (D U : List Nat) :=
  ∃ w : Paint, Proper 546 w ∧ splits w = D ∧
    ∀ n, internal n → (w n = w 546 ↔ n ∈ U)

def graph (T : List Nat) := ∃ f L, Projection T f L

def orientation (D U S : List Nat) : Bool :=
  (U.all fun x => decide (x = 546 ∨ x ∈ S)) &&
  (D.all fun x => decide (x ∈ S ∨ 546-x ∈ S)) &&
  (S.all fun x => decide (546-x ∉ S))

/-- Each split has a designated hole. The endpoint used in the projection
has a nonterminal colour. No assumption is made on the other endpoint. -/
theorem fromPlacement {D U S : List Nat} (h : orientation D U S = true) :
    placement D U → graph S := by
  simp only [orientation, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rintro ⟨w,pr,spl,term⟩
  let f := fun x => if x ∈ S then w (546-x) else w x
  have outside (x : Nat) (hx : internal x) (n : x ∉ S) : w x ≠ w 546 := by
    intro e
    exact (h.1.1 _ ((term _ hx).mp e)).elim (Nat.ne_of_lt hx.2) n
  refine ⟨f,w 546,projection_of_agreement pr ?_ ?_ ?_ (fun x _ n => h.2 x n)⟩
  · intro x hx
    by_cases e : x ∈ S
    · unfold internal at hx
      simpa [f,e] using outside (546-x) ⟨by omega,by omega⟩ (h.2 x e)
    · simpa [f,e] using outside x hx e
  · intro x hx
    have rev : 546-(546-x) = x := by unfold internal at hx; omega
    by_cases e : x ∈ S
    · simp [f,e,h.2 x e]
    by_cases n : 546-x ∈ S
    · simp [f,e,n,rev]
    have eq : w x = w (546-x) := by
      apply Classical.byContradiction
      intro ne
      have m := norm_mem hx ne
      rw [spl] at m
      have cases := h.1.2 _ m
      by_cases k : x ≤ 546-x
      · rw [fold,Nat.min_eq_left k] at cases
        exact cases.elim e n
      · rw [fold,Nat.min_eq_right (by omega), rev] at cases
        exact cases.elim n e
    simp [f,e,n,eq]
  · intro x _ n
    simp [f,n]

def checkWord (D U S T : List Nat) (u v : Nat) : Bool :=
  orientation D U S && standard T && checked S T u v

def checkGraph (D U S T : List Nat) (u v : Nat) : Bool :=
  orientation D U S && (u*v%546 == 1) && transfers S T u

theorem toWord {D U S T : List Nat} {u v : Nat}
    (h : checkWord D U S T u v = true) : placement D U → exactlyFive T := by
  simp only [checkWord,Bool.and_eq_true] at h
  intro k
  obtain ⟨_,_,p⟩ := fromPlacement h.1.1 k
  exact (normalForm h.1.2).mpr (ofProjection h.2 p)

theorem toGraph {D U S T : List Nat} {u v : Nat}
    (h : checkGraph D U S T u v = true) : placement D U → graph T := by
  simp only [checkGraph,Bool.and_eq_true,beq_iff_eq] at h
  intro k
  obtain ⟨f,L,p⟩ := fromPlacement h.1.1 k
  exact ⟨_, L, pull (v:=v) h.1.2 h.2 p⟩

/-- A graph target gives a partial five-colouring avoiding all Schur
triples outside T. This is the part of a word used by a selection. -/
theorem properOutside {T : List Nat} {f : Paint} {L : Ink}
    (p : Projection T f L) {a b : Nat} (ha : 0 < a) (hb : 0 < b)
    (lt : a+b < 546) (na : a ∉ T) (nb : b ∉ T) (nc : a+b ∉ T) :
    f a = f b → f a ≠ f (a+b) := by
  intro ab ac
  have g := p.triangles a b (546-(a+b)) ha hb (by omega) (by omega)
    ab (ac.trans (p.mirror _ ⟨by omega,lt⟩))
  rw [allowed,show 546-(546-(a+b)) = a+b by omega] at g
  grind

end CyclicSchur.Transfer

/-! Counting lemmas from proofs/Palette.lean in the companion
schur-546 package, commit 164eb8b. This file keeps the proofs of
the Ramsey recurrence, the translation bound and the link bound. -/
namespace SchurSplit

variable {V C I : Type}

private theorem sumBound (L : List I) (f g : I → Nat)
    (h : ∀ i ∈ L, f i ≤ g i) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

private theorem addPoint (T : List I) (hit : I → V → Bool) (x : V) (X : List V) :
    (T.map fun i => ((x :: X).filter (hit i)).length).sum =
      (T.filter (fun i => hit i x)).length + (T.map fun i => (X.filter (hit i)).length).sum := by
  induction T with
  | nil => simp
  | cons i T ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    cases hx : hit i x <;> simp [hx] <;> omega

/-- Count incidences when every vertex is marked at least p times. -/
theorem coverBound (T : List I) (X : List V) (hit : I → V → Bool)
    (p : Nat) (cost : I → Nat)
    (covers : ∀ x ∈ X, p ≤ (T.filter (fun i => hit i x)).length)
    (limited : ∀ i ∈ T, (X.filter (hit i)).length ≤ cost i) :
    X.length * p ≤ (T.map cost).sum := by
  apply Nat.le_trans _ (sumBound T (fun i => (X.filter (hit i)).length) cost limited)
  clear limited
  induction X with
  | nil => simp
  | cons x X ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, addPoint]
    exact Nat.add_le_add (covers x (by simp)) (ih (fun y hy => covers y (by simp [hy])))

variable [DecidableEq C]

def fibre (f : V → C) (i : C) (X : List V) := X.filter fun x => decide (f x = i)

theorem in_fibre {f : V → C} {i : C} {X : List V} {x : V} :
    x ∈ fibre f i X ↔ x ∈ X ∧ f x = i := by simp [fibre]

theorem partitionBound (X : List V) (A : List C) (f : V → C) (cost : C → Nat)
    (covered : ∀ x ∈ X, f x ∈ A)
    (limited : ∀ i ∈ A, (fibre f i X).length ≤ cost i) : X.length ≤ (A.map cost).sum := by
  have h := coverBound A X (fun i x => decide (f x = i)) 1 cost (by
    intro x hx
    exact List.length_pos_of_mem (a := f x) (by simp [covered x hx])) limited
  simpa using h

/-- The edges between distinct vertices of X have colours in A. -/
def Uses (c : V → V → C) (A : List C) (X : List V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c x y ∈ A

def Clean (c : V → V → C) (X : List V) : Prop :=
  ∀ h ∈ X, ∀ x ∈ X, ∀ y ∈ X, h ≠ x → h ≠ y → x ≠ y →
    c h x = c h y → c h x ≠ c x y

def ram : Nat → Nat
  | 0 => 1
  | n+1 => 1 + (n+1) * ram n

theorem ram_values : [ram 0, ram 1, ram 2, ram 3, ram 4] = [1, 2, 5, 16, 65] := by decide +kernel

theorem ramBound (c : V → V → C) (A : List C) (X : List V)
    (d : X.Nodup) (uses : Uses c A X) (ok : Clean c X) : X.length ≤ ram A.length := by
  suffices h : ∀ n, A.length = n → X.length ≤ ram n from h _ rfl
  intro n
  induction n generalizing A X with
  | zero =>
    intro ha
    cases X with
    | nil => simp
    | cons h X =>
      cases X with
      | nil => simp [ram]
      | cons x X =>
        have hx := uses h (by simp) x (by simp) (by
          intro e
          exact (List.nodup_cons.mp d).1 (by simp [e]))
        exact False.elim (by have := List.length_pos_of_mem hx; omega)
  | succ n ih =>
    intro ha
    cases X with
    | nil => simp
    | cons h X =>
      obtain ⟨hd, dx⟩ := List.nodup_cons.mp d
      have hn : ∀ x ∈ X, h ≠ x := by
        intro x hx e
        exact hd (e.symm ▸ hx)
      have hc : ∀ x ∈ X, c h x ∈ A :=
        fun x hx => uses h (by simp) x (by simp [hx]) (hn x hx)
      have hb := partitionBound X A (c h) (fun _ => ram n) hc (by
        intro i hi
        apply ih (A := A.erase i) (X := fibre (c h) i X)
        · exact List.filter_sublist.nodup dx
        · intro x hx y hy hxy
          obtain ⟨mx, ex⟩ := in_fibre.mp hx
          obtain ⟨my, ey⟩ := in_fibre.mp hy
          have neq : c x y ≠ i := by
            intro e
            exact ok h (by simp) x (by simp [mx]) y (by simp [my]) (hn x mx) (hn y my)
              hxy (ex.trans ey.symm) (ex.trans e.symm)
          exact (List.mem_erase_of_ne neq).mpr (uses x (by simp [mx]) y (by simp [my]) hxy)
        · intro a ma b mb e me
          exact ok a (by simp [(in_fibre.mp ma).1]) b (by simp [(in_fibre.mp mb).1])
            e (by simp [(in_fibre.mp me).1])
        · rw [List.length_erase_of_mem hi, ha, Nat.succ_sub_one])
      rw [List.map_const', List.sum_replicate_nat, ha] at hb
      rw [List.length_cons, ram]
      omega

/-- The mark bound. T can index all translations in one row. -/
theorem markBound (c : V → V → C) (A : List C) (X : List V)
    (d : X.Nodup) (uses : Uses c A X)
    (T : List I) (hit : I → V → Bool) (p : Nat)
    (covers : ∀ x ∈ X, p ≤ (T.filter (fun i => hit i x)).length)
    (good : ∀ i ∈ T, Clean c (X.filter (hit i))) :
    X.length * p ≤ T.length * ram A.length := by
  have h := coverBound T X hit p (fun _ => ram A.length) covers (by
    intro i hi
    apply ramBound c A _ (List.filter_sublist.nodup d) _ (good i hi)
    intro x hx y hy
    exact uses x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1)
  rwa [List.map_const', List.sum_replicate_nat] at h

private theorem splitLength (X : List V) (p : V → Bool) :
    X.length = (X.filter p).length + (X.filter fun x => !(p x)).length := by
  induction X with
  | nil => simp
  | cons x X ih =>
    cases h : p x <;> simp [h] <;> omega

variable [DecidableEq V]

/-- The deletion list at h covers every colour-i triangle through h.
    The list may also contain vertices not in the set being estimated. -/
def LinkCover (c : V → V → C) (h : V) (i : C) (L : List V) : Prop :=
  ∀ x y, h ≠ x → h ≠ y → x ≠ y → c h x = i → c h y = i → c x y = i →
    x ∈ L ∨ y ∈ L

theorem linkBound (c : V → V → C) (A : List C) (X : List V)
    (d : X.Nodup) (uses : Uses c A X)
    (links : V → C → List V) (cost loss : C → Nat)
    (covers : ∀ h ∈ X, ∀ i ∈ A, LinkCover c h i (links h i))
    (small : ∀ h ∈ X, ∀ i ∈ A, (links h i).length ≤ loss i)
    (children : ∀ i ∈ A, ∀ Y, Y.Nodup → Uses c (A.erase i) Y → Y.length ≤ cost i) :
    X.length ≤ 1 + (A.map fun i => loss i + cost i).sum := by
  cases X with
  | nil => simp
  | cons h X =>
    obtain ⟨hn, dx⟩ := List.nodup_cons.mp d
    have ne : ∀ x ∈ X, h ≠ x := by
      intro x hx e
      exact hn (e.symm ▸ hx)
    have hc : ∀ x ∈ X, c h x ∈ A :=
      fun x hx => uses h (by simp) x (by simp [hx]) (ne x hx)
    rw [List.length_cons, Nat.add_comm]
    apply Nat.add_le_add_left
    apply partitionBound X A (c h) (fun i => loss i + cost i) hc
    intro i hi
    let p := fun x => decide (x ∈ links h i)
    have df : (fibre (c h) i X).Nodup := List.filter_sublist.nodup dx
    rw [splitLength _ p]
    apply Nat.add_le_add
    · apply Nat.le_trans _ (small h (by simp) i hi)
      apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup df)
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · apply children i hi _ (List.filter_sublist.nodup df)
      intro x hx y hy hxy
      obtain ⟨mx, nx⟩ := List.mem_filter.mp hx
      obtain ⟨my, ny⟩ := List.mem_filter.mp hy
      obtain ⟨ax, ex⟩ := in_fibre.mp mx
      obtain ⟨ay, ey⟩ := in_fibre.mp my
      have neq : c x y ≠ i := by
        intro e
        rcases covers h (by simp) i hi x y (ne x ax) (ne y ay) hxy ex ey e with r | r
        · simp [p, r] at nx
        · simp [p, r] at ny
      exact (List.mem_erase_of_ne neq).mpr (uses x (by simp [ax]) y (by simp [ay]) hxy)

end SchurSplit

/-!
A small graph obstruction on 546 vertices. One colour may need seven
deletions in a vertex neighbourhood. Outside that colour, only one
further colour can have monochromatic triangles, at a cost of one.
-/
namespace CyclicSchur.Bound
open SchurSplit

variable {V C : Type} [DecidableEq C]

private theorem sum_with {A : List C} {b : C} (nd : A.Nodup) (hb : b ∈ A)
    (f : C → Nat) (m n : Nat) (main : f b = m)
    (others : ∀ i, i ≠ b → f i = n) :
    (A.map f).sum = m + (A.length-1)*n := by
  induction A with
  | nil => simp at hb
  | cons a A ih =>
    obtain ⟨na,da⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_sub_one]
    by_cases e : a = b
    · subst a
      have ht : A.map f = A.map (fun _ => n) := by
        apply List.map_congr_left
        intro i hi
        exact others i (by intro h; exact na (h ▸ hi))
      rw [main,ht,List.map_const',List.sum_replicate_nat]
    · have g := (List.mem_cons.mp hb).resolve_left (Ne.symm e)
      have hd : A.length = (A.length-1)+1 := by have := List.length_pos_of_mem g; omega
      rw [others _ e,ih da g]
      conv => rhs; rhs; lhs; rw [hd]
      rw [Nat.succ_mul]
      omega

omit [DecidableEq C] in
private theorem clean {c : V → V → C} {X : List V} {A : List C}
    (uses : Uses c A X) (h : ∀ j ∈ A, ∀ v, LinkCover c v j []) : Clean c X := by
  intro v hv x hx y hy vx vy xy e f
  exact False.elim (by simpa using h _ (uses v hv x hx vx) v x y vx vy xy rfl e.symm f.symm)

private def small : Nat → Nat
  | 0 => 1
  | k+1 => 2 + ram k + k * small k

variable [DecidableEq V]

/-- Ramsey recursion allowing just one colour with one deletion. -/
theorem oneSpecial (c : V → V → C) (a b : C) (step : V → V)
    (others : ∀ i, i ≠ a → ∀ v, LinkCover c v i (if i = b then [step v] else []))
    (A : List C) (X : List V) (nd : A.Nodup) (dx : X.Nodup)
    (uses : Uses c A X) (off : a ∉ A) (hb : b ∈ A) :
    X.length ≤ small A.length := by
  suffices h : ∀ k, A.length = k → X.length ≤ small k from h _ rfl
  intro k
  induction k generalizing A X with
  | zero =>
    intro len
    have := List.length_pos_of_mem hb
    omega
  | succ k ih =>
    intro len
    let L := fun v i => if i = b then [step v] else []
    let loss := fun i => if i = b then 1 else 0
    let cost := fun i => if i = b then ram k else small k
    have h := linkBound c A X dx uses L cost loss
      (by
        intro v _ i hi
        exact others i (fun g => off (g ▸ hi)) v)
      (by
        intro v _ i _
        by_cases e : i = b <;> simp [loss,L,e])
      (by
        intro i hi Y dy uy
        have le : (A.erase i).length = k := by rw [List.length_erase_of_mem hi,len]; rfl
        have sub : A.erase i ⊆ A := List.erase_subset
        have na : a ∉ A.erase i := fun z => off (sub z)
        by_cases e : i = b
        · have nb : b ∉ A.erase i := by subst i; exact (List.Nodup.not_mem_erase nd)
          have cl : Clean c Y := by
            apply clean uy
            intro j hj v
            have n : j ≠ b := fun eq => nb (eq ▸ hj)
            simpa only [n,↓reduceIte] using others j (fun eq => na (eq ▸ hj)) v
          have r := ramBound c _ _ dy uy cl
          rw [le] at r
          simpa [cost,e] using r
        · have mb := (List.mem_erase_of_ne (Ne.symm e)).mpr hb
          simpa [cost,e] using ih _ _ (List.Nodup.erase _ nd) dy uy na mb le)
    have z := sum_with nd hb (fun i => loss i + cost i) (1+ram k) (small k)
      (by simp [loss,cost]) (fun i ne => by simp [loss,cost,ne])
    rw [z,len,Nat.succ_sub_one] at h
    rw [small]
    omega

/-- A mark cover limits every clique on four colours to 113 vertices.
The distinguished colour has at most 7 + 81 neighbours, each other
colour at most 1 + 113. -/
theorem impossible (c : V → V → C) (a b : C) (step : V → V)
    (others : ∀ i, i ≠ a → ∀ v, LinkCover c v i (if i = b then [step v] else []))
    (red : V → List V) (covers : ∀ v, LinkCover c v a (red v))
    (seven : ∀ v, (red v).length ≤ 7)
    (four : ∀ A : List C, A.length = 4 → ∀ X, X.Nodup → Uses c A X → X.length ≤ 113)
    (A : List C) (nd : A.Nodup) (len : A.length = 5) (ha : a ∈ A)
    (X : List V) (dx : X.Nodup) (uses : Uses c A X) (n : X.length = 546) : False := by
  let L := fun v i => if i = a then red v else if i = b then [step v] else []
  let loss := fun i => if i = a then 7 else 1
  let cost := fun i => if i = a then 81 else 113
  have h := linkBound c A X dx uses L cost loss
    (by
      intro v _ i _
      by_cases g : i = a
      · simpa [L,g] using covers v
      · simpa [L,g] using others i g v)
    (by
      intro v _ i _
      by_cases g : i = a
      · simpa [L,loss,g] using seven v
      · simp only [L,loss,g,↓reduceIte]
        split <;> simp)
    (by
      intro i hi Y dy uy
      have le : (A.erase i).length = 4 := by rw [List.length_erase_of_mem hi,len]
      by_cases g : i = a
      · have na : a ∉ A.erase i := by subst i; exact List.Nodup.not_mem_erase nd
        by_cases hb : b ∈ A.erase i
        · have s := oneSpecial c a b step others (A.erase i) Y (List.Nodup.erase _ nd) dy uy na hb
          rw [le] at s
          simpa [cost,g] using (show Y.length ≤ 81 from s)
        · have cl : Clean c Y := by
            apply clean uy
            intro j hj v
            have ne : j ≠ b := fun eq => hb (eq ▸ hj)
            simpa only [ne,↓reduceIte] using others j (fun eq => na (eq ▸ hj)) v
          have s := ramBound c _ _ dy uy cl
          rw [le] at s
          have : Y.length ≤ 65 := s
          simp [cost,g]; omega
      · simpa [cost,g] using four (A.erase i) le Y dy uy)
  have z := sum_with nd ha (fun i => loss i + cost i) 88 114 (by simp [loss,cost])
    (fun i ne => by simp [loss,cost,ne])
  rw [z,len,n] at h
  omega

end CyclicSchur.Bound

/-! From a short list of permitted gap triples, marks and a deletion list
to an actual obstruction for the projected graph. -/
namespace CyclicSchur.Obstruction
open Transfer SchurSplit

abbrev Vertex := Fin 546

def gap (x y : Vertex) : Nat := (y.val + 546 - x.val) % 546
def atGap (x : Vertex) (d : Nat) : Vertex := ⟨(x.val+d)%546, by omega⟩
def edge (f : Paint) (x y : Vertex) := f (gap x y)

private theorem inside {x y : Vertex} (ne : x ≠ y) : internal (gap x y) := by
  have k : x.val ≠ y.val := fun e => ne (Fin.ext e)
  unfold gap internal
  by_cases h : x.val < y.val <;> omega

private theorem symm {S : List Nat} {f : Paint} {L : Ink} (p : Projection S f L)
    {x y : Vertex} (ne : x ≠ y) : edge f x y = edge f y x := by
  have e := p.mirror _ (inside ne)
  have k : x.val ≠ y.val := fun e => ne (Fin.ext e)
  have r : 546-gap x y = gap y x := by unfold gap; by_cases h : x.val < y.val <;> omega
  rwa [r] at e

def mark (P : List Nat) (i x : Nat) : Bool := decide ((i+x)%21 ∈ P)
def enough (P : List Nat) : Prop :=
  ∀ x : Fin 21, 12 ≤ ((List.range 21).filter (fun i => mark P i x.val)).length
instance (P : List Nat) : Decidable (enough P) := by unfold enough; infer_instance

def block (P : List Nat) (a b : Nat) :=
  ∀ i ∈ P, (i+a)%21 ∉ P ∨ (i+a+b)%21 ∉ P
instance (P : List Nat) (a b : Nat) : Decidable (block P a b) := by unfold block; infer_instance

/-- Test all orders of each permitted triple. K consists of directed offsets
and P of marked residues. -/
def geometry (K P : List Nat) (a b : Nat) :=
  (a ∈ K ∨ a+b ∈ K) ∧ block P a b
instance (K P : List Nat) (a b : Nat) : Decidable (geometry K P a b) := by
  unfold geometry; infer_instance

def Good (f : Paint) (r : Ink) (K P : List Nat) :=
  ∀ a b c, 0 < a → 0 < b → 0 < c → a+b+c = 546 →
    f a = f b → f a = f c → (f a = r ∨ a = 182) ∧ geometry K P a b

private def marked (P : List Nat) (i : Nat) (x : Vertex) := mark P i x.val

private def localInfo (f : Paint) (r : Ink) (K P : List Nat) (h x y : Vertex) :=
  (edge f h x = r ∨ edge f h x = f 182 ∧ (x = atGap h 182 ∨ y = atGap h 182)) ∧
  (x ∈ K.map (atGap h) ∨ y ∈ K.map (atGap h)) ∧
  ∀ i, marked P i h = true → marked P i x = true → marked P i y = true → False

variable {S K P : List Nat} {f : Paint} {L r : Ink}

private theorem ordered (p : Projection S f L) (g : Good f r K P)
    (h x y : Vertex) (hx : h ≠ x) (hy : h ≠ y) (lt : gap h x < gap h y)
    (e : edge f h x = edge f h y) (d : edge f h x = edge f x y) :
    localInfo f r K P h x y := by
  let a := gap h x
  let b := gap h y - a
  let c := 546-gap h y
  have xa : x = atGap h a := by apply Fin.ext; unfold atGap a gap; simp only; omega
  have ya : y = atGap h (a+b) := by apply Fin.ext; unfold atGap b a gap; simp only; unfold gap at lt; omega
  have eq : f a = f b := by
    have z : gap x y = b := by unfold b a; unfold gap at *; omega
    unfold edge at d
    rwa [z] at d
  have ex : f a = f c := e.trans (p.mirror _ (inside hy))
  have ia := inside hx
  have ib := inside hy
  have test := g a b c ia.1 (by unfold b a; omega) (by unfold c; exact Nat.sub_pos_of_lt ib.2)
    (by unfold b c a; unfold internal at *; omega) eq ex
  obtain ⟨col, del, marks⟩ := test
  refine ⟨?_,?_,?_⟩
  · rcases col with ha|ha
    · exact .inl ha
    · exact .inr ⟨congrArg f ha,.inl (xa.trans (congrArg (atGap h) ha))⟩
  · rcases del with z|z
    · exact .inl (List.mem_map.mpr ⟨a,z,xa.symm⟩)
    · exact .inr (List.mem_map.mpr ⟨a+b,z,ya.symm⟩)
  · intro i mh mx my
    simp only [marked,mark,decide_eq_true_eq] at mh mx my
    have ex' : ((i+h.val)%21+a)%21 = (i+x.val)%21 := by
      have z := congrArg Fin.val xa
      change x.val = (h.val+a)%546 at z
      omega
    have ey' : ((i+h.val)%21+a+b)%21 = (i+y.val)%21 := by
      have z := congrArg Fin.val ya
      change y.val = (h.val+(a+b))%546 at z
      omega
    have z := marks _ mh
    rw [ex',ey'] at z
    exact z.elim (fun k => k mx) (fun k => k my)

private theorem information (p : Projection S f L) (g : Good f r K P)
    (h x y : Vertex) (hx : h ≠ x) (hy : h ≠ y) (xy : x ≠ y)
    (e : edge f h x = edge f h y) (d : edge f h x = edge f x y) :
    localInfo f r K P h x y := by
  by_cases lt : gap h x < gap h y
  · exact ordered p g h x y hx hy lt e d
  have neq : x.val ≠ y.val := fun e => xy (Fin.ext e)
  have rev : gap h y < gap h x := by unfold gap at *; by_cases h : x.val < y.val <;> omega
  obtain ⟨c,k,m⟩ := ordered p g h y x hy hx rev e.symm (e.symm.trans (d.trans (symm p xy)))
  rw [← e] at c
  exact ⟨by grind,k.symm,fun i mh mx my => m i mh my mx⟩

theorem noGraph (p : Projection S f L) (g : Good f r K P) (notLast : r ≠ L)
    (seven : K.length ≤ 7) (many : enough P) : False := by
  let E := edge f
  have loc := information p g
  have other (i : Ink) (ne : i ≠ r) (v : Vertex) :
      LinkCover E v i (if i = f 182 then [atGap v 182] else []) := by
    intro x y vx vy xy ex ey ez
    have c := (loc v x y vx vy xy (ex.trans ey.symm) (ex.trans ez.symm)).1
    change edge f v x = i at ex
    rw [ex] at c
    obtain ⟨e,cover⟩ := c.resolve_left ne
    simpa only [e,↓reduceIte,List.mem_singleton] using cover
  have red (v : Vertex) : LinkCover E v r (K.map (atGap v)) := by
    intro x y vx vy xy ex ey ez
    exact (loc v x y vx vy xy (ex.trans ey.symm) (ex.trans ez.symm)).2.1
  have four (A : List Ink) (len : A.length = 4) (X : List Vertex) (nd : X.Nodup)
      (u : Uses E A X) : X.length ≤ 113 := by
    have z := markBound E A X nd u (List.range 21) (marked P) 12
      (by
        intro x _
        have hyp := many ⟨x.val%21,by omega⟩
        simpa [marked,mark,Nat.add_mod_mod] using hyp)
      (by
        intro i _ v hv x hx y hy vx vy xy e d
        exact (loc v x y vx vy xy e d).2.2 i (List.mem_filter.mp hv).2
          (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2)
    rw [List.length_range,len,show ram 4 = 65 by rfl] at z
    omega
  exact Bound.impossible E r (f 182) (fun v => atGap v 182) other
    (fun v => K.map (atGap v)) red (fun v => by simpa using seven) four
    ((List.finRange 6).erase L) ((List.nodup_finRange _).erase L)
    (by rw [List.length_erase_of_mem (List.mem_finRange _),List.length_finRange])
    ((List.mem_erase_of_ne notLast).mpr (List.mem_finRange r)) (List.finRange 546)
    (List.nodup_finRange _) (fun x _ y _ ne =>
      (List.mem_erase_of_ne (p.avoids _ (inside ne))).mpr (List.mem_finRange _))
    List.length_finRange

end CyclicSchur.Obstruction

/-! The one external premise. A five-colouring on 1 through 161
must admit a monochromatic sum, allowing equal summands. -/
namespace CyclicSchur.Obstruction
open Transfer

def FiveBound : Prop :=
  ∀ g : Nat → Fin 5, ∃ i j, 1 ≤ i ∧ 1 ≤ j ∧ i+j ≤ 161 ∧
      g i = g j ∧ g i = g (i+j)

def without (L x : Ink) : Fin 5 :=
  ⟨min 4 (if x.val < L.val then x.val else x.val-1), by omega⟩

theorem inj : ∀ L x y, x ≠ L → y ≠ L → without L x = without L y → x = y :=
  by decide +kernel

/-- The inverse slope sends a positive gap triple back to a triple
with a gap of size at least 385, possibly with reversed orientation. -/
def visible (v a b c : Nat) :=
  let x := times v a
  let y := times v b
  let z := times v c
  (x+y+z = 546 ∧ (385 ≤ x ∨ 385 ≤ y ∨ 385 ≤ z)) ∨
  (x+y+z = 1092 ∧ (x ≤ 161 ∨ y ≤ 161 ∨ z ≤ 161))

instance (v a b c : Nat) : Decidable (visible v a b c) := by unfold visible; infer_instance

theorem inverse {u v x : Nat} (h : v*u%546 = 1) (ix : internal x) :
    times v (times u x) = x := by
  unfold times
  rw [Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mod_mul_mod,h,Nat.one_mul,Nat.mod_eq_of_lt ix.2]

theorem intMul {u v x : Nat} (h : v*u%546 = 1) (ix : internal x) :
    internal (times u x) := by
  have r := inverse h ix
  refine ⟨?_, Nat.mod_lt _ (by decide)⟩
  by_cases z : times u x = 0
  · rw [z] at r
    simp [times] at r
    have := ix.1
    omega
  · omega

theorem inverseOpp {u v x : Nat} (h : v*u%546 = 1) (ix : internal x) :
    times v (546-times u x) = 546-x := by
  have i := intMul h ix
  have e := inverse h ix
  have le : times u x ≤ 546 := Nat.le_of_lt i.2
  have r : v*(546-times u x)+v*times u x = v*546 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel le]
  have m := congrArg (· % 546) r
  rw [Nat.mul_mod_left] at m
  unfold internal at ix
  unfold times at *
  omega

def path (q v a b c : Nat) :=
  ∃ i j : Nat, 1 ≤ i ∧ 1 ≤ j ∧ i+j ≤ 161 ∧
    ((times v a = q*i ∧ times v b = q*j ∧ times v c = 546-q*(i+j)) ∨
     (times v a = 546-q*i ∧ times v b = 546-q*j ∧ times v c = q*(i+j)))

theorem scaled {S : List Nat} {f : Paint} {L : Ink} (p : Projection S f L)
    (five : FiveBound) {u v q : Nat} (h : v*u%546 = 1) (hq : 1 ≤ q ∧ q ≤ 3) :
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 546 ∧
      f a = f b ∧ f a = f c ∧ path q v a b c := by
  obtain ⟨i,j,hi,hj,le,ij,ik⟩ := five (fun n => without L (f (times u (q*n))))
  have val : q*(i+j) ≤ 3*161 := Nat.mul_le_mul hq.2 le
  have eq : q*(i+j) = q*i+q*j := Nat.mul_add _ _ _
  have x : internal (q*i) := ⟨Nat.mul_pos hq.1 hi,by omega⟩
  have y : internal (q*j) := ⟨Nat.mul_pos hq.1 hj,by omega⟩
  have z : internal (546-q*(i+j)) := by unfold internal at *; omega
  have s : internal (q*(i+j)) := by unfold internal at *; omega
  have a := intMul h x
  have b := intMul h y
  have c := intMul h z
  have d := intMul h s
  have e := inj L _ _ (p.avoids _ a) (p.avoids _ b) ij
  have j' := inj L _ _ (p.avoids _ a) (p.avoids _ d) ik
  have k : times u (546-q*(i+j)) = 546-times u (q*(i+j)) := by
    have m : u*(546-q*(i+j)) + u*(q*(i+j)) = u*546 := by
      rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt s.2)]
    have t := congrArg (· % 546) m
    rw [Nat.mul_mod_left] at t
    unfold internal times at *
    omega
  have g : f (times u (q*i)) = f (times u (546-q*(i+j))) := by
    rw [k]
    exact j'.trans (p.mirror _ d)
  let n := times u (q*i) + times u (q*j) + times u (546-q*(i+j))
  have value : n = 546 ∨ n = 1092 := by
    have w : u*(q*(i+j)) = u*(q*i) + u*(q*j) := by rw [eq,Nat.mul_add]
    unfold n
    unfold internal times at *
    omega
  rcases value with eqn|eqn
  · exact ⟨_,_,_,a.1,b.1,c.1,eqn,e,g,i,j,hi,hj,le,
      .inl ⟨inverse h x,inverse h y,inverse h z⟩⟩
  · unfold internal at a b c
    refine ⟨546-times u (q*i),546-times u (q*j),546-times u (546-q*(i+j)),by omega,by omega,
      by omega,by unfold n at eqn; omega,?_,?_,i,j,hi,hj,le,.inr ⟨inverseOpp h x,inverseOpp h y,?_⟩⟩
    · exact (p.mirror _ a).symm.trans (e.trans (p.mirror _ b))
    · exact (p.mirror _ a).symm.trans (g.trans (p.mirror _ c))
    · rw [inverseOpp h z, Nat.sub_sub_self (Nat.le_of_lt s.2)]

theorem slope {S : List Nat} {f : Paint} {L : Ink} (p : Projection S f L)
    (five : FiveBound) {u v : Nat} (h : v*u%546 = 1) :
    ∃ a b c, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 546 ∧
      f a = f b ∧ f a = f c ∧ visible v a b c := by
  obtain ⟨a,b,c,ha,hb,hc,eq,ab,ac,i,j,hi,hj,le,pair⟩ := scaled p five h (q:=1) (by decide)
  refine ⟨a,b,c,ha,hb,hc,eq,ab,ac,?_⟩
  unfold visible
  simp only [Nat.one_mul] at pair
  omega

end CyclicSchur.Obstruction

/-! Small certificates for compulsory colours and graph neighbourhoods.
The generator can choose any witnesses. Lean evaluates each test and
proves the implication from the actual colouring assumptions. -/
namespace CyclicSchur.Obstruction
open Transfer

abbrev Scan := Nat → Nat → Nat → Bool

def rotations (w : Scan) (a b c : Nat) :=
  w a b c && w b c a && w c a b

def scan (S : List Nat) (w : Scan) : Bool :=
  S.all fun a => S.all fun b =>
    if a+b < 546 then rotations w a b (546-(a+b))
    else if 1092-(a+b) ∈ S then rotations w (546-a) (546-b) (a+b-546)
    else true

theorem every {a b c : Nat} {S : List Nat} {w : Scan} (ck : scan S w = true)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : a+b+c = 546) (ok : allowed S a b c) :
    w a b c = true := by
  simp only [scan,List.all_eq_true] at ck
  have ord (x y z : Nat) (pos : 0 < z) (total : x+y+z = 546)
      (p : x ∈ S) (q : y ∈ S) : rotations w x y z = true := by
    have e := ck x p y q
    simpa only [show x+y < 546 by omega,↓reduceIte,show 546-(x+y)=z by omega] using e
  have parts (x y z : Nat) (h : rotations w x y z = true) :
      (w x y z = true ∧ w y z x = true) ∧ w z x y = true := by
    simpa only [rotations,Bool.and_eq_true] using h
  rcases ok with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q,k⟩
  · exact (parts _ _ _ (ord _ _ _ hc eq p q)).1.1
  · exact (parts _ _ _ (ord _ _ _ ha (by omega) p q)).2
  · exact (parts _ _ _ (ord _ _ _ hb (by omega) p q)).1.2
  · have u := ck _ p _ q
    simp only [show ¬(546-a+(546-b)<546) by omega,↓reduceIte,
      show 1092-(546-a+(546-b))=546-c by omega,k,show 546-(546-a)=a by omega,
      show 546-(546-b)=b by omega,show 546-a+(546-b)-546=c by omega] at u
    exact (parts _ _ _ u).1.1

def seen (R : List Nat) (a b c : Nat) :=
  fold a ∈ R ∨ fold b ∈ R ∨ fold c ∈ R

instance (R : List Nat) (a b c : Nat) : Decidable (seen R a b c) := by
  unfold seen; infer_instance

def forceTest (R N : List Nat) (v x y : Nat) : Scan :=
  fun a b c => decide (visible v a b c →
    (seen R a b c ∧ seen N a b c) ∨ (seen [x] a b c ∧ seen [y] a b c))

def graphTest (R N K P : List Nat) : Scan :=
  fun a b c => decide ((seen R a b c ∧ seen N a b c) ∨
    ((seen R a b c ∨ a = 182) ∧ geometry K P a b))

def paints (f : Paint) (r : Ink) (R N : List Nat) :=
  (∀ x ∈ R, f x = r) ∧ (∀ x ∈ N, f x ≠ r)

variable {S R N K P : List Nat} {f : Paint} {L r : Ink}

private theorem folded (p : Projection S f L) {a : Nat} (ha : internal a) :
    f (fold a) = f a := by
  unfold fold
  by_cases e : a ≤ 546-a
  · rw [Nat.min_eq_left e]
  · rw [Nat.min_eq_right (by omega),p.mirror a ha]

private theorem colour (p : Projection S f L) {a b c : Nat} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (eq : a+b+c = 546) (ab : f a = f b) (ac : f a = f c)
    (e : seen R a b c) : ∃ t ∈ R, f t = f a := by
  rcases e with e|e|e
  · exact ⟨_,e,folded p ⟨ha,by omega⟩⟩
  · exact ⟨_,e,(folded p ⟨hb,by omega⟩).trans ab.symm⟩
  · exact ⟨_,e,(folded p ⟨hc,by omega⟩).trans ac.symm⟩

private theorem consistent (p : Projection S f L) (col : paints f r R N)
    {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : a+b+c = 546)
    (ab : f a = f b) (ac : f a = f c) : ¬(seen R a b c ∧ seen N a b c) := by
  rintro ⟨x,y⟩
  obtain ⟨s,hs,gs⟩ := colour p ha hb hc eq ab ac x
  obtain ⟨t,ht,gt⟩ := colour p ha hb hc eq ab ac y
  exact col.2 t ht (gt.trans (gs.symm.trans (col.1 s hs)))

theorem force (p : Projection S f L) (five : FiveBound)
    (col : paints f r R N) {u v x y : Nat} (h : v*u%546 = 1)
    (ck : scan S (forceTest R N v x y) = true) : f x = f y := by
  obtain ⟨a,b,c,ha,hb,hc,eq,ab,ac,vis⟩ := slope p five h
  have t := every ck ha hb hc eq (p.triangles _ _ _ ha hb hc eq ab ac)
  unfold forceTest at t
  obtain ⟨sx,sy⟩ := (of_decide_eq_true t vis).resolve_left (consistent p col ha hb hc eq ab ac)
  obtain ⟨i,hi,gi⟩ := colour p ha hb hc eq ab ac sx
  obtain ⟨j,hj,gj⟩ := colour p ha hb hc eq ab ac sy
  rw [List.mem_singleton] at hi hj
  exact hi ▸ hj ▸ (gi.trans gj.symm)

theorem finish (p : Projection S f L) (col : paints f r R N) (ne : r ≠ L)
    (ck : scan S (graphTest R N K P) = true)
    (seven : K.length ≤ 7) (many : enough P) : False := by
  apply noGraph p _ ne seven many
  intro a b c ha hb hc eq ab ac
  have t := every ck ha hb hc eq (p.triangles _ _ _ ha hb hc eq ab ac)
  unfold graphTest at t
  obtain ⟨e,z⟩ := (of_decide_eq_true t).resolve_left (consistent p col ha hb hc eq ab ac)
  refine ⟨?_,z⟩
  rcases e with seenR|e
  · obtain ⟨i,hi,gi⟩ := colour p ha hb hc eq ab ac seenR
    exact .inl (gi.symm.trans (col.1 i hi))
  · exact .inr e

/-- A forbidden positive triple rules out the last equality in a colour class. -/
theorem clash (p : Projection S f L) {a b c : Nat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (eq : a+b+c = 546)
    (h : ¬allowed S a b c) (u : f (fold a) = r) (v : f (fold b) = r) :
    f (fold c) ≠ r := by
  intro w
  rw [folded p ⟨ha, by omega⟩] at u
  rw [folded p ⟨hb, by omega⟩] at v
  rw [folded p ⟨hc, by omega⟩] at w
  exact h (p.triangles a b c ha hb hc eq (u.trans v.symm) (u.trans w.symm))

end CyclicSchur.Obstruction

/-! Three exclusions, each directly from the five-colour premise.
All data in the proofs are short lists checked by reduction. -/
namespace CyclicSchur.Obstruction
open Transfer

set_option maxHeartbeats 3000000

private theorem blank (f : Paint) (r : Ink) : paints f r [] [] := by simp [paints]

theorem first (five : FiveBound) : ¬graph [39,182,312,390,468] := by
  rintro ⟨f,L,p⟩
  have red : f 234 ≠ L := p.avoids 234 (by unfold internal; decide)
  have g : f 78 = f 234 := force p five (blank f (f 234)) (u:=11) (v:=149)
    (by decide) (by decide +kernel)
  have no : f 156 ≠ f 234 :=
    clash p (a:=78) (b:=78) (c:=390) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) g g
  have partialCol : paints f (f 234) [234] [156] := by simpa [paints] using no
  have h : f 39 = f 234 := force p five partialCol (u:=5) (v:=437)
    (by decide) (by decide +kernel)
  have col : paints f (f 234) [39,234] [156] := by simp [paints,h,no]
  exact finish p col red (K:=[39,312,182,234,507,364])
    (P:=[2,3,6,7,10,11,12,14,16,18,19,20])
    (by decide +kernel) (by decide) (by decide +kernel)

theorem second (five : FiveBound) : ¬graph [117,182,312,390,468] := by
  rintro ⟨f,L,p⟩
  have red : f 156 ≠ L := p.avoids 156 (by unfold internal; decide)
  have g : f 39 = f 156 := force p five (blank f (f 156)) (u:=1) (v:=1)
    (by decide) (by decide +kernel)
  have h : f 117 = f 156 := force p five (blank f (f 156)) (u:=1) (v:=1)
    (by decide) (by decide +kernel)
  have k : f 234 = f 156 := force p five (blank f (f 156)) (u:=5) (v:=437)
    (by decide) (by decide +kernel)
  have no : f 78 ≠ f 156 :=
    clash p (a:=39) (b:=39) (c:=468) (by decide) (by decide) (by decide)
      (by decide) (by decide +kernel) g g
  by_cases e : f 52 = f 156
  · have n : f 247 ≠ f 156 := by
      intro z
      exact clash p (a:=52) (b:=247) (c:=247) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel) e z z
    have col : paints f (f 156) [117,234] [78,247] := by simp [paints,h,k,no,n]
    exact finish p col red (K:=[156,234,429,507,364,494])
      (P:=[0,2,4,6,8,10,12,14,16,18,19,20])
      (by decide +kernel) (by decide) (by decide +kernel)
  · have col : paints f (f 156) [117,234] [78,52] := by simp [paints,h,k,no,e]
    exact finish p col red (K:=[39,117,182,247,312,390])
      (P:=[0,2,4,5,6,7,8,9,10,11,13,15])
      (by decide +kernel) (by decide) (by decide +kernel)

theorem third (five : FiveBound) : ¬graph [78,338,351,364,390] := by
  rintro ⟨f,L,p⟩
  have red : f 156 ≠ L := p.avoids 156 (by unfold internal; decide)
  have g : f 78 = f 156 := force p five (blank f (f 156)) (u:=1) (v:=1)
    (by decide) (by decide +kernel)
  by_cases e : f 208 = f 156
  · have n : f 130 ≠ f 156 :=
      clash p (a:=208) (b:=208) (c:=130) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel) e e
    have m : f 104 ≠ f 156 := by
      intro z
      exact clash p (a:=104) (b:=104) (c:=338) (by decide) (by decide) (by decide)
        (by decide) (by decide +kernel) z z e
    have col : paints f (f 156) [78,156] [130,104] := by simp [paints,g,n,m]
    exact finish p col red (K:=[78,117,351,390,364,338])
      (P:=[0,2,4,5,7,8,10,12,13,15,18,20])
      (by decide +kernel) (by decide) (by decide +kernel)
  · have col : paints f (f 156) [78,156] [208] := by simp [paints,g,e]
    exact finish p col red (K:=[156,182,195,429,442,468])
      (P:=[0,1,2,4,5,9,10,12,13,17,18,20])
      (by decide +kernel) (by decide) (by decide +kernel)

end CyclicSchur.Obstruction

/-! Turning an impossible projection into a restriction on the actual
terminal sites. No placement enumeration is needed. -/
namespace CyclicSchur.Obstruction
open Transfer

variable {D S T : List Nat} {w : Paint}

/-- A list of holes cannot be used if a chosen opposite site is terminal. -/
def fails (w : Paint) : List Nat → Prop
  | [] => False
  | x::xs => w (546-x) = w 546 ∨ fails w xs

private theorem opposite (h : ¬fails w S) (x : Nat) (hx : x ∈ S) :
    w (546-x) ≠ w 546 := by
  induction S with
  | nil => simp at hx
  | cons a S ih =>
    rw [fails] at h
    rcases List.mem_cons.mp hx with rfl|e
    · exact fun z => h (.inl z)
    · exact ih (fun z => h (.inr z)) e

theorem mustFail (pr : Proper 546 w) (support : splits w = D)
    (oriented : orientation D [] S = true) (impossible : ¬graph S) :
    fails w S := by
  apply Classical.byContradiction
  intro choose
  have both (x : Nat) (hx : internal x) (same : w x = w 546) : x ∈ S := by
    have diff : w x ≠ w (546-x) := by
      intro e
      unfold internal at hx
      have a := pr x (546-x) hx.1 (by omega) (by omega) e
      exact a (by rw [show x+(546-x) = 546 by omega,same])
    have split := norm_mem hx diff
    rw [support] at split
    have cp := oriented
    simp only [orientation,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at cp
    have cases := cp.1.2 _ split
    have rev : 546-(546-x) = x := by unfold internal at hx; omega
    have n : 546-x ∉ S := by
      intro z
      exact opposite choose _ z (by rw [rev,same])
    by_cases e : x ≤ 546-x
    · rw [fold,Nat.min_eq_left e] at cases
      exact cases.resolve_right n
    · rw [fold,Nat.min_eq_right (by omega),rev] at cases
      exact cases.resolve_left n
  let U := S.filter fun x => decide (w x = w 546)
  have h : placement D U := by
    refine ⟨w,pr,support,?_⟩
    intro x hx
    simp only [U,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun z => ⟨both x hx z,z⟩,And.right⟩
  have o : orientation D U S = true := by
    simp only [orientation,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at oriented ⊢
    exact ⟨⟨fun x hx => .inr (List.mem_filter.mp hx).1,oriented.1.2⟩,oriented.2⟩
  exact impossible (fromPlacement o h)

theorem byUnit {u v : Nat} (t : ¬graph T) (inv : u*v%546 = 1)
    (ck : transfers S T u = true) : ¬graph S := by
  rintro ⟨f,L,p⟩
  exact t ⟨_,L,pull inv ck p⟩

theorem absent (five : FiveBound) {u v : Nat} (inv : v*u%546 = 1)
    (ck : scan S (fun a b c => decide (¬visible v a b c)) = true) : ¬graph S := by
  rintro ⟨f,L,p⟩
  obtain ⟨a,b,c,ha,hb,hc,eq,ab,ac,vis⟩ := slope p five inv
  have k := every ck ha hb hc eq (p.triangles _ _ _ ha hb hc eq ab ac)
  exact of_decide_eq_true k vis

def direct (S : List Nat) :=
  scan S (forceTest [] [] 1 78 156) = true ∧
  scan S (forceTest [] [] 437 234 156) = true ∧
  (¬allowed S 78 156 312 ∨ ¬allowed S 78 234 234)
instance (S : List Nat) : Decidable (direct S) := by unfold direct; infer_instance

theorem conflict (five : FiveBound) (ck : direct S) : ¬graph S := by
  rintro ⟨f,L,p⟩
  have col : paints f (f 156) [] [] := by simp [paints]
  have e := force p five col (u:=1) (by decide) ck.1
  have g := force p five col (u:=5) (by decide) ck.2.1
  rcases ck.2.2 with h|h
  · exact clash p (a:=78) (b:=156) (c:=312) (by decide) (by decide) (by decide)
      (by decide) h e rfl g
  · exact clash p (a:=78) (b:=234) (c:=234) (by decide) (by decide) (by decide)
      (by decide) h e g g

def indirect (S : List Nat) :=
  ¬allowed S 156 195 195 ∧ scan S (forceTest [156] [195] 437 234 156) = true ∧
  scan S (forceTest [] [] 149 78 234) = true ∧ ¬allowed S 78 156 312
instance (S : List Nat) : Decidable (indirect S) := by unfold indirect; infer_instance

theorem conflict2 (five : FiveBound) (ck : indirect S) : ¬graph S := by
  rintro ⟨f,L,p⟩
  have ne : f 195 ≠ f 156 := by
    intro g
    exact clash p (a:=156) (b:=195) (c:=195) (by decide) (by decide) (by decide)
      (by decide) ck.1 rfl g g
  have col : paints f (f 156) [156] [195] := by simpa [paints] using ne
  have empty : paints f (f 156) [] [] := by simp [paints]
  have e := force p five col (u:=5) (by decide) ck.2.1
  have g := force p five empty (u:=11) (by decide) ck.2.2.1
  exact clash p (a:=78) (b:=156) (c:=312) (by decide) (by decide) (by decide)
    (by decide) ck.2.2.2 (g.trans e) rfl e

theorem forbidden (pr : Proper 546 w) (a b : Nat)
    (ok : 0 < a ∧ 0 < b ∧ a+b ≤ 546) :
    w a = w 546 → w b = w 546 → w (a+b) ≠ w 546 := by
  intro ha hb eq
  exact pr a b ok.1 ok.2.1 ok.2.2 (ha.trans hb.symm) (ha.trans eq.symm)

end CyclicSchur.Obstruction

/-! Complete support exclusions. The two proofs are independent of
all placement and graph-search tables. -/
namespace CyclicSchur.Obstruction
open Transfer
set_option maxHeartbeats 3000000

theorem support39 (five : FiveBound) {w : Paint} (pr : Proper 546 w) :
    splits w ≠ [39,78,156,182,234] := by
  intro sd
  have h0 := mustFail pr sd (S:=[39,182,312,390,468]) (by decide +kernel)
    (first five)
  have h1 := mustFail pr sd (S:=[39,312,364,390,468]) (by decide +kernel)
    (byUnit (first five) (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,234,390,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,234,364,390,507]) (by decide +kernel)
    (byUnit (second five) (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,312,390,468,507]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[312,364,390,468,507]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,156,182,234,468]) (by decide +kernel)
    (conflict2 five (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,156,234,364,468]) (by decide +kernel)
    (conflict2 five (by decide +kernel))
  have h8 := mustFail pr sd (S:=[156,182,234,468,507]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h9 := mustFail pr sd (S:=[156,234,364,468,507]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h10 := mustFail pr sd (S:=[39,78,182,234,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[39,78,234,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[78,156,182,312,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[78,156,312,364,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 39 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 78 78 (by decide)
  have f3 := forbidden pr 78 312 (by decide)
  have f4 := forbidden pr 78 468 (by decide)
  have f5 := forbidden pr 156 156 (by decide)
  have f6 := forbidden pr 156 390 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  have f9 := forbidden pr 234 234 (by decide)
  have f10 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem support78 (five : FiveBound) {w : Paint} (pr : Proper 546 w) :
    splits w ≠ [78,117,156,182,234] := by
  intro sd
  have h0 := mustFail pr sd (S:=[78,182,234,390,429]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,234,364,390,429]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[117,182,312,390,468]) (by decide +kernel)
    (second five)
  have h3 := mustFail pr sd (S:=[117,312,364,390,468]) (by decide +kernel)
    (byUnit (second five) (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,312,390,429,468]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[312,364,390,429,468]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[78,117,156,182,312]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h7 := mustFail pr sd (S:=[78,117,182,234,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[78,117,156,312,364]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h9 := mustFail pr sd (S:=[78,117,234,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[117,156,182,234,468]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h11 := mustFail pr sd (S:=[117,156,234,364,468]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h12 := mustFail pr sd (S:=[156,182,234,429,468]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h13 := mustFail pr sd (S:=[156,234,364,429,468]) (by decide +kernel)
    (conflict five (by decide +kernel))
  have h14 := mustFail pr sd (S:=[78,156,182,312,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[78,156,312,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 78 (by decide)
  have f1 := forbidden pr 78 312 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 117 429 (by decide)
  have f4 := forbidden pr 156 156 (by decide)
  have f5 := forbidden pr 156 390 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  have f8 := forbidden pr 234 234 (by decide)
  have f9 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

end CyclicSchur.Obstruction

/-! Complete support exclusions. These three proofs are independent of
all placement and graph-search tables. -/
namespace CyclicSchur.Obstruction
open Transfer
set_option maxHeartbeats 3000000

theorem four39 (five : FiveBound) {w : Paint} (pr : Proper 546 w) :
    splits w ≠ [39,78,182,234] := by
  intro sd
  have h0 := mustFail pr sd (S:=[39,182,312,468]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[39,312,364,468]) (by decide +kernel)
    (byUnit (first five) (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,234,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,312,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,234,364,507]) (by decide +kernel)
    (byUnit (second five) (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,312,364,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,312,468,507]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[312,364,468,507]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,78,182,234]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,78,234,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 39 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 234 234 (by decide)
  have f6 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem four117 (five : FiveBound) {w : Paint} (pr : Proper 546 w) :
    splits w ≠ [117,156,182,234] := by
  intro sd
  have h0 := mustFail pr sd (S:=[117,182,312,390]) (by decide +kernel)
    (byUnit (second five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[117,312,364,390]) (by decide +kernel)
    (byUnit (first five) (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[156,182,234,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[156,234,364,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,234,390,429]) (by decide +kernel)
    (byUnit (second five) (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,312,390,429]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[234,364,390,429]) (by decide +kernel)
    (byUnit (second five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[312,364,390,429]) (by decide +kernel)
    (byUnit (first five) (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[117,156,182,234]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,156,234,364]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 117 117 (by decide)
  have f1 := forbidden pr 117 429 (by decide)
  have f2 := forbidden pr 156 156 (by decide)
  have f3 := forbidden pr 156 390 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem four78 (five : FiveBound) {w : Paint} (pr : Proper 546 w) :
    splits w ≠ [78,156,182,195] := by
  intro sd
  have h0 := mustFail pr sd (S:=[78,182,351,390]) (by decide +kernel)
    (byUnit (first five) (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,351,364,390]) (by decide +kernel)
    (byUnit (first five) (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[156,182,195,468]) (by decide +kernel)
    (byUnit (second five) (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[156,182,351,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,195,364,468]) (by decide +kernel)
    (byUnit (second five) (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[156,351,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,351,390,468]) (by decide +kernel)
    (byUnit (first five) (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[351,364,390,468]) (by decide +kernel)
    (byUnit (first five) (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[78,156,182,195]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[78,156,195,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 78 (by decide)
  have f1 := forbidden pr 78 468 (by decide)
  have f2 := forbidden pr 156 390 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 195 195 (by decide)
  have f6 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

end CyclicSchur.Obstruction

/-! Necessary tests before the enumeration of four splits. -/
namespace CyclicSchur.Four
open Transfer Obstruction

def domain (x : Nat) := 1 ≤ x ∧ x ≤ 272 ∧ x ≠ 182
instance (x : Nat) : Decidable (domain x) := by unfold domain; infer_instance

def support (a b c : Nat) :=
  if 182 < a then [182,a,b,c] else if 182 < b then [a,182,b,c]
  else if 182 < c then [a,b,182,c] else [a,b,c,182]

theorem members {a b c n : Nat} :
    n ∈ support a b c ↔ n = 182 ∨ n = a ∨ n = b ∨ n = c := by
  unfold support
  split <;> (try split) <;> (try split) <;> simp <;> grind

theorem range {w : Paint} {x : Nat} (k : x ∈ splits w) : 1 ≤ x ∧ x ≤ 272 := by
  obtain ⟨i,hi,h⟩ := List.mem_range'.mp (List.mem_filter.mp k).1
  omega

theorem shape {w : Paint} (pr : Proper 546 w) (len : (splits w).length = 4) :
    ∃ x y z, domain x ∧ domain y ∧ domain z ∧ x < y ∧ y < z ∧
      splits w = support x y z := by
  have centre : 182 ∈ splits w := by
    exact norm_mem (x:=182) (w:=w) (by unfold internal; decide)
      (pr 182 182 (by decide) (by decide) (by decide) rfl)
  have sorted : (splits w).Pairwise (· < ·) := (List.pairwise_lt_range' 1).filter _
  have decomp (D : List Nat) (n : D.length = 4) : ∃ a b c d, D = [a,b,c,d] := by
    rcases D with _|⟨a,D⟩
    · simp at n
    rcases D with _|⟨b,D⟩
    · simp at n
    rcases D with _|⟨c,D⟩
    · simp at n
    obtain ⟨d,r⟩ := List.length_eq_one_iff.mp (show D.length = 1 by simpa using n)
    exact ⟨a,b,c,d,by rw [r]⟩
  obtain ⟨a,b,c,d,e⟩ := decomp _ len
  have inside := fun n (h : n ∈ [a,b,c,d]) => range (show n ∈ splits w by rw [e]; exact h)
  have i := inside a (by simp)
  have j := inside d (by simp)
  rw [e] at centre sorted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at centre
  simp at sorted
  rcases centre with h|h|h|h
  · exact ⟨b,c,d,by unfold domain; omega,by unfold domain; omega,by unfold domain; omega,
      by omega, by omega, by rw [e]; unfold support; split <;> grind⟩
  · refine ⟨a,c,d,by unfold domain; omega,by unfold domain; omega,by unfold domain; omega,
      by omega, by omega, ?_⟩
    rw [e]; unfold support; split <;> (try split) <;> grind
  · refine ⟨a,b,d,by unfold domain; omega,by unfold domain; omega,by unfold domain; omega,
      by omega, by omega, ?_⟩
    rw [e]; unfold support; split <;> (try split) <;> (try split) <;> grind
  · refine ⟨a,b,c,by unfold domain; omega,by unfold domain; omega,by unfold domain; omega,
      by omega, by omega, ?_⟩
    rw [e]; unfold support; split <;> (try split) <;> (try split) <;> grind

def choices : List Nat → List (List Nat)
  | [] => [[]]
  | x::xs => (choices xs).map (x :: ·) ++ (choices xs).map ((546-x) :: ·)

theorem existsProjection {w : Paint} (pr : Proper 546 w) :
    ∃ S ∈ choices (splits w), graph S ∧ ∀ x ∈ S, fold x ∈ splits w := by
  let pick := fun x => if w x = w 546 then x else 546-x
  let S := (splits w).map pick
  have label (d : Nat) (hd : d ∈ splits w) : fold (pick d) = d := by
    have := range hd
    unfold pick fold; split <;> omega
  have safe (d : Nat) (hd : d ∈ splits w) : w (546-pick d) ≠ w 546 := by
    have a := range hd
    have ne := of_decide_eq_true (List.mem_filter.mp hd).2
    unfold pick
    split
    · intro k
      exact ne ((by assumption : w d = w 546).trans k.symm)
    · rw [show 546-(546-d)=d by omega]; assumption
  have disj (x : Nat) (hx : x ∈ S) : 546-x ∉ S := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    have z := label j hj
    have k := label i hi
    have a := range hi
    rw [e] at z
    have ij : i = j := by unfold pick fold at z k; split at z <;> split at k <;> omega
    rw [← ij] at e
    have nd : pick i ≠ 273 := by unfold pick; split <;> omega
    omega
  have o : orientation (splits w) [] S = true := by
    simp only [orientation, List.all_nil,true_and,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    refine ⟨?_,disj⟩
    intro d hd
    have h : pick d ∈ S := List.mem_map.mpr ⟨d,hd,rfl⟩
    unfold pick at h
    split at h <;> grind
  have notFail (U : List Nat) (u : U ⊆ S) : ¬fails w U := by
    induction U with
    | nil => simp [fails]
    | cons x U ih =>
      intro k
      rw [fails] at k
      rcases k with k|k
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (u (by simp : x ∈ x :: U))
        exact safe i hi k
      · exact ih (fun _ hx => u (by simp [hx])) k
  have g : graph S := Classical.byContradiction fun bad => notFail S (by simp) (mustFail pr rfl o bad)
  have can (D : List Nat) : D.map pick ∈ choices D := by
    induction D with
    | nil => simp [choices]
    | cons x xs ih =>
      rw [choices,List.map_cons,List.mem_append]
      by_cases e : w x = w 546
      · exact .inl (List.mem_map.mpr ⟨_,ih,by rw [show pick x = x by simp [pick,e]]⟩)
      · exact .inr (List.mem_map.mpr ⟨_,ih,by rw [show pick x = 546-x by simp [pick,e]]⟩)
  refine ⟨S,can _,g,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rwa [label i hi]

def weight (v x : Nat) := fold (times v x)

private theorem reflect {v u : Nat} (h : v*u%546 = 1) {x : Nat} (a : internal x) :
    weight v (fold x) = fold (times v x) := by
  have b := intMul (show u*v%546=1 by rw [Nat.mul_comm];exact h) a
  have m : v*(546-x)+v*x = v*546 := by rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt a.2)]
  have k := congrArg (· % 546) m
  rw [Nat.mul_mod_left] at k
  unfold weight
  by_cases t : x ≤ 546-x
  · rw [show fold x = x by exact Nat.min_eq_left t]
  · rw [show fold x = 546-x by exact Nat.min_eq_right (by omega)]
    have z : times v (546-x) = 546-times v x := by unfold internal times at *; omega
    rw [z]
    unfold internal at b
    unfold fold
    omega

def two (D : List Nat) (a b c : Nat) :=
  (a ∈ D ∧ b ∈ D) ∨ (b ∈ D ∧ c ∈ D) ∨ (c ∈ D ∧ a ∈ D)

theorem occurrences {w : Paint} (pr : Proper 546 w) (five : FiveBound)
    {u v q : Nat} (inv : v*u%546 = 1) (hq : 1 ≤ q ∧ q ≤ 3) :
    ∃ i j a b c : Nat, 1 ≤ i ∧ 1 ≤ j ∧ i+j ≤ 161 ∧ two (splits w) a b c ∧
      weight v a = fold (q*i) ∧ weight v b = fold (q*j) ∧ weight v c = fold (q*(i+j)) := by
  obtain ⟨S,_,⟨f,L,p⟩,sub⟩ := existsProjection pr
  obtain ⟨a,b,c,ha,hb,hc,eq,ab,ac,i,j,hi,hj,le,cases⟩ := scaled p five inv hq
  have info := p.triangles _ _ _ ha hb hc eq ab ac
  have ca : internal a := ⟨ha,by omega⟩
  have cb : internal b := ⟨hb,by omega⟩
  have cc : internal c := ⟨hc,by omega⟩
  refine ⟨i,j,fold a,fold b,fold c,hi,hj,le,?_,?_⟩
  · rcases info with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y,_⟩
    · exact .inl ⟨sub _ x,sub _ y⟩
    · exact .inr (.inl ⟨sub _ x,sub _ y⟩)
    · exact .inr (.inr ⟨sub _ x,sub _ y⟩)
    · have h := sub _ x
      have k := sub _ y
      rw [show fold (546-a)=fold a by unfold fold;omega] at h
      rw [show fold (546-b)=fold b by unfold fold;omega] at k
      exact .inl ⟨h,k⟩
  · rw [reflect inv ca,reflect inv cb,reflect inv cc]
    have lo : q*(i+j) ≤ 3*161 := Nat.mul_le_mul hq.2 le
    have e := Nat.mul_add q i j
    unfold fold
    omega

end CyclicSchur.Four

namespace CyclicSchur.Four
open Transfer Obstruction

def score (v x y z : Nat) :=
  weight v x ≤ 80 ∨ weight v y ≤ 80 ∨ weight v z ≤ 80 ∨
  (weight v x ≤ 161 ∧ weight v y ≤ 161) ∨
  (weight v x ≤ 161 ∧ weight v z ≤ 161) ∨
  (weight v y ≤ 161 ∧ weight v z ≤ 161)

def divides (q x y z : Nat) := x%q = 0 ∨ y%q = 0 ∨ z%q = 0

variable {w : Paint} {x y z : Nat}

theorem meets (pr : Proper 546 w) (five : FiveBound) (sd : splits w = support x y z)
    {u v : Nat} (inv : v*u%546 = 1) (central : weight v 182 = 182) : score v x y z := by
  obtain ⟨i,j,a,b,c,hi,hj,le,t,k,l,m⟩ := occurrences pr five inv (q:=1) (by decide)
  have va : weight v a = i := by unfold fold at k; omega
  have vb : weight v b = j := by unfold fold at l; omega
  have vc : weight v c = i+j := by unfold fold at m; omega
  rw [sd] at t
  have pair (d e : Nat) (p : d ∈ support x y z) (q : e ∈ support x y z)
      (r : weight v d ≤ 161) (s : weight v e ≤ 161)
      (lo : weight v d = weight v e → weight v d ≤ 80) : score v x y z := by
    rw [members] at p q
    unfold score
    grind
  rcases t with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · exact pair _ _ r s (by omega) (by omega) (by omega)
  · exact pair _ _ r s (by omega) (by omega) (by omega)
  · exact pair _ _ r s (by omega) (by omega) (by omega)

private theorem unchanged (d : Nat) (m : d ∈ splits w) : weight 1 d = d := by
  have := range m
  unfold weight times fold
  rw [Nat.one_mul,Nat.mod_eq_of_lt (by omega),Nat.min_eq_left (by omega)]

theorem even (pr : Proper 546 w) (five : FiveBound) (sd : splits w = support x y z) :
    divides 2 x y z := by
  apply Classical.byContradiction
  intro h
  unfold divides at h
  obtain ⟨i,j,a,b,c,hi,hj,le,t,k,l,m⟩ :=
    occurrences pr five (u:=1) (v:=1) (by decide) (q:=2) (by decide)
  have only182 (d : Nat) (hd : d ∈ splits w) (n : Nat) (lo : 1 ≤ n) (up : n ≤ 161)
      (e : weight 1 d = fold (2*n)) : n = 91 := by
    rw [unchanged d hd] at e
    rw [sd,members] at hd
    unfold fold at e
    omega
  rcases t with ⟨r,s⟩|⟨r,s⟩|⟨r,s⟩
  · have := only182 _ r i hi (by omega) k
    have := only182 _ s j hj (by omega) l
    omega
  · have := only182 _ r j hj (by omega) l
    have := only182 _ s (i+j) (by omega) le m
    omega
  · have := only182 _ r (i+j) (by omega) le m
    have := only182 _ s i hi (by omega) k
    omega

theorem three (pr : Proper 546 w) (five : FiveBound) (sd : splits w = support x y z) :
    divides 3 x y z := by
  obtain ⟨i,j,a,b,c,hi,hj,le,t,k,l,m⟩ :=
    occurrences pr five (u:=1) (v:=1) (by decide) (q:=3) (by decide)
  have one (d n : Nat) (hd : d ∈ splits w) (e : weight 1 d = fold (3*n)) : divides 3 x y z := by
    rw [unchanged d hd] at e
    rw [sd,members] at hd
    unfold fold at e
    unfold divides
    omega
  rcases t with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩
  · exact one _ _ r k
  · exact one _ _ r l
  · exact one _ _ r m

end CyclicSchur.Four

/-! A certificate for the broad four-split test. The first 72 bits
represent units modulo sign. Bits 72 and 73 record divisibility. -/
namespace CyclicSchur.Four
open Transfer Obstruction

structure Row where
  i : Nat
  lo : Nat
  md : Nat
  keep : List (Nat × Nat)

/-- Pairs (v, inverse v). -/
def probes : List (Nat × Nat) := [(1, 1), (5, 437), (11, 149), (17, 257), (19, 115), (23, 95), (25, 415), (29, 113), (31, 229), (37, 487), (41, 293), (43, 127), (47, 395), (53, 443), (55, 139), (59, 509), (61, 367), (67, 163), (71, 323), (73, 187), (79, 235), (83, 125), (85, 379), (89, 227), (95, 23), (97, 349), (101, 173), (103, 493), (107, 347), (109, 541), (113, 29), (115, 19), (121, 361), (125, 83), (127, 43), (131, 521), (137, 275), (139, 55), (145, 241), (149, 11), (151, 499), (155, 155), (157, 313), (163, 67), (167, 461), (173, 101), (179, 485), (181, 181), (185, 425), (187, 73), (191, 263), (193, 331), (197, 449), (199, 439), (205, 277), (209, 209), (211, 295), (215, 353), (223, 475), (227, 89), (229, 31), (233, 389), (235, 79), (239, 281), (241, 145), (251, 335), (253, 505), (257, 17), (263, 191), (265, 307), (269, 341), (271, 409)]

private def probe (i : Fin 72) := probes[i.val]?.getD (0,0)

private theorem probeOk : ∀ i : Fin 72, (probe i).1 * (probe i).2 % 546 = 1 ∧
    weight (probe i).1 182 = 182 := by decide +kernel

def valid (x : Row) :=
  (∀ i : Fin 72, (weight (probe i).1 x.i ≤ 80 → x.lo.testBit i.val = true) ∧
    (weight (probe i).1 x.i ≤ 161 → x.md.testBit i.val = true)) ∧
  (x.i%2 = 0 → x.lo.testBit 72 = true) ∧
  (x.i%3 = 0 → x.lo.testBit 73 = true)

instance (x : Row) : Decidable (valid x) := by unfold valid; infer_instance

def allBits := 18889465931478580854783

def enough (x y z : Row) := ((x.lo ||| y.lo ||| (x.md &&& y.md) ||| z.lo |||
  ((x.md ||| y.md) &&& z.md)) &&& allBits) = allBits

theorem survives {w : Paint} {x y z : Row} (pr : Proper 546 w) (five : FiveBound)
    (sd : splits w = support x.i y.i z.i) (vx : valid x) (vy : valid y) (vz : valid z) :
    enough x y z := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show allBits = 2^74-1 by decide]
  simp only [Nat.testBit_or,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases lt : i < 74
  · simp only [lt,decide_true,Bool.and_true]
    by_cases hi : i < 72
    · let j : Fin 72 := ⟨i,hi⟩
      have test := meets pr five sd (probeOk j).1 (probeOk j).2
      have ax := vx.1 j
      have ay := vy.1 j
      have az := vz.1 j
      change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _ at test
      simp only [show j.val = i by rfl] at ax ay az
      grind
    · rcases (show i = 72 ∨ i = 73 by omega) with rfl|rfl
      · have test := even pr five sd
        unfold divides at test
        have := vx.2.1
        have := vy.2.1
        have := vz.2.1
        grind
      · have test := three pr five sd
        unfold divides at test
        have := vx.2.2
        have := vy.2.2
        have := vz.2.2
        grind
  · simp [lt]

def checkZ (z : Row) (lo md : Nat) (y : Nat) (keep : List (Nat × Nat)) : Bool :=
  ((lo ||| z.lo ||| (md &&& z.md)) &&& allBits) != allBits || keep.contains (y,z.i)

def checkX (x : Row) : List Row → Bool
  | [] => true
  | y :: ys =>
      (ys.all fun z => checkZ z (x.lo ||| y.lo ||| (x.md &&& y.md)) (x.md ||| y.md) y.i x.keep) &&
       checkX x ys

def ordered (L : List Row) := L.Pairwise fun x y => x.i < y.i

private theorem forward {x y : Row} {t : List Row} (_s : ordered (x::t))
    (k : y ∈ x::t) (l : x.i < y.i) : y ∈ t := by
  exact (List.mem_cons.mp k).resolve_left (by intro eq; rw [eq] at l; omega)

private theorem tail {x : Row} {t : List Row} (s : ordered (x::t)) : ordered t :=
  (List.pairwise_cons.mp s).2

private theorem later {x y : Row} {t : List Row} (s : ordered (x::t))
    (k : y ∈ t) : x.i < y.i := (List.pairwise_cons.mp s).1 y k

theorem inCheck {x y z : Row} {t : List Row} (ck : checkX x t = true)
    (s : ordered t) (hy : y ∈ t) (hz : z ∈ t) (yz : y.i < z.i)
    (pass : enough x y z) : (y.i,z.i) ∈ x.keep := by
  induction t with
  | nil => simp at hy
  | cons a t ih =>
    rw [checkX,Bool.and_eq_true] at ck
    rcases List.mem_cons.mp hy with rfl|hy
    · have e := List.all_eq_true.mp ck.1 _ (forward s hz yz)
      unfold enough at pass
      simpa only [checkZ, pass, bne_self_eq_false, Bool.false_or,List.contains_iff_mem] using e
    · have az := Nat.lt_trans (later s hy) yz
      exact ih ck.2 (tail s) hy (forward s hz az)

inductive Checked : List Row → Prop where
  | nil : Checked []
  | cons {x : Row} {t : List Row} (proof : valid x ∧ checkX x t = true)
      (rest : Checked t) : Checked (x :: t)

theorem Checked.ok {t : List Row} (h : Checked t) (x : Row) (hx : x ∈ t) :
    valid x := by
  induction h with
  | nil => simp at hx
  | cons p _ ih =>
    rcases List.mem_cons.mp hx with rfl|k
    · exact p.1
    · exact ih k

theorem Checked.keep {t : List Row} (h : Checked t) (s : ordered t)
    {x y z : Row} (hx : x ∈ t) (hy : y ∈ t) (hz : z ∈ t)
    (xy : x.i < y.i) (yz : y.i < z.i) (pass : enough x y z) : (y.i,z.i) ∈ x.keep := by
  induction h with
  | nil => simp at hx
  | cons p _ ih =>
    rcases List.mem_cons.mp hx with rfl|k
    · exact inCheck p.2 (tail s) (forward s hy xy) (forward s hz (Nat.lt_trans xy yz)) yz pass
    · have u := Nat.lt_trans (later s k) xy
      exact ih (tail s) k (forward s hy u) (forward s hz (Nat.lt_trans u yz))

theorem broad {T : List Row} (checked : Checked T)
    (idx : T.map Row.i = (List.range' 1 272).erase 182)
    {w : Paint} (pr : Proper 546 w) (five : FiveBound) (n : (splits w).length = 4) :
    ∃ r ∈ T, ∃ q ∈ r.keep, splits w = support r.i q.1 q.2 := by
  have sorted : ordered T := by
    apply List.pairwise_map.mp
    rw [idx]
    exact List.Pairwise.sublist List.erase_sublist (List.pairwise_lt_range' 1)
  have row (x : Nat) (d : domain x) : ∃ r ∈ T, r.i = x := by
    apply List.mem_map.mp
    rw [idx,List.mem_erase_of_ne d.2.2,List.mem_range']
    unfold domain at d
    exact ⟨x-1,by omega,by omega⟩
  obtain ⟨a,b,c,da,db,dc,ab,bc,sd⟩ := shape pr n
  obtain ⟨x,hx,rfl⟩ := row a da
  obtain ⟨y,hy,rfl⟩ := row b db
  obtain ⟨z,hz,rfl⟩ := row c dc
  have pass := survives pr five sd (checked.ok x hx) (checked.ok y hy) (checked.ok z hz)
  exact ⟨x,hx,_,checked.keep sorted hx hy hz ab bc pass,sd⟩

end CyclicSchur.Four

/-! One row per possible noncentral split. Each pair in the fourth
field is a possible continuation. The mask implications and completeness
of all continuations are proved separately in Sieve.lean. -/
namespace CyclicSchur.Four.Table
def t273 : List Row := []

def r272 : Row := ⟨272,9444730713939476742144,4722366482868571471872,[]⟩
def t272 : List Row := r272 :: t273
def r271 : Row := ⟨271,70368710623232,288230376151678976,[]⟩
def t271 : List Row := r271 :: t272
def r270 : Row := ⟨270,18852572443335456587776,4722078252768371407872,[]⟩
def t270 : List Row := r270 :: t271
def r269 : Row := ⟨269,576179277335093248,36893470555769929600,[]⟩
def t269 : List Row := r269 :: t270
def r268 : Row := ⟨268,9297159153337346817024,4703924242326851944416,[]⟩
def t268 : List Row := r268 :: t269
def r267 : Row := ⟨267,9463035595715845848576,147555955782279757808,[]⟩
def t267 : List Row := r267 :: t268
def r266 : Row := ⟨266,9149620807916071165824,4685761190188866994168,[]⟩
def t266 : List Row := r266 :: t267
def r265 : Row := ⟨265,35740698585264558016,294860799612184182776,[]⟩
def t265 : List Row := r265 :: t266
def r264 : Row := ⟨264,18299440345618797560800,4577093904805743566840,[]⟩
def t264 : List Row := r264 :: t265
def r263 : Row := ⟨263,138368313716888306144,292878022793209188344,[]⟩
def t263 : List Row := r263 :: t264
def r262 : Row := ⟨262,8266159221602158117360,4436407038170323944444,[]⟩
def t262 : List Row := r262 :: t263
def r261 : Row := ⟨261,9555548553567290654968,581358451567099888124,[]⟩
def t261 : List Row := r261 :: t262
def r260 : Row := ⟨260,8272792480356233347192,4463841788222977860092,[]⟩
def t260 : List Row := r260 :: t261
def r259 : Row := ⟨259,258506865142441042040,1144257687773738430972,[]⟩
def t259 : List Row := r259 :: t260
def r258 : Row := ⟨258,17743493507545200386104,4463606605082536308860,[]⟩
def t258 : List Row := r258 :: t259
def r257 : Row := ⟨257,258544625985716776984,1145868814572267370620,[]⟩
def t257 : List Row := r257 :: t258
def r256 : Row := ⟨256,8291937809041013608472,4166929063531144576124,[]⟩
def t256 : List Row := r256 :: t257
def r255 : Row := ⟨255,9594052089779951507484,1152668239220086554172,[]⟩
def t255 : List Row := r255 :: t256
def r254 : Row := ⟨254,8282734181257346554892,4197179158581967986204,[]⟩
def t254 : List Row := r254 :: t255
def r253 : Row := ⟨253,450810535468222254604,1124815075651697450524,[]⟩
def t253 : List Row := r253 :: t254
def r252 : Row := ⟨252,16528577693688570971652,3671927828094357311004,[]⟩
def t252 : List Row := r252 :: t253
def r251 : Row := ⟨251,458971698655534350852,1069032917208981032732,[]⟩
def t251 : List Row := r251 :: t252
def r250 : Row := ⟨250,7122488065520698491396,3654505000567808583566,[]⟩
def t250 : List Row := r250 :: t251
def r249 : Row := ⟨249,9767698517051493630724,1067838992262786311054,[]⟩
def t249 : List Row := r249 :: t250
def r248 : Row := ⟨248,7196014485429086609668,3809092659581363807118,[]⟩
def t248 : List Row := r248 :: t249
def r247 : Row := ⟨247,913415790736389726596,1061151916931780735878,[]⟩
def t247 : List Row := r247 :: t248
def r246 : Row := ⟨246,16646100270865110016388,3808936897444360122822,[]⟩
def t246 : List Row := r246 :: t247
def r245 : Row := ⟨245,904774036803163656580,2095788254835082410438,[]⟩
def t245 : List Row := r245 :: t246
def r244 : Row := ⟨244,7164412066870669218180,3816402342640991279590,[]⟩
def t244 : List Row := r244 :: t245
def r243 : Row := ⟨243,10332017569612706093252,2123523265643788082662,[]⟩
def t243 : List Row := r243 :: t244
def r242 : Row := ⟨242,7314152903328362727620,3835077305082808737254,[]⟩
def t242 : List Row := r242 :: t243
def r241 : Row := ⟨241,886817533620418350148,2111843938248630590694,[]⟩
def t241 : List Row := r241 :: t242
def r240 : Row := ⟨240,16703870200143870987360,3791800682008517922534,[]⟩
def t240 : List Row := r240 :: t241
def r239 : Row := ⟨239,929408718290234917984,2184962938020819693158,[]⟩
def t239 : List Row := r239 :: t240
def r238 : Row := ⟨238,7250261943999449556576,3793092849387613122166,[]⟩
def t238 : List Row := r238 :: t239
def r237 : Row := ⟨237,10078858969085523419680,2193202966899600025206,[]⟩
def t237 : List Row := r237 :: t238
def r236 : Row := ⟨236,7233006469774230823456,3712061513534310344310,[]⟩
def t236 : List Row := r236 :: t237
def r235 : Row := ⟨235,715138074250753081888,2211725899863703106166,[]⟩
def t235 : List Row := r235 :: t236
def r234 : Row := ⟨234,16679479270427866501682,4011765854971971220350,[]⟩
def t234 : List Row := r234 :: t235
def r233 : Row := ⟨233,710861964366682591250,2211281972703696360250,[]⟩
def t233 : List Row := r233 :: t234
def r232 : Row := ⟨232,4729304509159553208338,2811173028529013889850,[]⟩
def t232 : List Row := r232 :: t233
def r231 : Row := ⟨231,10138359939421585576210,2353934532596296702394,[]⟩
def t231 : List Row := r231 :: t232
def r230 : Row := ⟨230,4727379310592334792978,2848126971821734944154,[]⟩
def t230 : List Row := r230 :: t231
def r229 : Row := ⟨229,683704075262161471770,2061012932400353050010,[]⟩
def t229 : List Row := r229 :: t230
def r228 : Row := ⟨228,14172081002799267212698,2708192202673230081434,[]⟩
def t228 : List Row := r228 :: t229
def r227 : Row := ⟨227,2346692693423451546,2014584998013011389850,[]⟩
def t227 : List Row := r227 :: t228
def r226 : Row := ⟨226,5064373449648056050842,2801188538416964005274,[]⟩
def t226 : List Row := r226 :: t227
def r225 : Row := ⟨225,9595018650493118907530,1999577822570964922266,[]⟩
def t225 : List Row := r225 :: t226
def r224 : Row := ⟨224,5083825716222021664906,3386912864627241891802,[]⟩
def t224 : List Row := r224 :: t225
def r223 : Row := ⟨223,1333066831752381956618,1926490410057962723034,[]⟩
def t223 : List Row := r223 :: t224
def r222 : Row := ⟨222,14592577606422080295434,3388558847334042538714,[]⟩
def t222 : List Row := r222 :: t223
def r221 : Row := ⟨221,1333518428058439291466,1933330487504836940490,[]⟩
def t221 : List Row := r221 :: t222
def r220 : Row := ⟨220,5149309065238549762626,3379621901861819437674,[]⟩
def t220 : List Row := r220 :: t221
def r219 : Row := ⟨219,10782703460472309563458,1934238433202974390890,[]⟩
def t219 : List Row := r219 :: t220
def r218 : Row := ⟨218,5093898017470327308354,3383197959568778492522,[]⟩
def t218 : List Row := r218 :: t219
def r217 : Row := ⟨217,1338660298584444397666,3755767033061968801386,[]⟩
def t217 : List Row := r217 :: t218
def r216 : Row := ⟨216,14540813234920047323234,3328372732505200881002,[]⟩
def t216 : List Row := r216 :: t217
def r215 : Row := ⟨215,1208336083966814923810,3757753354474189860194,[]⟩
def t215 : List Row := r215 :: t216
def r214 : Row := ⟨214,5613044656619245374498,3474524556456537599330,[]⟩
def t214 : List Row := r214 :: t215
def r213 : Row := ⟨213,10683421586286599898402,3756676315992831528294,[]⟩
def t213 : List Row := r213 :: t214
def r212 : Row := ⟨212,5609613895183590655266,3483673288637673543142,[]⟩
def t212 : List Row := r212 :: t213
def r211 : Row := ⟨211,1238395509213071802658,3678897906645637715366,[]⟩
def t211 : List Row := r211 :: t212
def r210 : Row := ⟨210,14767772116567697395970,3404963194661210052518,[]⟩
def t210 : List Row := r210 :: t211
def r209 : Row := ⟨209,1222712684709107224962,3678517012958975652790,[]⟩
def t209 : List Row := r209 :: t210
def r208 : Row := ⟨208,5469914668511433872002,3425795612555320587190,[]⟩
def t208 : List Row := r208 :: t209
def r207 : Row := ⟨207,10704372682258027717250,3954073579893275587510,[]⟩
def t207 : List Row := r207 :: t208
def r206 : Row := ⟨206,5481467359070978646658,3424658109280302922390,[]⟩
def t206 : List Row := r206 :: t207
def r205 : Row := ⟨205,1255554217393854163606,3963705551708492114582,[]⟩
def t205 : List Row := r205 :: t206
def r204 : Row := ⟨204,14925761005200081061910,3457146396067125504662,[]⟩
def t204 : List Row := r204 :: t205
def r203 : Row := ⟨203,1265197388257808779286,3921589755733508533974,[]⟩
def t203 : List Row := r203 :: t204
def r202 : Row := ⟨202,5502394623916390221844,3163135556392453049566,[]⟩
def t202 : List Row := r202 :: t203
def r201 : Row := ⟨201,10708661808609495876628,3941166267041482329182,[]⟩
def t201 : List Row := r201 :: t202
def r200 : Row := ⟨200,5502922489435585266708,3160983439348525194334,[]⟩
def t200 : List Row := r200 :: t201
def r199 : Row := ⟨199,1487340993225863484500,3941681830997687358558,[]⟩
def t199 : List Row := r199 :: t200
def r198 : Row := ⟨198,14795876631593875493972,3215979802652060251486,[]⟩
def t198 : List Row := r198 :: t199
def r197 : Row := ⟨197,1497164277431729729628,4093552821608818931038,[]⟩
def t197 : List Row := r197 :: t198
def r196 : Row := ⟨196,5349880797468903551308,3220657778180838127486,[]⟩
def t196 : List Row := r196 :: t197
def r195 : Row := ⟨195,10944118998892330787148,4011765854971971220350,[]⟩
def t195 : List Row := r195 :: t196
def r194 : Row := ⟨194,4805454529863741899596,3074117996589847849854,[]⟩
def t194 : List Row := r194 :: t195
def r193 : Row := ⟨193,1481684998840219108140,4046649476054320458750,[]⟩
def t193 : List Row := r193 :: t194
def r192 : Row := ⟨192,14252445266745957288748,731636628757220199406,[]⟩
def t192 : List Row := r192 :: t193
def r191 : Row := ⟨191,1624795176577175390888,4027719190351882505198,[]⟩
def t191 : List Row := r191 :: t192
def r190 : Row := ⟨190,4817483230485434878632,699439133930522234798,[]⟩
def t190 : List Row := r190 :: t191
def r189 : Row := ⟨189,11105040524653291980968,4622458471952398639022,[]⟩
def t189 : List Row := r189 :: t190
def r188 : Row := ⟨188,4819392047991707354280,700873832745689382574,[]⟩
def t188 : List Row := r188 :: t189
def r187 : Row := ⟨187,1669433297009834136736,4623893798835648724142,[]⟩
def t187 : List Row := r187 :: t188
def r186 : Row := ⟨186,14191677122296392758400,688869880496077665452,[]⟩
def t186 : List Row := r186 :: t187
def r185 : Row := ⟨185,1672312642868877767680,4697764458736964646060,[]⟩
def t185 : List Row := r185 :: t186
def r184 : Row := ⟨184,4722468532161618419712,98388628131123868844,[]⟩
def t184 : List Row := r184 :: t185
def r183 : Row := ⟨183,9641492263241456287744,4722354505452834043040,[]⟩
def t183 : List Row := r183 :: t184
def r181 : Row := ⟨181,98388607677052747776,4722360445887946902336,[]⟩
def t181 : List Row := r181 :: t183
def r180 : Row := ⟨180,14167285629486955708416,196759312232466828112,[]⟩
def t180 : List Row := r180 :: t181
def r179 : Row := ⟨179,688582368739540552192,4710073963325891234640,[]⟩
def t179 : List Row := r179 :: t180
def r178 : Row := ⟨178,4734664274136078306048,492008844491428457296,[]⟩
def t178 : List Row := r178 :: t179
def r177 : Row := ⟨177,10127268536496234466112,4525547215803566784336,[]⟩
def t177 : List Row := r177 :: t178
def r176 : Row := ⟨176,4771176498404025215824,1678467430346639343440,[]⟩
def t176 : List Row := r176 :: t177
def r175 : Row := ⟨175,3025453631274865440592,4520244800338960629712,[]⟩
def t175 : List Row := r175 :: t176
def r174 : Row := ⟨174,14357621254468248024400,1696313869980290037712,[]⟩
def t174 : List Row := r174 :: t175
def r173 : Row := ⟨173,2952298727129593943120,4218245494353423906800,[]⟩
def t173 : List Row := r173 :: t174
def r172 : Row := ⟨172,4931050483061813282000,1694118934103759459824,[]⟩
def t172 : List Row := r172 :: t173
def r171 : Row := ⟨171,12399166739638257385616,4219496075835098486256,[]⟩
def t171 : List Row := r171 :: t172
def r170 : Row := ⟨170,5183726546254802927760,1757262493450641556728,[]⟩
def t170 : List Row := r170 :: t171
def r169 : Row := ⟨169,2964455755069937500336,4150238056932985782520,[]⟩
def t169 : List Row := r169 :: t170
def r168 : Row := ⟨168,14609911730231748608160,1753261864637534947512,[]⟩
def t168 : List Row := r168 :: t169
def r167 : Row := ⟨167,2966514385227664621728,4205189564785677887672,[]⟩
def t167 : List Row := r167 :: t168
def r166 : Row := ⟨166,5239458114457505409056,1718796430999761255096,[]⟩
def t166 : List Row := r166 :: t167
def r165 : Row := ⟨165,12400995192868684965928,4202679632366554233528,[]⟩
def t165 : List Row := r165 :: t166
def r164 : Row := ⟨164,5093897733528173034024,1710699773920672398008,[]⟩
def t164 : List Row := r164 :: t165
def r163 : Row := ⟨163,3006892631460690399784,3159822210907419655980,[]⟩
def t163 : List Row := r163 :: t164
def r162 : Row := ⟨162,14548761856997157442056,1714892281263317008172,[]⟩
def t162 : List Row := r162 :: t163
def r161 : Row := ⟨161,3007403107795310286600,3162254972215772010285,[]⟩
def t161 : List Row := r161 :: t162
def r160 : Row := ⟨160,5106452762188281103624,1567097187511251097389,[]⟩
def t160 : List Row := r160 :: t161
def r159 : Row := ⟨159,11843719777675633509640,3157611559217375332173,[]⟩
def t159 : List Row := r159 :: t160
def r158 : Row := ⟨158,5022203236458033628424,1583185960434008639309,[]⟩
def t158 : List Row := r158 :: t159
def r157 : Row := ⟨157,2511406608177393336584,3223489639823074583885,[]⟩
def t157 : List Row := r157 :: t158
def r156 : Row := ⟨156,15666485481761976000844,2209986661050714353101,[]⟩
def t156 : List Row := r156 :: t157
def r155 : Row := ⟨155,2512437236440452177988,3227270040869145586125,[]⟩
def t155 : List Row := r155 :: t156
def r154 : Row := ⟨154,5922315868675678545988,2129223019288065423821,[(161, 231)]⟩
def t154 : List Row := r154 :: t155
def r153 : Row := ⟨153,12036574822038116829380,3190366253936436263117,[]⟩
def t153 : List Row := r153 :: t154
def r152 : Row := ⟨152,5961055102900571805892,2125977797675353192669,[]⟩
def t152 : List Row := r152 :: t153
def r151 : Row := ⟨151,2596388387667862165700,3482446617543538465493,[]⟩
def t151 : List Row := r151 :: t152
def r150 : Row := ⟨150,15388266272762297340100,2125346015935264841429,[]⟩
def t150 : List Row := r150 :: t151
def r149 : Row := ⟨149,2588076279662083883652,2910898915638554320629,[]⟩
def t149 : List Row := r149 :: t150
def r148 : Row := ⟨148,5941013981211433944708,2115837754002709075701,[]⟩
def t148 : List Row := r148 :: t149
def r147 : Row := ⟨147,11899165516542459151892,2904198537619694872309,[(154, 231)]⟩
def t147 : List Row := r147 :: t148
def r146 : Row := ⟨146,6539408566595884549652,1970407701586394933173,[]⟩
def t146 : List Row := r146 :: t147
def r145 : Row := ⟨145,2382152459939556369460,2900691302590824523573,[]⟩
def t145 : List Row := r145 :: t146
def r144 : Row := ⟨144,15952459225756533334068,2043902918513297008437,[]⟩
def t144 : List Row := r144 :: t145
def r143 : Row := ⟨143,2678247426913531928884,2789035995364808273205,[(156, 208), (156, 221)]⟩
def t143 : List Row := r143 :: t144
def r142 : Row := ⟨142,6498946921325295894836,2044073996583285897525,[]⟩
def t142 : List Row := r142 :: t143
def r141 : Row := ⟨141,12102275610477594679600,2724415399402513488183,[]⟩
def t141 : List Row := r141 :: t142
def r140 : Row := ⟨140,6714841782113565464880,2029080591924698470711,[(147, 224)]⟩
def t140 : List Row := r140 :: t141
def r139 : Row := ⟨139,2693227349249648679200,2708201818027785115959,[]⟩
def t139 : List Row := r139 :: t140
def r138 : Row := ⟨138,16181253317348646377472,2014216913636935784759,[]⟩
def t138 : List Row := r138 :: t139
def r137 : Row := ⟨137,2708151353023244795904,2708151353023667822591,[]⟩
def t137 : List Row := r137 :: t138
def r136 : Row := ⟨136,6736581612714971889664,2014215129845977399295,[(137, 270)]⟩
def t136 : List Row := r136 :: t137
def r135 : Row := ⟨135,12152657349767951098880,2708158558839778125519,[(138, 264)]⟩
def t135 : List Row := r135 :: t136
def r134 : Row := ⟨134,6733063375946848478912,2015281557553675839179,[(139, 258)]⟩
def t134 : List Row := r134 :: t135
def r133 : Row := ⟨133,2693285890944946742984,2729602935382500779723,[(140, 147), (140, 189), (140, 210), (140, 252)]⟩
def t133 : List Row := r133 :: t134
def r132 : Row := ⟨132,16086650708676374955720,2025622255121743718091,[(141, 246)]⟩
def t132 : List Row := r132 :: t133
def r131 : Row := ⟨131,2659826599714673263304,2715199487157057550027,[(142, 240)]⟩
def t131 : List Row := r131 :: t132
def r130 : Row := ⟨130,6507960844179091144904,2044119055956113284811,[(143, 195), (143, 234), (156, 234)]⟩
def t130 : List Row := r130 :: t131
def r129 : Row := ⟨129,12122979793674229043272,2899824986097756068555,[(144, 228)]⟩
def t129 : List Row := r129 :: t130
def r128 : Row := ⟨128,6507143086461233420360,1970117210544355858891,[(145, 222)]⟩
def t128 : List Row := r128 :: t129
def r127 : Row := ⟨127,2380137074855728650248,2900694698039263746507,[(146, 216)]⟩
def t127 : List Row := r127 :: t128
def r126 : Row := ⟨126,15384594725900124227592,1825121650443663522123,[(147, 189), (147, 210), (147, 231)]⟩
def t126 : List Row := r126 :: t127
def r125 : Row := ⟨125,2435857502226019852554,2911045264763363604843,[(148, 204)]⟩
def t125 : List Row := r125 :: t126
def r124 : Row := ⟨124,5943382862788925137162,2134290128439424264491,[(149, 198)]⟩
def t124 : List Row := r124 :: t125
def r123 : Row := ⟨123,12032503039030288851202,2910903496101538014523,[(150, 192)]⟩
def t123 : List Row := r123 :: t124
def r122 : Row := ⟨122,5942380437842774327586,2125940606251139786555,[(151, 186)]⟩
def t122 : List Row := r122 :: t123
def r121 : Row := ⟨121,2596388685051882145058,3483059636029132564283,[(152, 180)]⟩
def t121 : List Row := r121 :: t122
def r120 : Row := ⟨120,15367058274318627161634,2124755146012212512571,[(153, 174)]⟩
def t120 : List Row := r120 :: t121
def r119 : Row := ⟨119,2593143463581579789874,3227250895993324558139,[(126, 245), (147, 154), (147, 266), (154, 168), (154, 189), (154, 210), (154, 231)]⟩
def t119 : List Row := r119 :: t120
def r118 : Row := ⟨118,5921990759963503380018,2126900813021008486067,[(155, 162)]⟩
def t118 : List Row := r118 :: t119
def r117 : Row := ⟨117,11957112787558221287986,3222980449716604853939,[(118, 156), (119, 156), (120, 156), (121, 156), (122, 156), (123, 156), (124, 156), (125, 156), (126, 156), (127, 156), (128, 156), (129, 156), (130, 143), (130, 156), (130, 195), (130, 247), (131, 156), (132, 156), (133, 156), (134, 156), (135, 156), (136, 156), (137, 156), (138, 156), (139, 156), (140, 156), (141, 156), (142, 156), (143, 156), (143, 260), (144, 156), (145, 156), (146, 156), (147, 156), (148, 156), (149, 156), (150, 156), (151, 156), (152, 156), (153, 156), (154, 156), (155, 156), (156, 157), (156, 158), (156, 159), (156, 160), (156, 161), (156, 162), (156, 163), (156, 164), (156, 165), (156, 166), (156, 167), (156, 168), (156, 169), (156, 170), (156, 171), (156, 172), (156, 173), (156, 174), (156, 175), (156, 176), (156, 177), (156, 178), (156, 179), (156, 180), (156, 181), (156, 183), (156, 184), (156, 185), (156, 186), (156, 187), (156, 188), (156, 189), (156, 190), (156, 191), (156, 192), (156, 193), (156, 194), (156, 195), (156, 196), (156, 197), (156, 198), (156, 199), (156, 200), (156, 201), (156, 202), (156, 203), (156, 204), (156, 205), (156, 206), (156, 207), (156, 208), (156, 209), (156, 210), (156, 211), (156, 212), (156, 213), (156, 214), (156, 215), (156, 216), (156, 217), (156, 218), (156, 219), (156, 220), (156, 221), (156, 222), (156, 223), (156, 224), (156, 225), (156, 226), (156, 227), (156, 228), (156, 229), (156, 230), (156, 231), (156, 232), (156, 233), (156, 234), (156, 235), (156, 236), (156, 237), (156, 238), (156, 239), (156, 240), (156, 241), (156, 242), (156, 243), (156, 244), (156, 245), (156, 246), (156, 247), (156, 248), (156, 249), (156, 250), (156, 251), (156, 252), (156, 253), (156, 254), (156, 255), (156, 256), (156, 257), (156, 258), (156, 259), (156, 260), (156, 261), (156, 262), (156, 263), (156, 264), (156, 265), (156, 266), (156, 267), (156, 268), (156, 269), (156, 270), (156, 271), (156, 272)]⟩
def t117 : List Row := r117 :: t118
def r116 : Row := ⟨116,5022132903221265766962,1582473257468711878323,[(117, 156), (150, 157)]⟩
def t116 : List Row := r116 :: t117
def r115 : Row := ⟨115,2548290218233346529426,3232712405553615682291,[(117, 156), (144, 158)]⟩
def t115 : List Row := r115 :: t116
def r114 : Row := ⟨114,14476304839345822640274,1564755069067552832243,[(117, 156), (138, 159)]⟩
def t114 : List Row := r114 :: t115
def r113 : Row := ⟨113,2417102259098328115346,3157615962289454364919,[(117, 156), (132, 160)]⟩
def t113 : List Row := r113 :: t114
def r112 : Row := ⟨112,5101876239701576818898,1714963375074334927095,[(117, 156), (126, 161), (161, 168), (161, 189), (161, 231), (161, 252)]⟩
def t112 : List Row := r112 :: t113
def r111 : Row := ⟨111,12451629404685111165138,3159806207889822509271,[(117, 156), (120, 162)]⟩
def t111 : List Row := r111 :: t112
def r110 : Row := ⟨110,5095095753270774251586,1710694969254293915095,[(114, 163), (117, 156)]⟩
def t110 : List Row := r110 :: t111
def r109 : Row := ⟨109,3011666708910250672194,3022088109543193429463,[(117, 156)]⟩
def t109 : List Row := r109 :: t110
def r108 : Row := ⟨108,14539209953984741983554,1709575070742521267671,[(109, 164), (117, 156)]⟩
def t108 : List Row := r108 :: t109
def r107 : Row := ⟨107,2957432924868677403970,4202608720268017227607,[(117, 156)]⟩
def t107 : List Row := r107 :: t108
def r106 : Row := ⟨106,5239525386279654135110,1755851533573187123015,[(117, 156)]⟩
def t106 : List Row := r106 :: t107
def r105 : Row := ⟨105,12406883878777687512838,4186599895523298852687,[(112, 161), (112, 231), (117, 156), (133, 140), (140, 224), (147, 168), (147, 266), (154, 259)]⟩
def t105 : List Row := r105 :: t106
def r104 : Row := ⟨104,5183706340355028300550,1757910727799707713359,[(117, 130), (117, 156), (117, 169), (117, 221), (117, 260), (130, 234), (156, 169), (156, 260)]⟩
def t104 : List Row := r104 :: t105
def r103 : Row := ⟨103,2963298045895145208326,4219483230916874649423,[(117, 156)]⟩
def t103 : List Row := r103 :: t104
def r102 : Row := ⟨102,14669812070777094187526,1758401926668246907663,[(108, 165), (117, 156)]⟩
def t102 : List Row := r102 :: t103
def r101 : Row := ⟨101,2954451556200284981262,4218495168733574982447,[(117, 156)]⟩
def t101 : List Row := r101 :: t102
def r100 : Row := ⟨100,4931051195088576464910,1693972648351219837487,[(117, 156)]⟩
def t100 : List Row := r100 :: t101
def r99 : Row := ⟨99,12470190962532038295566,4209026655711623334575,[(117, 156)]⟩
def t99 : List Row := r99 :: t100
def r98 : Row := ⟨98,4917570629775617900590,1696912851594779773103,[(105, 147), (105, 175), (117, 156), (126, 175), (133, 231), (147, 175), (147, 245), (147, 266)]⟩
def t98 : List Row := r98 :: t99
def r97 : Row := ⟨97,3025307981055467847726,4524253114690199831727,[(117, 156)]⟩
def t97 : List Row := r97 :: t98
def r96 : Row := ⟨96,14216200506609211801774,493444355128741794991,[(107, 166), (117, 156)]⟩
def t96 : List Row := r96 :: t97
def r95 : Row := ⟨95,687141342664089142446,4673157184658162627759,[(117, 156)]⟩
def t95 : List Row := r95 :: t96
def r94 : Row := ⟨94,4734657946875794044078,491937191635011810495,[(117, 156)]⟩
def t94 : List Row := r94 :: t95
def r93 : Row := ⟨93,10133416665357348025516,4719297997714711950847,[(117, 156)]⟩
def t93 : List Row := r93 :: t94
def r92 : Row := ⟨92,4722366503323716334764,49185344912584343551,[(117, 156)]⟩
def t92 : List Row := r92 :: t93
def r91 : Row := ⟨91,0,4722366482869645213695,[(93, 180), (96, 177), (99, 174), (102, 171), (104, 117), (105, 168), (108, 165), (111, 162), (114, 159), (117, 156), (117, 234), (117, 260), (120, 153), (123, 150), (126, 147), (129, 144), (130, 195), (130, 234), (132, 141), (135, 138), (156, 195), (156, 208), (156, 234)]⟩
def t91 : List Row := r91 :: t92
def r90 : Row := ⟨90,14167099463339236608848,24601631382254125055,[(91, 183), (92, 272), (93, 183), (106, 167), (117, 156)]⟩
def t90 : List Row := r90 :: t91
def r89 : Row := ⟨89,491906795199455251280,4716211595455147756543,[(117, 156)]⟩
def t89 : List Row := r89 :: t90
def r88 : Row := ⟨88,4728521270347406789456,688690449083262520191,[(94, 270), (117, 156)]⟩
def t88 : List Row := r88 :: t89
def r87 : Row := ⟨87,11116469162032123347792,4623947787490650311519,[(91, 186), (93, 180), (99, 186), (117, 156)]⟩
def t87 : List Row := r87 :: t88
def r86 : Row := ⟨86,4747052119963570536784,689435067819651009367,[(96, 268), (117, 156)]⟩
def t86 : List Row := r86 :: t87
def r85 : Row := ⟨85,1660236928328579416144,4623607031822056465239,[(117, 156)]⟩
def t85 : List Row := r85 :: t86
def r84 : Row := ⟨84,14260053754332469035024,700580678876008329555,[(91, 189), (98, 175), (98, 266), (105, 168), (105, 189), (117, 156), (147, 189)]⟩
def t84 : List Row := r84 :: t85
def r83 : Row := ⟨83,1623679683383971590160,4617879960477669242195,[(117, 156)]⟩
def t83 : List Row := r83 :: t84
def r82 : Row := ⟨82,4808271080213142220816,699421392082411713619,[(100, 264), (117, 156)]⟩
def t82 : List Row := r82 :: t83
def r81 : Row := ⟨81,11074279428865585787904,4046075174874576057427,[(91, 192), (96, 177), (111, 192), (117, 156)]⟩
def t81 : List Row := r81 :: t82
def r80 : Row := ⟨80,4807778671540677202945,3074372521796657443987,[(102, 262), (117, 156)]⟩
def t80 : List Row := r80 :: t81
def r79 : Row := ⟨79,1500097913439911953409,4012071122969836215443,[(117, 156)]⟩
def t79 : List Row := r79 :: t80
def r78 : Row := ⟨78,14877700076506609634433,3222980449716604853939,[(79, 195), (80, 195), (81, 195), (82, 195), (83, 195), (84, 195), (85, 195), (86, 195), (87, 195), (88, 195), (89, 195), (90, 195), (91, 104), (91, 156), (91, 195), (91, 234), (91, 260), (92, 195), (93, 195), (94, 195), (95, 195), (96, 195), (97, 195), (98, 195), (99, 195), (100, 195), (101, 195), (102, 195), (103, 195), (104, 169), (104, 195), (104, 234), (104, 260), (105, 195), (106, 195), (107, 195), (108, 195), (109, 195), (110, 195), (111, 195), (112, 195), (113, 195), (114, 195), (115, 195), (116, 195), (117, 156), (117, 195), (118, 195), (119, 195), (120, 195), (121, 195), (122, 195), (123, 195), (124, 195), (125, 195), (126, 195), (127, 195), (128, 195), (129, 195), (130, 143), (130, 195), (131, 195), (132, 195), (133, 195), (134, 195), (135, 195), (136, 195), (137, 195), (138, 195), (139, 195), (140, 195), (141, 195), (142, 195), (143, 195), (143, 221), (144, 195), (145, 195), (146, 195), (147, 195), (148, 195), (149, 195), (150, 195), (151, 195), (152, 195), (153, 195), (154, 195), (155, 195), (156, 195), (156, 208), (156, 234), (157, 195), (158, 195), (159, 195), (160, 195), (161, 195), (162, 195), (163, 195), (164, 195), (165, 195), (166, 195), (167, 195), (168, 195), (169, 195), (170, 195), (171, 195), (172, 195), (173, 195), (174, 195), (175, 195), (176, 195), (177, 195), (178, 195), (179, 195), (180, 195), (181, 195), (183, 195), (184, 195), (185, 195), (186, 195), (187, 195), (188, 195), (189, 195), (190, 195), (191, 195), (192, 195), (193, 195), (194, 195), (195, 196), (195, 197), (195, 198), (195, 199), (195, 200), (195, 201), (195, 202), (195, 203), (195, 204), (195, 205), (195, 206), (195, 207), (195, 208), (195, 209), (195, 210), (195, 211), (195, 212), (195, 213), (195, 214), (195, 215), (195, 216), (195, 217), (195, 218), (195, 219), (195, 220), (195, 221), (195, 222), (195, 223), (195, 224), (195, 225), (195, 226), (195, 227), (195, 228), (195, 229), (195, 230), (195, 231), (195, 232), (195, 233), (195, 234), (195, 235), (195, 236), (195, 237), (195, 238), (195, 239), (195, 240), (195, 241), (195, 242), (195, 243), (195, 244), (195, 245), (195, 246), (195, 247), (195, 248), (195, 249), (195, 250), (195, 251), (195, 252), (195, 253), (195, 254), (195, 255), (195, 256), (195, 257), (195, 258), (195, 259), (195, 260), (195, 261), (195, 262), (195, 263), (195, 264), (195, 265), (195, 266), (195, 267), (195, 268), (195, 269), (195, 270), (195, 271), (195, 272), (208, 260), (234, 260), (247, 260)]⟩
def t78 : List Row := r78 :: t79
def r77 : Row := ⟨77,1501708704688807086209,4020921076718719749795,[(78, 195), (84, 196), (117, 156), (147, 196), (168, 196), (196, 231), (196, 252), (210, 259)]⟩
def t77 : List Row := r77 :: t78
def r76 : Row := ⟨76,5351180003113268676737,3225193189287814532769,[(78, 195), (90, 197), (106, 258), (117, 156)]⟩
def t76 : List Row := r76 :: t77
def r75 : Row := ⟨75,10941301798689615415937,3946005777145514601377,[(78, 195), (91, 198), (96, 198), (99, 174), (117, 156), (123, 198)]⟩
def t75 : List Row := r75 :: t76
def r74 : Row := ⟨74,5350863243646490804897,3216537649947453664161,[(78, 195), (102, 199), (108, 256), (117, 156)]⟩
def t74 : List Row := r74 :: t75
def r73 : Row := ⟨73,1189851695020454880161,3941229494290583632809,[(78, 195), (108, 200), (117, 156)]⟩
def t73 : List Row := r73 :: t74
def r72 : Row := ⟨72,14947073524252027200289,3163145051596749271977,[(78, 195), (79, 194), (91, 201), (103, 170), (110, 254), (114, 201), (117, 156), (129, 201)]⟩
def t72 : List Row := r72 :: t73
def r71 : Row := ⟨71,1264045855536540889377,3921567177390440281065,[(78, 195), (117, 156), (120, 202)]⟩
def t71 : List Row := r71 :: t72
def r70 : Row := ⟨70,5486249686536534905121,3457169094611836434409,[(78, 195), (105, 112), (105, 175), (105, 203), (105, 231), (112, 189), (112, 252), (117, 156), (126, 203), (147, 217), (168, 203), (189, 203), (203, 231), (203, 252)]⟩
def t70 : List Row := r70 :: t71
def r69 : Row := ⟨69,10700288322785080791329,3958444721570133661033,[(78, 195), (91, 204), (102, 171), (117, 156), (132, 204), (135, 204)]⟩
def t69 : List Row := r69 :: t70
def r68 : Row := ⟨68,5481027395321768449385,3466812254306457900393,[(78, 195), (114, 250), (117, 156), (138, 205)]⟩
def t68 : List Row := r68 :: t69
def r67 : Row := ⟨67,1256180681352342406217,3954039701348058848617,[(78, 195), (117, 156), (144, 206)]⟩
def t67 : List Row := r67 :: t68
def r66 : Row := ⟨66,14933081987211942069321,3424678096084721634665,[(78, 195), (80, 193), (91, 207), (102, 171), (116, 248), (117, 156), (141, 207), (150, 207)]⟩
def t66 : List Row := r66 :: t67
def r65 : Row := ⟨65,1296570870314324626505,3661214565937864477817,[(78, 104), (78, 195), (78, 247), (117, 156), (130, 195), (156, 208), (195, 208), (208, 234), (234, 247)]⟩
def t65 : List Row := r65 :: t66
def r64 : Row := ⟨64,5469771008704893847625,3423551689074152811613,[(78, 195), (117, 156), (118, 246), (162, 209)]⟩
def t64 : List Row := r64 :: t65
def r63 : Row := ⟨63,10669181948224192194633,3678881533288070491741,[(70, 112), (70, 203), (77, 140), (77, 196), (78, 195), (84, 189), (91, 210), (98, 175), (98, 266), (105, 168), (112, 161), (117, 156), (133, 140), (140, 189), (140, 224), (147, 210), (168, 210), (189, 224), (210, 231), (224, 259), (238, 245)]⟩
def t63 : List Row := r63 :: t64
def r62 : Row := ⟨62,5618261102095997675529,3479069860993204841181,[(78, 195), (117, 156), (120, 244), (174, 211)]⟩
def t62 : List Row := r62 :: t63
def r61 : Row := ⟨61,1238693193937194344985,3825858207302641613533,[(78, 195), (117, 156), (180, 212)]⟩
def t61 : List Row := r61 :: t62
def r60 : Row := ⟨60,15053165974073838682649,3483672989282333391581,[(78, 195), (81, 192), (91, 213), (101, 172), (117, 156), (122, 242), (153, 213), (186, 213)]⟩
def t60 : List Row := r60 :: t61
def r59 : Row := ⟨59,1236222639271408325265,3757901225897700782749,[(78, 195), (117, 156), (192, 214)]⟩
def t59 : List Row := r59 :: t60
def r58 : Row := ⟨58,5096503656371542168209,3328121511615826416541,[(78, 195), (117, 156), (124, 240), (198, 215)]⟩
def t58 : List Row := r58 :: t59
def r57 : Row := ⟨57,10635774248495731577489,3755474230491508561821,[(78, 195), (91, 216), (108, 165), (117, 156), (159, 216), (204, 216)]⟩
def t57 : List Row := r57 :: t58
def r56 : Row := ⟨56,5098669559359535743125,3383706184285200816029,[(63, 119), (78, 195), (84, 217), (105, 217), (105, 238), (117, 156), (126, 217), (126, 238), (133, 189), (189, 217), (189, 238), (210, 217), (217, 231), (231, 238)]⟩
def t56 : List Row := r56 :: t57
def r55 : Row := ⟨55,1339163434653611820437,1394582080870422124445,[(78, 195), (117, 156), (216, 218)]⟩
def t55 : List Row := r55 :: t56
def r54 : Row := ⟨54,14538704024618437772693,3383197676318123470261,[(78, 195), (82, 191), (91, 219), (100, 173), (117, 156), (128, 236), (165, 219), (219, 222)]⟩
def t54 : List Row := r54 :: t55
def r53 : Row := ⟨53,1328908951204282574085,1934231650681251278261,[(78, 195), (117, 156), (220, 228)]⟩
def t53 : List Row := r53 :: t54
def r52 : Row := ⟨52,5146758782610913635589,3388848054811205922229,[(65, 117), (78, 130), (78, 195), (78, 221), (91, 195), (91, 234), (117, 130), (117, 156), (117, 195), (117, 221), (117, 260), (130, 195), (130, 234), (156, 208), (156, 234), (169, 234), (195, 208), (195, 221), (195, 247), (221, 234), (234, 260)]⟩
def t52 : List Row := r52 :: t53
def r51 : Row := ⟨51,10777656734594392680709,1926481707173883309493,[(78, 195), (91, 222), (111, 162), (117, 156), (171, 222), (222, 240)]⟩
def t51 : List Row := r51 :: t52
def r50 : Row := ⟨50,5083272299468483094565,3386775383525031046517,[(78, 195), (117, 156), (132, 232), (223, 246)]⟩
def t50 : List Row := r50 :: t51
def r49 : Row := ⟨49,1335453618242403321893,1999717252680857614709,[(63, 224), (78, 195), (84, 133), (105, 224), (117, 156), (147, 224), (189, 224), (189, 238), (210, 224), (224, 252), (231, 266)]⟩
def t49 : List Row := r49 :: t50
def r48 : Row := ⟨48,14510258118983848955941,2796577151033347070821,[(78, 195), (83, 190), (91, 225), (99, 174), (117, 156), (134, 230), (177, 225), (225, 258)]⟩
def t48 : List Row := r48 :: t49
def r47 : Row := ⟨47,149930224856600973349,2019176272457275265637,[(78, 195), (117, 156), (226, 264)]⟩
def t47 : List Row := r47 :: t48
def r46 : Row := ⟨46,4769205135088806105701,2709324686122418016869,[(78, 195), (117, 156), (136, 228), (227, 270)]⟩
def t46 : List Row := r46 :: t47
def r45 : Row := ⟨45,9464353042931212980837,2014936921871125156453,[(78, 195), (91, 228), (114, 159), (117, 156), (183, 228), (228, 270)]⟩
def t45 : List Row := r45 :: t46
def r44 : Row := ⟨44,4727352856690746262117,2857926667028919071333,[(78, 195), (117, 156), (138, 226), (229, 264)]⟩
def t44 : List Row := r44 :: t45
def r43 : Row := ⟨43,684422240096961430085,2353855563469300639461,[(78, 195), (117, 156), (230, 258)]⟩
def t43 : List Row := r43 :: t44
def r42 : Row := ⟨42,14174053153802648821825,2811244231896161478373,[(49, 224), (63, 231), (78, 195), (84, 189), (91, 231), (98, 175), (105, 231), (117, 156), (119, 154), (133, 140), (140, 224), (161, 203), (189, 231), (231, 252)]⟩
def t42 : List Row := r42 :: t43
def r41 : Row := ⟨41,692483365792503718977,2206634106758792113901,[(78, 195), (117, 156), (232, 246)]⟩
def t41 : List Row := r41 :: t42
def r40 : Row := ⟨40,7085877040299620066433,3992732917104576458701,[(78, 195), (117, 156), (142, 222), (233, 240)]⟩
def t40 : List Row := r40 :: t41
def r39 : Row := ⟨39,10155333593636964420737,2209986661050714353101,[(40, 234), (41, 234), (42, 234), (43, 234), (44, 234), (45, 234), (46, 234), (47, 234), (48, 234), (49, 234), (50, 234), (51, 234), (52, 234), (53, 234), (54, 234), (55, 234), (56, 234), (57, 234), (58, 234), (59, 234), (60, 234), (61, 234), (62, 234), (63, 234), (64, 234), (65, 208), (65, 234), (66, 234), (67, 234), (68, 234), (69, 234), (70, 234), (71, 234), (72, 234), (73, 234), (74, 234), (75, 234), (76, 234), (77, 234), (78, 91), (78, 195), (78, 234), (79, 234), (80, 234), (81, 234), (82, 234), (83, 234), (84, 234), (85, 234), (86, 234), (87, 234), (88, 234), (89, 234), (90, 234), (91, 208), (91, 234), (92, 234), (93, 234), (94, 234), (95, 234), (96, 234), (97, 234), (98, 234), (99, 234), (100, 234), (101, 234), (102, 234), (103, 234), (104, 117), (104, 143), (104, 169), (104, 234), (104, 260), (105, 234), (106, 234), (107, 234), (108, 234), (109, 234), (110, 234), (111, 234), (112, 234), (113, 234), (114, 234), (115, 234), (116, 234), (117, 156), (117, 234), (117, 260), (118, 234), (119, 234), (120, 234), (121, 234), (122, 234), (123, 234), (124, 234), (125, 234), (126, 234), (127, 234), (128, 234), (129, 234), (130, 234), (131, 234), (132, 234), (133, 234), (134, 234), (135, 234), (136, 234), (137, 234), (138, 234), (139, 234), (140, 234), (141, 234), (142, 234), (143, 234), (144, 234), (145, 234), (146, 234), (147, 234), (148, 234), (149, 234), (150, 234), (151, 234), (152, 234), (153, 234), (154, 234), (155, 234), (156, 234), (157, 234), (158, 234), (159, 234), (160, 234), (161, 234), (162, 234), (163, 234), (164, 234), (165, 234), (166, 234), (167, 234), (168, 234), (169, 208), (169, 234), (170, 234), (171, 234), (172, 234), (173, 234), (174, 234), (175, 234), (176, 234), (177, 234), (178, 234), (179, 234), (180, 234), (181, 234), (183, 234), (184, 234), (185, 234), (186, 234), (187, 234), (188, 234), (189, 234), (190, 234), (191, 234), (192, 234), (193, 234), (194, 234), (195, 208), (195, 234), (196, 234), (197, 234), (198, 234), (199, 234), (200, 234), (201, 234), (202, 234), (203, 234), (204, 234), (205, 234), (206, 234), (207, 234), (208, 234), (208, 260), (209, 234), (210, 234), (211, 234), (212, 234), (213, 234), (214, 234), (215, 234), (216, 234), (217, 234), (218, 234), (219, 234), (220, 234), (221, 234), (221, 260), (222, 234), (223, 234), (224, 234), (225, 234), (226, 234), (227, 234), (228, 234), (229, 234), (230, 234), (231, 234), (232, 234), (233, 234), (234, 235), (234, 236), (234, 237), (234, 238), (234, 239), (234, 240), (234, 241), (234, 242), (234, 243), (234, 244), (234, 245), (234, 246), (234, 247), (234, 248), (234, 249), (234, 250), (234, 251), (234, 252), (234, 253), (234, 254), (234, 255), (234, 256), (234, 257), (234, 258), (234, 259), (234, 260), (234, 261), (234, 262), (234, 263), (234, 264), (234, 265), (234, 266), (234, 267), (234, 268), (234, 269), (234, 270), (234, 271), (234, 272)]⟩
def t39 : List Row := r39 :: t40
def r38 : Row := ⟨38,7232421597906706664577,3712008436903379328461,[(39, 234), (78, 195), (117, 156), (144, 220), (228, 235)]⟩
def t38 : List Row := r38 :: t39
def r37 : Row := ⟨37,705897663042868054401,2193202610154471546269,[(39, 234), (78, 195), (117, 156), (222, 236)]⟩
def t37 : List Row := r37 :: t38
def r36 : Row := ⟨36,16696118496859451920777,3719016800325002172829,[(39, 234), (78, 195), (85, 188), (91, 237), (97, 176), (117, 156), (146, 218), (201, 237), (216, 237)]⟩
def t36 : List Row := r36 :: t37
def r35 : Row := ⟨35,929273633482032091529,2184094727098864998813,[(39, 234), (78, 195), (84, 238), (105, 238), (112, 147), (117, 156), (126, 238), (189, 238), (210, 238), (217, 252), (231, 238)]⟩
def t35 : List Row := r35 :: t36
def r34 : Row := ⟨34,7259770018885868196105,3792957762242679607705,[(39, 234), (78, 195), (117, 156), (148, 216), (204, 239)]⟩
def t34 : List Row := r34 :: t35
def r33 : Row := ⟨33,10332640310289076715785,2185592916563467842457,[(39, 234), (78, 195), (91, 240), (117, 156), (120, 153), (198, 240), (207, 240)]⟩
def t33 : List Row := r33 :: t34
def r32 : Row := ⟨32,7259100638323379675161,3832655386445658092315,[(39, 234), (78, 195), (117, 156), (150, 214), (192, 241)]⟩
def t32 : List Row := r32 :: t33
def r31 : Row := ⟨31,887283440534487327257,2107224394743384269595,[(39, 234), (78, 195), (117, 156), (186, 242)]⟩
def t31 : List Row := r31 :: t32
def r30 : Row := ⟨30,16763487834017853366809,3835081877890102257211,[(39, 234), (78, 195), (86, 187), (91, 243), (96, 177), (117, 156), (152, 212), (180, 243), (213, 243)]⟩
def t30 : List Row := r30 :: t31
def r29 : Row := ⟨29,886075927614802412057,2086630072625385041467,[(39, 234), (78, 195), (117, 156), (174, 244)]⟩
def t29 : List Row := r29 :: t30
def r28 : Row := ⟨28,7201298630351682373145,3817592446066481557115,[(39, 234), (42, 245), (77, 105), (78, 195), (117, 156), (147, 231), (147, 245), (154, 189), (154, 210), (154, 231), (168, 245), (189, 245), (203, 231), (210, 245), (231, 245)]⟩
def t28 : List Row := r28 :: t29
def r27 : Row := ⟨27,10348929819801239522353,1061585087393246072443,[(39, 234), (78, 195), (91, 246), (117, 156), (123, 150), (162, 246), (219, 246)]⟩
def t27 : List Row := r27 :: t28
def r26 : Row := ⟨26,7197798746944461409329,3808950692133255487099,[(39, 91), (39, 104), (39, 195), (39, 208), (39, 234), (39, 247), (78, 104), (78, 156), (78, 195), (91, 156), (117, 156), (130, 156), (130, 195), (156, 208), (156, 221), (156, 247), (169, 195), (195, 208), (195, 247), (208, 234), (234, 247)]⟩
def t26 : List Row := r26 :: t27
def r25 : Row := ⟨25,913127380965589650545,1065748958989523557499,[(39, 234), (78, 195), (117, 156), (150, 248)]⟩
def t25 : List Row := r25 :: t26
def r24 : Row := ⟨24,16640711048330079508577,3656914961394253569275,[(39, 234), (78, 195), (87, 186), (91, 249), (95, 178), (117, 156), (144, 249), (158, 206), (225, 249)]⟩
def t24 : List Row := r24 :: t25
def r23 : Row := ⟨23,309203103471364739169,1067861799589399903483,[(39, 234), (78, 195), (117, 156), (138, 250)]⟩
def t23 : List Row := r23 :: t24
def r22 : Row := ⟨22,7121321451243029934177,3672953728369105336819,[(39, 234), (78, 195), (117, 156), (132, 251), (160, 204)]⟩
def t22 : List Row := r22 :: t23
def r21 : Row := ⟨21,9894498952555816575201,1143392960498821296627,[(28, 154), (28, 245), (35, 238), (39, 234), (56, 189), (56, 217), (63, 196), (63, 210), (77, 196), (78, 195), (91, 252), (98, 175), (98, 266), (105, 168), (105, 252), (117, 156), (119, 154), (126, 147), (126, 252), (140, 161), (189, 238), (189, 252), (196, 217), (203, 224), (231, 252)]⟩
def t21 : List Row := r21 :: t22
def r20 : Row := ⟨20,8264288864505999417793,4270943420176579817955,[(39, 234), (78, 195), (117, 156), (120, 253), (162, 202)]⟩
def t20 : List Row := r20 :: t21
def r19 : Row := ⟨19,151640738515677987265,1152703205308862948323,[(39, 234), (78, 195), (114, 254), (117, 156)]⟩
def t19 : List Row := r19 :: t20
def r18 : Row := ⟨18,17736797124893276733825,4201517242850721653731,[(39, 234), (78, 195), (88, 185), (91, 255), (94, 179), (108, 255), (117, 156), (164, 200), (237, 255)]⟩
def t18 : List Row := r18 :: t19
def r17 : Row := ⟨17,223386436071311212929,1148039354254554548195,[(39, 234), (78, 195), (102, 256), (117, 156)]⟩
def t17 : List Row := r17 :: t18
def r16 : Row := ⟨16,8296477243329586529027,4463098888396582391747,[(39, 234), (78, 195), (96, 257), (117, 156), (166, 198)]⟩
def t16 : List Row := r16 :: t17
def r15 : Row := ⟨15,9703420784693127939587,1145970167731187490691,[(39, 234), (78, 195), (90, 258), (91, 258), (117, 156), (129, 144), (243, 258)]⟩
def t15 : List Row := r15 :: t16
def r14 : Row := ⟨14,8281452063793685728771,4463859617727204171655,[(21, 35), (21, 63), (21, 196), (21, 259), (39, 234), (63, 259), (78, 195), (84, 259), (117, 156), (147, 196), (147, 259), (168, 196), (168, 259), (175, 189), (196, 231), (231, 259), (252, 259)]⟩
def t14 : List Row := r14 :: t15
def r13 : Row := ⟨13,258524694646667353603,572128425936659431175,[(26, 39), (39, 234), (39, 260), (78, 195), (78, 260), (117, 156), (117, 260), (130, 234), (156, 169), (156, 260), (169, 234), (195, 208)]⟩
def t13 : List Row := r13 :: t14
def r12 : Row := ⟨12,17713198822175188982787,4445525676082370477575,[(39, 234), (72, 261), (78, 195), (89, 184), (91, 261), (93, 180), (117, 156), (170, 194), (249, 261)]⟩
def t12 : List Row := r12 :: t13
def r11 : Row := ⟨11,129160989636592433155,290680070399634570759,[(39, 234), (66, 262), (78, 195), (117, 156)]⟩
def t11 : List Row := r11 :: t12
def r10 : Row := ⟨10,8854941589329336725507,4579386342104782601223,[(39, 234), (60, 263), (78, 195), (117, 156), (172, 192)]⟩
def t10 : List Row := r10 :: t11
def r9 : Row := ⟨9,9513909311580150161411,294589441507983357967,[(39, 234), (54, 264), (78, 195), (91, 264), (117, 156), (132, 141), (255, 264)]⟩
def t9 : List Row := r9 :: t10
def r8 : Row := ⟨8,9149724672680963047427,4649155690245893644319,[(39, 234), (48, 265), (78, 195), (117, 156), (174, 190)]⟩
def t8 : List Row := r8 :: t9
def r7 : Row := ⟨7,36605292680778219527,295075988254217977919,[(21, 266), (39, 234), (42, 266), (63, 266), (78, 195), (84, 266), (105, 112), (105, 266), (117, 156), (126, 266), (147, 266), (168, 175), (189, 196)]⟩
def t7 : List Row := r7 :: t8
def r6 : Row := ⟨6,18594322494714750697479,4685509019125493399679,[(36, 267), (39, 234), (78, 195), (90, 183), (91, 267), (92, 181), (117, 156), (176, 188), (261, 267)]⟩
def t6 : List Row := r6 :: t7
def r5 : Row := ⟨5,4593671637080997895,36892925472342540799,[(30, 268), (39, 234), (78, 195), (117, 156)]⟩
def t5 : List Row := r5 :: t6
def r4 : Row := ⟨4,9370945993838203764767,4720060710229142143999,[(24, 269), (39, 234), (78, 195), (117, 156), (178, 186)]⟩
def t4 : List Row := r4 :: t5
def r3 : Row := ⟨3,9444768990138262880383,9223372002495053823,[(18, 270), (39, 234), (78, 195), (91, 270), (117, 156), (135, 138), (267, 270)]⟩
def t3 : List Row := r3 :: t4
def r2 : Row := ⟨2,9442427122730076734463,4722364231069833625599,[(12, 271), (39, 234), (78, 195), (117, 156), (180, 184)]⟩
def t2 : List Row := r2 :: t3
def r1 : Row := ⟨1,2097151,8796093022207,[(6, 272), (39, 234), (78, 195), (117, 156)]⟩
def t1 : List Row := r1 :: t2
set_option maxRecDepth 4000 in
theorem exactIndex : t1.map Row.i = (List.range' 1 272).erase 182 := by decide +kernel

end CyclicSchur.Four.Table

/-! The only 18 four-split supports not eliminated in this proof. -/
namespace CyclicSchur.Four
open Transfer Obstruction

def listed : List (List Nat) := [
 [13,130,182,234], [14,182,196,231], [26,130,182,195], [26,156,182,208],
 [26,156,182,221], [26,182,195,208], [39,104,182,260], [39,182,208,260],
 [52,117,130,182], [52,117,182,260], [52,130,182,234], [52,182,195,208],
 [56,105,182,238], [56,182,231,238], [65,78,104,182], [65,182,234,247],
 [78,104,182,260], [78,182,247,260]]

def excluded (D : List Nat) : Prop :=
  ∀ (_ : FiveBound) (w : Paint), Proper 546 w → splits w ≠ D

def resolved (D : List Nat) := D ∈ listed ∨ excluded D

def emptyTest (S : List Nat) (p : Nat × Nat) : Bool :=
  (p.1*p.2%546 == 1) && scan S (fun a b c => decide (¬visible p.1 a b c))

def allEmpty : List (List Nat) → List (Nat × Nat) → Bool
  | [], [] => true
  | s :: ss, p :: ps => emptyTest s p && allEmpty ss ps
  | _,_ => false

private theorem noSide (five : FiveBound) {C : List (List Nat)} {U : List (Nat × Nat)}
    (h : allEmpty C U = true) {s : List Nat} (hs : s ∈ C) : ¬graph s := by
  induction C generalizing U with
  | nil => simp at hs
  | cons a C ih =>
    cases U with
    | nil => simp [allEmpty] at h
    | cons p ps =>
      simp only [allEmpty,emptyTest,Bool.and_eq_true,beq_iff_eq] at h
      rcases List.mem_cons.mp hs with rfl|k
      · exact absent five h.1.1 h.1.2
      · exact ih h.2 k

theorem bySlopes {D : List Nat} (U : List (Nat × Nat))
    (h : allEmpty (choices D) U = true) : resolved D := by
  right
  intro five w pr sd
  obtain ⟨s,hs,g,_⟩ := existsProjection pr
  rw [sd] at hs
  exact noSide five h hs g

inductive Solved (x : Nat) : List (Nat × Nat) → Prop where
  | nil : Solved x []
  | cons {y z : Nat} {t : List (Nat × Nat)}
      (proof : resolved (support x y z)) (rest : Solved x t) : Solved x ((y,z)::t)

inductive Finished : List Row → Prop where
  | nil : Finished []
  | cons {r : Row} {t : List Row} (proof : Solved r.i r.keep)
      (rest : Finished t) : Finished (r :: t)

private theorem allResolved {T : List Row} (h : Finished T) {r : Row}
    (hr : r ∈ T) {q : Nat × Nat} (hq : q ∈ r.keep) : resolved (support r.i q.1 q.2) := by
  have go {x : Nat} {L : List (Nat × Nat)} (e : Solved x L) (k : q ∈ L) :
      resolved (support x q.1 q.2) := by
    induction e with
    | nil => simp at k
    | cons p _ ih =>
      rcases List.mem_cons.mp k with rfl|k
      · exact p
      · exact ih k
  induction h with
  | nil => simp at hr
  | cons p _ ih =>
    rcases List.mem_cons.mp hr with rfl|k
    · exact go p hq
    · exact ih k

theorem conclusion {T : List Row} (idx : T.map Row.i = (List.range' 1 272).erase 182)
    (ck : Checked T) (done : Finished T) (five : FiveBound)
    {w : Paint} (pr : Proper 546 w) (n : (splits w).length = 4) :
    splits w ∈ listed := by
  obtain ⟨r,m,q,z,sd⟩ := broad ck idx pr five n
  rcases allResolved done m z with yes|no
  · rwa [sd]
  · exact False.elim (no five w pr sd)

end CyclicSchur.Four

/-! One inverse slope per orientation, in the order given by choices.
Each of the 16 projections would miss a required triangle. -/
namespace CyclicSchur.Four.Table
open Transfer Obstruction
set_option maxHeartbeats 2000000

theorem row_1_6_182_272 : resolved [1,6,182,272] :=
  bySlopes [(107,347),(107,347),(107,347),(107,347),(121,361),(163,67),(121,361),(163,67),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_2_12_182_271 : resolved [2,12,182,271] :=
  bySlopes [(53,443),(53,443),(53,443),(53,443),(59,509),(83,125),(59,509),(83,125),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_2_180_182_184 : resolved [2,180,182,184] :=
  bySlopes [(43,127),(41,293),(43,127),(41,293),(85,379),(41,293),(85,379),(41,293),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_91_182_270 : resolved [3,91,182,270] :=
  bySlopes [(31,229),(31,229),(31,229),(31,229),(29,113),(29,113),(29,113),(29,113),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_4_24_182_269 : resolved [4,24,182,269] :=
  bySlopes [(29,113),(41,293),(29,113),(41,293),(31,229),(41,293),(31,229),(41,293),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_4_178_182_186 : resolved [4,178,182,186] :=
  bySlopes [(25,415),(23,95),(25,415),(23,95),(43,127),(23,95),(43,127),(23,95),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_5_117_156_182 : resolved [5,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(37,487),(37,487),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_90_182_183 : resolved [6,90,182,183] :=
  bySlopes [(29,113),(107,347),(29,113),(107,347),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_176_182_188 : resolved [6,176,182,188] :=
  bySlopes [(47,395),(17,257),(47,395),(17,257),(31,229),(17,257),(31,229),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_42_182_266 : resolved [7,42,182,266] :=
  bySlopes [(17,257),(31,229),(17,257),(31,229),(17,257),(25,415),(17,257),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_105_112_182 : resolved [7,105,112,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(31,229),(31,229),(19,115),(19,115),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1)] (by decide +kernel)
theorem row_7_147_182_266 : resolved [7,147,182,266] :=
  bySlopes [(17,257),(25,415),(17,257),(25,415),(17,257),(25,415),(17,257),(25,415),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_8_78_182_195 : resolved [8,78,182,195] :=
  bySlopes [(23,95),(25,415),(23,95),(25,415),(23,95),(19,115),(23,95),(19,115),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_54_182_264 : resolved [9,54,182,264] :=
  bySlopes [(17,257),(25,415),(17,257),(25,415),(17,257),(19,115),(17,257),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_132_141_182 : resolved [9,132,141,182] :=
  bySlopes [(71,323),(71,323),(11,149),(11,149),(25,415),(25,415),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1)] (by decide +kernel)
theorem row_10_78_182_195 : resolved [10,78,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(19,115),(17,257),(19,115),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_11_66_182_262 : resolved [11,66,182,262] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(17,257),(11,149),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_72_182_261 : resolved [12,72,182,261] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(17,257),(11,149),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_93_180_182 : resolved [12,93,180,182] :=
  bySlopes [(19,115),(19,115),(37,487),(37,487),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_13_39_182_234 : resolved [13,39,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(11,149),(17,257),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_13_117_182_260 : resolved [13,117,182,260] :=
  bySlopes [(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_21_182_196 : resolved [14,21,182,196] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_78_182_195 : resolved [14,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_147_182_259 : resolved [14,147,182,259] :=
  bySlopes [(29,113),(17,257),(29,113),(17,257),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_182_231_259 : resolved [14,182,231,259] :=
  bySlopes [(11,149),(25,415),(11,149),(17,257),(11,149),(25,415),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_90_182_258 : resolved [15,90,182,258] :=
  bySlopes [(29,113),(11,149),(29,113),(11,149),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_182_243_258 : resolved [15,182,243,258] :=
  bySlopes [(31,229),(17,257),(11,149),(11,149),(31,229),(17,257),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_16_117_156_182 : resolved [16,117,156,182] :=
  bySlopes [(43,127),(43,127),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_17_102_182_256 : resolved [17,102,182,256] :=
  bySlopes [(23,95),(19,115),(23,95),(19,115),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_88_182_185 : resolved [18,88,182,185] :=
  bySlopes [(11,149),(41,293),(11,149),(41,293),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_117_156_182 : resolved [18,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_19_78_182_195 : resolved [19,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(5,437),(19,115),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_20_78_182_195 : resolved [20,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(5,437),(19,115),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_28_154_182 : resolved [21,28,154,182] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(17,257),(17,257),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_56_182_189 : resolved [21,56,182,189] :=
  bySlopes [(37,487),(5,437),(37,487),(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_78_182_195 : resolved [21,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(37,487),(5,437),(37,487),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_105_182_252 : resolved [21,105,182,252] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_126_182_252 : resolved [21,126,182,252] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_22_39_182_234 : resolved [22,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_22_160_182_204 : resolved [22,160,182,204] :=
  bySlopes [(37,487),(5,437),(37,487),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_23_138_182_250 : resolved [23,138,182,250] :=
  bySlopes [(5,437),(19,115),(5,437),(19,115),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_91_182_249 : resolved [24,91,182,249] :=
  bySlopes [(17,257),(41,293),(17,257),(41,293),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_158_182_206 : resolved [24,158,182,206] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_25_117_156_182 : resolved [25,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_26_130_156_182 : resolved [26,130,156,182] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_27_117_156_182 : resolved [27,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_39_182_234 : resolved [28,39,182,234] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_117_156_182 : resolved [28,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_154_182_210 : resolved [28,154,182,210] :=
  bySlopes [(29,113),(5,437),(29,113),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_182_203_231 : resolved [28,182,203,231] :=
  bySlopes [(25,415),(23,95),(11,149),(11,149),(25,415),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_29_78_182_195 : resolved [29,78,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(29,113),(5,437),(29,113),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_78_182_195 : resolved [30,78,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(29,113),(5,437),(29,113),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_117_156_182 : resolved [30,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_31_39_182_234 : resolved [31,39,182,234] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_32_39_182_234 : resolved [32,39,182,234] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_32_182_192_241 : resolved [32,182,192,241] :=
  bySlopes [(47,395),(29,113),(5,437),(11,149),(47,395),(29,113),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_117_156_182 : resolved [33,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_34_39_182_234 : resolved [34,39,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_34_182_204_239 : resolved [34,182,204,239] :=
  bySlopes [(29,113),(23,95),(5,437),(5,437),(29,113),(23,95),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_105_182_238 : resolved [35,105,182,238] :=
  bySlopes [(19,115),(23,95),(19,115),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_182_189_238 : resolved [35,182,189,238] :=
  bySlopes [(11,149),(5,437),(5,437),(5,437),(11,149),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_78_182_195 : resolved [36,78,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_117_156_182 : resolved [36,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_37_39_182_234 : resolved [37,39,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_38_39_182_234 : resolved [38,39,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(53,443),(5,437),(53,443),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_38_182_228_235 : resolved [38,182,228,235] :=
  bySlopes [(11,149),(23,95),(5,437),(5,437),(11,149),(23,95),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_43_182_234 : resolved [39,43,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_47_182_234 : resolved [39,47,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_51_182_234 : resolved [39,51,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_55_182_234 : resolved [39,55,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_59_182_234 : resolved [39,59,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_63_182_234 : resolved [39,63,182,234] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(5,437),(29,113),(5,437),(29,113),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_66_182_234 : resolved [39,66,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_70_182_234 : resolved [39,70,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_74_182_234 : resolved [39,74,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_78_91_182 : resolved [39,78,91,182] :=
  bySlopes [(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_82_182_234 : resolved [39,82,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_86_182_234 : resolved [39,86,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_90_182_234 : resolved [39,90,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_93_182_234 : resolved [39,93,182,234] :=
  bySlopes [(31,229),(37,487),(31,229),(37,487),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_97_182_234 : resolved [39,97,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_101_182_234 : resolved [39,101,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_104_143_182 : resolved [39,104,143,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_39_106_182_234 : resolved [39,106,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_110_182_234 : resolved [39,110,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_114_182_234 : resolved [39,114,182,234] :=
  bySlopes [(11,149),(47,395),(11,149),(47,395),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_119_182_234 : resolved [39,119,182,234] :=
  bySlopes [(11,149),(79,235),(11,149),(79,235),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_123_182_234 : resolved [39,123,182,234] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_127_182_234 : resolved [39,127,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_131_182_234 : resolved [39,131,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_135_182_234 : resolved [39,135,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_139_182_234 : resolved [39,139,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_143_182_234 : resolved [39,143,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_147_182_234 : resolved [39,147,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_151_182_234 : resolved [39,151,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_155_182_234 : resolved [39,155,182,234] :=
  bySlopes [(101,173),(5,437),(101,173),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_160_182_234 : resolved [39,160,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_164_182_234 : resolved [39,164,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_168_182_234 : resolved [39,168,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_171_182_234 : resolved [39,171,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_175_182_234 : resolved [39,175,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_179_182_234 : resolved [39,179,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_184_234 : resolved [39,182,184,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_188_234 : resolved [39,182,188,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_192_234 : resolved [39,182,192,234] :=
  bySlopes [(25,415),(5,437),(31,229),(5,437),(25,415),(5,437),(31,229),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_197_234 : resolved [39,182,197,234] :=
  bySlopes [(31,229),(5,437),(53,443),(5,437),(31,229),(5,437),(53,443),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_201_234 : resolved [39,182,201,234] :=
  bySlopes [(17,257),(5,437),(25,415),(5,437),(17,257),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_205_234 : resolved [39,182,205,234] :=
  bySlopes [(17,257),(23,95),(11,149),(5,437),(17,257),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_210_234 : resolved [39,182,210,234] :=
  bySlopes [(17,257),(19,115),(11,149),(5,437),(17,257),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_214_234 : resolved [39,182,214,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_218_234 : resolved [39,182,218,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_222_234 : resolved [39,182,222,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_226_234 : resolved [39,182,226,234] :=
  bySlopes [(11,149),(23,95),(11,149),(5,437),(11,149),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_230_234 : resolved [39,182,230,234] :=
  bySlopes [(11,149),(23,95),(11,149),(5,437),(11,149),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_235 : resolved [39,182,234,235] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_239 : resolved [39,182,234,239] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_243 : resolved [39,182,234,243] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_247 : resolved [39,182,234,247] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_251 : resolved [39,182,234,251] :=
  bySlopes [(25,415),(17,257),(5,437),(5,437),(25,415),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_255 : resolved [39,182,234,255] :=
  bySlopes [(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_259 : resolved [39,182,234,259] :=
  bySlopes [(67,163),(11,149),(5,437),(5,437),(67,163),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_264 : resolved [39,182,234,264] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_268 : resolved [39,182,234,268] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_272 : resolved [39,182,234,272] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_40_182_233_240 : resolved [40,182,233,240] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_49_182_224 : resolved [42,49,182,224] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_91_182_231 : resolved [42,91,182,231] :=
  bySlopes [(11,149),(11,149),(11,149),(11,149),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_119_154_182 : resolved [42,119,154,182] :=
  bySlopes [(17,257),(17,257),(43,127),(43,127),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_182_189_231 : resolved [42,182,189,231] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_43_182_230_258 : resolved [43,182,230,258] :=
  bySlopes [(29,113),(29,113),(5,437),(5,437),(29,113),(29,113),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_44_182_229_264 : resolved [44,182,229,264] :=
  bySlopes [(47,395),(41,293),(5,437),(5,437),(47,395),(41,293),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_45_117_156_182 : resolved [45,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_46_117_156_182 : resolved [46,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_47_117_156_182 : resolved [47,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_91_182_225 : resolved [48,91,182,225] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_177_182_225 : resolved [48,177,182,225] :=
  bySlopes [(55,139),(5,437),(55,139),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_84_133_182 : resolved [49,84,133,182] :=
  bySlopes [(31,229),(31,229),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_49_182_189_224 : resolved [49,182,189,224] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_182_231_266 : resolved [49,182,231,266] :=
  bySlopes [(17,257),(37,487),(5,437),(5,437),(17,257),(37,487),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_50_182_223_246 : resolved [50,182,223,246] :=
  bySlopes [(19,115),(19,115),(5,437),(5,437),(19,115),(19,115),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_51_117_156_182 : resolved [51,117,156,182] :=
  bySlopes [(41,293),(41,293),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_78_182_195 : resolved [52,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_130_182_195 : resolved [52,130,182,195] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_182_221_234 : resolved [52,182,221,234] :=
  bySlopes [(29,113),(19,115),(17,257),(5,437),(29,113),(19,115),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_78_182_195 : resolved [54,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_117_156_182 : resolved [54,117,156,182] :=
  bySlopes [(43,127),(43,127),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_55_78_182_195 : resolved [55,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_78_182_195 : resolved [56,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_126_182_217 : resolved [56,126,182,217] :=
  bySlopes [(31,229),(23,95),(31,229),(23,95),(37,487),(5,437),(37,487),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_182_210_217 : resolved [56,182,210,217] :=
  bySlopes [(17,257),(25,415),(17,257),(5,437),(17,257),(25,415),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_57_108_165_182 : resolved [57,108,165,182] :=
  bySlopes [(11,149),(11,149),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_58_78_182_195 : resolved [58,78,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_59_78_182_195 : resolved [59,78,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_81_182_192 : resolved [60,81,182,192] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_122_182_242 : resolved [60,122,182,242] :=
  bySlopes [(41,293),(11,149),(41,293),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_61_117_156_182 : resolved [61,117,156,182] :=
  bySlopes [(29,113),(29,113),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_62_120_182_244 : resolved [62,120,182,244] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_77_140_182 : resolved [63,77,140,182] :=
  bySlopes [(37,487),(37,487),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_63_91_182_210 : resolved [63,91,182,210] :=
  bySlopes [(19,115),(19,115),(19,115),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_117_156_182 : resolved [63,117,156,182] :=
  bySlopes [(29,113),(29,113),(31,229),(31,229),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_168_182_210 : resolved [63,168,182,210] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_182_238_245 : resolved [63,182,238,245] :=
  bySlopes [(5,437),(19,115),(5,437),(5,437),(5,437),(19,115),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_64_162_182_209 : resolved [64,162,182,209] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_78_182_195 : resolved [66,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_116_182_248 : resolved [66,116,182,248] :=
  bySlopes [(29,113),(11,149),(29,113),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_67_78_182_195 : resolved [67,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_68_114_182_250 : resolved [68,114,182,250] :=
  bySlopes [(71,323),(11,149),(71,323),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_69_91_182_204 : resolved [69,91,182,204] :=
  bySlopes [(25,415),(25,415),(25,415),(25,415),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_69_135_182_204 : resolved [69,135,182,204] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(29,113),(5,437),(29,113),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_105_182_203 : resolved [70,105,182,203] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_117_156_182 : resolved [70,117,156,182] :=
  bySlopes [(43,127),(43,127),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_182_189_203 : resolved [70,182,189,203] :=
  bySlopes [(25,415),(19,115),(25,415),(5,437),(25,415),(19,115),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_71_117_156_182 : resolved [71,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_91_182_201 : resolved [72,91,182,201] :=
  bySlopes [(5,437),(29,113),(5,437),(29,113),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_117_156_182 : resolved [72,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_73_117_156_182 : resolved [73,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_74_117_156_182 : resolved [74,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_75_99_174_182 : resolved [75,99,174,182] :=
  bySlopes [(23,95),(23,95),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_76_90_182_197 : resolved [76,90,182,197] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_84_182_196 : resolved [77,84,182,196] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_182_196_231 : resolved [77,182,196,231] :=
  bySlopes [(37,487),(5,437),(11,149),(11,149),(37,487),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_80_182_195 : resolved [78,80,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(23,95),(11,149),(23,95),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_84_182_195 : resolved [78,84,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_88_182_195 : resolved [78,88,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_91_182_234 : resolved [78,91,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_94_182_195 : resolved [78,94,182,195] :=
  bySlopes [(37,487),(25,415),(37,487),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_98_182_195 : resolved [78,98,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_102_182_195 : resolved [78,102,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_106_182_195 : resolved [78,106,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_110_182_195 : resolved [78,110,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_114_182_195 : resolved [78,114,182,195] :=
  bySlopes [(47,395),(11,149),(47,395),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_119_182_195 : resolved [78,119,182,195] :=
  bySlopes [(79,235),(11,149),(79,235),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_123_182_195 : resolved [78,123,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_127_182_195 : resolved [78,127,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_131_182_195 : resolved [78,131,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_135_182_195 : resolved [78,135,182,195] :=
  bySlopes [(19,115),(31,229),(19,115),(31,229),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_139_182_195 : resolved [78,139,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_143_182_195 : resolved [78,143,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_147_182_195 : resolved [78,147,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_151_182_195 : resolved [78,151,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_155_182_195 : resolved [78,155,182,195] :=
  bySlopes [(5,437),(59,509),(5,437),(59,509),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_160_182_195 : resolved [78,160,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_164_182_195 : resolved [78,164,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_168_182_195 : resolved [78,168,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_172_182_195 : resolved [78,172,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_176_182_195 : resolved [78,176,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_180_182_195 : resolved [78,180,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_185_195 : resolved [78,182,185,195] :=
  bySlopes [(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_189_195 : resolved [78,182,189,195] :=
  bySlopes [(5,437),(25,415),(19,115),(11,149),(5,437),(25,415),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_193_195 : resolved [78,182,193,195] :=
  bySlopes [(5,437),(67,163),(47,395),(11,149),(5,437),(67,163),(47,395),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_198 : resolved [78,182,195,198] :=
  bySlopes [(5,437),(23,95),(17,257),(11,149),(5,437),(23,95),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_202 : resolved [78,182,195,202] :=
  bySlopes [(5,437),(23,95),(17,257),(11,149),(5,437),(23,95),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_206 : resolved [78,182,195,206] :=
  bySlopes [(23,95),(19,115),(11,149),(11,149),(23,95),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_211 : resolved [78,182,195,211] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_215 : resolved [78,182,195,215] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_219 : resolved [78,182,195,219] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_223 : resolved [78,182,195,223] :=
  bySlopes [(19,115),(23,95),(11,149),(11,149),(19,115),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_227 : resolved [78,182,195,227] :=
  bySlopes [(23,95),(23,95),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_231 : resolved [78,182,195,231] :=
  bySlopes [(37,487),(5,437),(11,149),(11,149),(37,487),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_236 : resolved [78,182,195,236] :=
  bySlopes [(47,395),(5,437),(11,149),(11,149),(47,395),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_240 : resolved [78,182,195,240] :=
  bySlopes [(19,115),(5,437),(11,149),(11,149),(19,115),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_244 : resolved [78,182,195,244] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_248 : resolved [78,182,195,248] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_252 : resolved [78,182,195,252] :=
  bySlopes [(5,437),(5,437),(17,257),(11,149),(5,437),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_256 : resolved [78,182,195,256] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_260 : resolved [78,182,195,260] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_264 : resolved [78,182,195,264] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_268 : resolved [78,182,195,268] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_272 : resolved [78,182,195,272] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_80_117_156_182 : resolved [80,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_81_117_156_182 : resolved [81,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_91_182_189 : resolved [84,91,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_105_182_189 : resolved [84,105,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_86_96_182_268 : resolved [86,96,182,268] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_87_99_182_186 : resolved [87,99,182,186] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(23,95),(17,257),(23,95),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_89_117_156_182 : resolved [89,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_90_106_167_182 : resolved [90,106,167,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_99_174_182 : resolved [91,99,174,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(23,95),(23,95),(23,95),(23,95),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_108_165_182 : resolved [91,108,165,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_117_182_260 : resolved [91,117,182,260] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(11,149),(29,113),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_129_144_182 : resolved [91,129,144,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_135_138_182 : resolved [91,135,138,182] :=
  bySlopes [(1,1),(1,1),(19,115),(19,115),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_92_117_156_182 : resolved [92,117,156,182] :=
  bySlopes [(1,1),(1,1),(31,229),(31,229),(37,487),(37,487),(31,229),(31,229),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_96_107_166_182 : resolved [96,107,166,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_105_175_182 : resolved [98,105,175,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(29,113),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_147_175_182 : resolved [98,147,175,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(29,113),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_100_117_156_182 : resolved [100,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_103_117_156_182 : resolved [103,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_117_182_221 : resolved [104,117,182,221] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(17,257),(19,115),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_156_182_260 : resolved [104,156,182,260] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(19,115),(29,113),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_133_140_182 : resolved [105,133,140,182] :=
  bySlopes [(1,1),(1,1),(19,115),(19,115),(29,113),(29,113),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_154_182_259 : resolved [105,154,182,259] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(19,115),(29,113),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_108_117_156_182 : resolved [108,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_111_117_156_182 : resolved [111,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(23,95),(23,95),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_112_161_168_182 : resolved [112,161,168,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_113_117_156_182 : resolved [113,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(37,487),(37,487),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_115_117_156_182 : resolved [115,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_118_156_182 : resolved [117,118,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(71,323),(71,323),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_122_156_182 : resolved [117,122,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_126_156_182 : resolved [117,126,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_130_143_182 : resolved [117,130,143,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(17,257),(17,257),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_131_156_182 : resolved [117,131,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(43,127),(43,127),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_135_156_182 : resolved [117,135,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_139_156_182 : resolved [117,139,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_143_156_182 : resolved [117,143,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_146_156_182 : resolved [117,146,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_150_156_182 : resolved [117,150,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_154_156_182 : resolved [117,154,156,182] :=
  bySlopes [(1,1),(1,1),(59,509),(59,509),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_159_182 : resolved [117,156,159,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_163_182 : resolved [117,156,163,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_167_182 : resolved [117,156,167,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_171_182 : resolved [117,156,171,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_175_182 : resolved [117,156,175,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_179_182 : resolved [117,156,179,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_184 : resolved [117,156,182,184] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_188 : resolved [117,156,182,188] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_192 : resolved [117,156,182,192] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_197 : resolved [117,156,182,197] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(31,229),(11,149),(31,229),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_201 : resolved [117,156,182,201] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_205 : resolved [117,156,182,205] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_209 : resolved [117,156,182,209] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_213 : resolved [117,156,182,213] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_217 : resolved [117,156,182,217] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_221 : resolved [117,156,182,221] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_225 : resolved [117,156,182,225] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_229 : resolved [117,156,182,229] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_233 : resolved [117,156,182,233] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_238 : resolved [117,156,182,238] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_242 : resolved [117,156,182,242] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_246 : resolved [117,156,182,246] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_250 : resolved [117,156,182,250] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_254 : resolved [117,156,182,254] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_258 : resolved [117,156,182,258] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_262 : resolved [117,156,182,262] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_266 : resolved [117,156,182,266] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_270 : resolved [117,156,182,270] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_126_182_245 : resolved [119,126,182,245] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_154_182_189 : resolved [119,154,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_121_152_180_182 : resolved [121,152,180,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_125_148_182_204 : resolved [125,148,182,204] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(11,149),(29,113),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_127_146_182_216 : resolved [127,146,182,216] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_130_143_182_234 : resolved [130,143,182,234] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_133_140_147_182 : resolved [133,140,147,182] :=
  bySlopes [(1,1),(1,1),(5,437),(5,437),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_134_139_182_258 : resolved [134,139,182,258] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_143_156_182_208 : resolved [143,156,182,208] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
end CyclicSchur.Four.Table

/-! One inverse slope per orientation, in the order given by choices.
Each of the 16 projections would miss a required triangle. -/
namespace CyclicSchur.Four.Table
open Transfer Obstruction
set_option maxHeartbeats 2000000

theorem row_1_39_182_234 : resolved [1,39,182,234] :=
  bySlopes [(101,173),(107,347),(101,173),(107,347),(125,83),(95,23),(125,83),(95,23),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_2_39_182_234 : resolved [2,39,182,234] :=
  bySlopes [(59,509),(79,235),(59,509),(79,235),(83,125),(53,443),(83,125),(53,443),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_18_182_270 : resolved [3,18,182,270] :=
  bySlopes [(37,487),(37,487),(37,487),(37,487),(41,293),(55,139),(41,293),(55,139),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_117_156_182 : resolved [3,117,156,182] :=
  bySlopes [(29,113),(29,113),(31,229),(31,229),(55,139),(55,139),(31,229),(31,229),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_4_39_182_234 : resolved [4,39,182,234] :=
  bySlopes [(31,229),(23,95),(31,229),(23,95),(41,293),(23,95),(41,293),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_5_30_182_268 : resolved [5,30,182,268] :=
  bySlopes [(23,95),(43,127),(23,95),(43,127),(25,415),(37,487),(25,415),(37,487),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_36_182_267 : resolved [6,36,182,267] :=
  bySlopes [(19,115),(37,487),(19,115),(37,487),(23,95),(29,113),(23,95),(29,113),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_91_182_267 : resolved [6,91,182,267] :=
  bySlopes [(19,115),(29,113),(19,115),(29,113),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_182_261_267 : resolved [6,182,261,267] :=
  bySlopes [(107,347),(31,229),(25,415),(29,113),(107,347),(31,229),(25,415),(29,113),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_63_182_266 : resolved [7,63,182,266] :=
  bySlopes [(19,115),(29,113),(19,115),(29,113),(23,95),(25,415),(23,95),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_105_182_266 : resolved [7,105,182,266] :=
  bySlopes [(17,257),(25,415),(17,257),(25,415),(19,115),(25,415),(19,115),(25,415),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_168_175_182 : resolved [7,168,175,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(29,113),(29,113),(25,415),(25,415),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_8_117_156_182 : resolved [8,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(23,95),(23,95),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_78_182_195 : resolved [9,78,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(19,115),(19,115),(19,115),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_182_255_264 : resolved [9,182,255,264] :=
  bySlopes [(71,323),(23,95),(17,257),(19,115),(71,323),(23,95),(17,257),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_10_117_156_182 : resolved [10,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_11_78_182_195 : resolved [11,78,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(19,115),(17,257),(19,115),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_78_182_195 : resolved [12,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_117_156_182 : resolved [12,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_13_78_182_195 : resolved [13,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_13_169_182_234 : resolved [13,169,182,234] :=
  bySlopes [(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_21_182_259 : resolved [14,21,182,259] :=
  bySlopes [(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_84_182_259 : resolved [14,84,182,259] :=
  bySlopes [(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_168_182_196 : resolved [14,168,182,196] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_182_252_259 : resolved [14,182,252,259] :=
  bySlopes [(29,113),(23,95),(29,113),(17,257),(29,113),(23,95),(29,113),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_91_182_258 : resolved [15,91,182,258] :=
  bySlopes [(29,113),(11,149),(29,113),(11,149),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_16_39_182_234 : resolved [16,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_16_166_182_198 : resolved [16,166,182,198] :=
  bySlopes [(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_17_117_156_182 : resolved [17,117,156,182] :=
  bySlopes [(43,127),(43,127),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_91_182_255 : resolved [18,91,182,255] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_164_182_200 : resolved [18,164,182,200] :=
  bySlopes [(137,275),(5,437),(137,275),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_19_114_182_254 : resolved [19,114,182,254] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_20_117_156_182 : resolved [20,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_28_182_245 : resolved [21,28,182,245] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(17,257),(11,149),(17,257),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_56_182_217 : resolved [21,56,182,217] :=
  bySlopes [(17,257),(31,229),(17,257),(31,229),(11,149),(11,149),(11,149),(11,149),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_91_182_252 : resolved [21,91,182,252] :=
  bySlopes [(17,257),(31,229),(17,257),(31,229),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_117_156_182 : resolved [21,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_140_161_182 : resolved [21,140,161,182] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_22_78_182_195 : resolved [22,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(37,487),(5,437),(37,487),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_23_39_182_234 : resolved [23,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_39_182_234 : resolved [24,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_95_178_182 : resolved [24,95,178,182] :=
  bySlopes [(53,443),(53,443),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_182_225_249 : resolved [24,182,225,249] :=
  bySlopes [(19,115),(11,149),(29,113),(11,149),(19,115),(11,149),(29,113),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_25_150_182_248 : resolved [25,150,182,248] :=
  bySlopes [(5,437),(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_27_39_182_234 : resolved [27,39,182,234] :=
  bySlopes [(11,149),(47,395),(11,149),(47,395),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_27_123_150_182 : resolved [27,123,150,182] :=
  bySlopes [(17,257),(17,257),(11,149),(11,149),(31,229),(31,229),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_28_42_182_245 : resolved [28,42,182,245] :=
  bySlopes [(5,437),(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_147_182_231 : resolved [28,147,182,231] :=
  bySlopes [(43,127),(23,95),(43,127),(23,95),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_154_182_231 : resolved [28,154,182,231] :=
  bySlopes [(29,113),(23,95),(29,113),(23,95),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_182_210_245 : resolved [28,182,210,245] :=
  bySlopes [(25,415),(71,323),(5,437),(11,149),(25,415),(71,323),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_29_117_156_182 : resolved [29,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_86_182_187 : resolved [30,86,182,187] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_152_182_212 : resolved [30,152,182,212] :=
  bySlopes [(155,155),(5,437),(155,155),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_31_78_182_195 : resolved [31,78,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(23,95),(5,437),(23,95),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_32_78_182_195 : resolved [32,78,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(23,95),(5,437),(23,95),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_39_182_234 : resolved [33,39,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_120_153_182 : resolved [33,120,153,182] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_34_78_182_195 : resolved [34,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_39_182_234 : resolved [35,39,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_112_147_182 : resolved [35,112,147,182] :=
  bySlopes [(43,127),(43,127),(23,95),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_35_182_210_238 : resolved [35,182,210,238] :=
  bySlopes [(19,115),(25,415),(5,437),(5,437),(19,115),(25,415),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_85_182_188 : resolved [36,85,182,188] :=
  bySlopes [(5,437),(23,95),(5,437),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_146_182_218 : resolved [36,146,182,218] :=
  bySlopes [(23,95),(5,437),(23,95),(5,437),(23,95),(5,437),(23,95),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_37_78_182_195 : resolved [37,78,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_38_78_182_195 : resolved [38,78,182,195] :=
  bySlopes [(5,437),(53,443),(5,437),(53,443),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_40_182_234 : resolved [39,40,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(59,509),(5,437),(59,509),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_44_182_234 : resolved [39,44,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_48_182_234 : resolved [39,48,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_52_182_234 : resolved [39,52,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_56_182_234 : resolved [39,56,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_60_182_234 : resolved [39,60,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_64_182_234 : resolved [39,64,182,234] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(5,437),(29,113),(5,437),(29,113),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_67_182_234 : resolved [39,67,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_71_182_234 : resolved [39,71,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_75_182_234 : resolved [39,75,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_79_182_234 : resolved [39,79,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_83_182_234 : resolved [39,83,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_87_182_234 : resolved [39,87,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_91_182_208 : resolved [39,91,182,208] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_94_182_234 : resolved [39,94,182,234] :=
  bySlopes [(25,415),(37,487),(25,415),(37,487),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_98_182_234 : resolved [39,98,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_102_182_234 : resolved [39,102,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_104_169_182 : resolved [39,104,169,182] :=
  bySlopes [(17,257),(17,257),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_107_182_234 : resolved [39,107,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_111_182_234 : resolved [39,111,182,234] :=
  bySlopes [(17,257),(23,95),(17,257),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_115_182_234 : resolved [39,115,182,234] :=
  bySlopes [(11,149),(79,235),(11,149),(79,235),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_120_182_234 : resolved [39,120,182,234] :=
  bySlopes [(11,149),(47,395),(11,149),(47,395),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_124_182_234 : resolved [39,124,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_128_182_234 : resolved [39,128,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_132_182_234 : resolved [39,132,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_136_182_234 : resolved [39,136,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_140_182_234 : resolved [39,140,182,234] :=
  bySlopes [(11,149),(37,487),(11,149),(37,487),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_144_182_234 : resolved [39,144,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_148_182_234 : resolved [39,148,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_152_182_234 : resolved [39,152,182,234] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_157_182_234 : resolved [39,157,182,234] :=
  bySlopes [(95,23),(5,437),(95,23),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_161_182_234 : resolved [39,161,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_165_182_234 : resolved [39,165,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_169_182_208 : resolved [39,169,182,208] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_172_182_234 : resolved [39,172,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_176_182_234 : resolved [39,176,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_180_182_234 : resolved [39,180,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_185_234 : resolved [39,182,185,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_189_234 : resolved [39,182,189,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_193_234 : resolved [39,182,193,234] :=
  bySlopes [(25,415),(5,437),(59,509),(5,437),(25,415),(5,437),(59,509),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_198_234 : resolved [39,182,198,234] :=
  bySlopes [(17,257),(5,437),(53,443),(5,437),(17,257),(5,437),(53,443),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_202_234 : resolved [39,182,202,234] :=
  bySlopes [(17,257),(23,95),(25,415),(5,437),(17,257),(23,95),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_206_234 : resolved [39,182,206,234] :=
  bySlopes [(17,257),(23,95),(11,149),(5,437),(17,257),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_211_234 : resolved [39,182,211,234] :=
  bySlopes [(17,257),(19,115),(11,149),(5,437),(17,257),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_215_234 : resolved [39,182,215,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_219_234 : resolved [39,182,219,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_223_234 : resolved [39,182,223,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_227_234 : resolved [39,182,227,234] :=
  bySlopes [(11,149),(23,95),(11,149),(5,437),(11,149),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_231_234 : resolved [39,182,231,234] :=
  bySlopes [(11,149),(37,487),(11,149),(5,437),(11,149),(37,487),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_236 : resolved [39,182,234,236] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_240 : resolved [39,182,234,240] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_244 : resolved [39,182,234,244] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_248 : resolved [39,182,234,248] :=
  bySlopes [(25,415),(17,257),(5,437),(5,437),(25,415),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_252 : resolved [39,182,234,252] :=
  bySlopes [(25,415),(17,257),(5,437),(5,437),(25,415),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_256 : resolved [39,182,234,256] :=
  bySlopes [(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_261 : resolved [39,182,234,261] :=
  bySlopes [(53,443),(11,149),(5,437),(5,437),(53,443),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_265 : resolved [39,182,234,265] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_269 : resolved [39,182,234,269] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_40_78_182_195 : resolved [40,78,182,195] :=
  bySlopes [(5,437),(59,509),(5,437),(59,509),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_41_78_182_195 : resolved [41,78,182,195] :=
  bySlopes [(5,437),(31,229),(5,437),(31,229),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_63_182_231 : resolved [42,63,182,231] :=
  bySlopes [(23,95),(5,437),(23,95),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_98_175_182 : resolved [42,98,175,182] :=
  bySlopes [(29,113),(29,113),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_133_140_182 : resolved [42,133,140,182] :=
  bySlopes [(5,437),(5,437),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_182_231_252 : resolved [42,182,231,252] :=
  bySlopes [(23,95),(17,257),(5,437),(5,437),(23,95),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_44_78_182_195 : resolved [44,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_45_78_182_195 : resolved [45,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_45_182_183_228 : resolved [45,182,183,228] :=
  bySlopes [(71,323),(5,437),(89,227),(5,437),(71,323),(5,437),(89,227),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_46_136_182_228 : resolved [46,136,182,228] :=
  bySlopes [(73,187),(55,139),(73,187),(55,139),(89,227),(5,437),(89,227),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_47_182_226_264 : resolved [47,182,226,264] :=
  bySlopes [(43,127),(55,139),(5,437),(5,437),(43,127),(55,139),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_99_174_182 : resolved [48,99,174,182] :=
  bySlopes [(29,113),(29,113),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_182_225_258 : resolved [48,182,225,258] :=
  bySlopes [(31,229),(25,415),(5,437),(5,437),(31,229),(25,415),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_105_182_224 : resolved [49,105,182,224] :=
  bySlopes [(19,115),(29,113),(19,115),(29,113),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_182_189_238 : resolved [49,182,189,238] :=
  bySlopes [(31,229),(5,437),(5,437),(5,437),(31,229),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_50_78_182_195 : resolved [50,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_51_78_182_195 : resolved [51,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_51_171_182_222 : resolved [51,171,182,222] :=
  bySlopes [(23,95),(5,437),(23,95),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_78_182_221 : resolved [52,78,182,221] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(29,113),(5,437),(29,113),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_169_182_234 : resolved [52,169,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_53_78_182_195 : resolved [53,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_82_182_191 : resolved [54,82,182,191] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_128_182_236 : resolved [54,128,182,236] :=
  bySlopes [(5,437),(23,95),(5,437),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_55_117_156_182 : resolved [55,117,156,182] :=
  bySlopes [(43,127),(43,127),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_84_182_217 : resolved [56,84,182,217] :=
  bySlopes [(17,257),(23,95),(17,257),(23,95),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_126_182_238 : resolved [56,126,182,238] :=
  bySlopes [(5,437),(23,95),(5,437),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_182_217_231 : resolved [56,182,217,231] :=
  bySlopes [(37,487),(17,257),(23,95),(5,437),(37,487),(17,257),(23,95),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_57_117_156_182 : resolved [57,117,156,182] :=
  bySlopes [(43,127),(43,127),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_58_117_156_182 : resolved [58,117,156,182] :=
  bySlopes [(41,293),(41,293),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_59_117_156_182 : resolved [59,117,156,182] :=
  bySlopes [(41,293),(41,293),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_91_182_213 : resolved [60,91,182,213] :=
  bySlopes [(53,443),(53,443),(53,443),(53,443),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_153_182_213 : resolved [60,153,182,213] :=
  bySlopes [(47,395),(5,437),(47,395),(5,437),(43,127),(5,437),(43,127),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_61_180_182_212 : resolved [61,180,182,212] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_62_174_182_211 : resolved [62,174,182,211] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_77_182_196 : resolved [63,77,182,196] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_98_175_182 : resolved [63,98,175,182] :=
  bySlopes [(29,113),(29,113),(31,229),(31,229),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_133_140_182 : resolved [63,133,140,182] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_182_189_224 : resolved [63,182,189,224] :=
  bySlopes [(31,229),(5,437),(11,149),(5,437),(31,229),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_64_78_182_195 : resolved [64,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_65_78_182_195 : resolved [65,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_80_182_193 : resolved [66,80,182,193] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_117_156_182 : resolved [66,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_67_117_156_182 : resolved [67,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_68_117_156_182 : resolved [68,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_69_102_171_182 : resolved [69,102,171,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_78_182_195 : resolved [70,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_105_182_231 : resolved [70,105,182,231] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_126_182_203 : resolved [70,126,182,203] :=
  bySlopes [(29,113),(11,149),(29,113),(11,149),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_182_203_231 : resolved [70,182,203,231] :=
  bySlopes [(17,257),(25,415),(11,149),(5,437),(17,257),(25,415),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_71_120_182_202 : resolved [71,120,182,202] :=
  bySlopes [(25,415),(11,149),(25,415),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_103_170_182 : resolved [72,103,170,182] :=
  bySlopes [(17,257),(17,257),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_129_182_201 : resolved [72,129,182,201] :=
  bySlopes [(29,113),(5,437),(29,113),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_74_78_182_195 : resolved [74,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_75_78_182_195 : resolved [75,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_75_117_156_182 : resolved [75,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_76_106_182_258 : resolved [76,106,182,258] :=
  bySlopes [(37,487),(17,257),(37,487),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_117_156_182 : resolved [77,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_182_196_252 : resolved [77,182,196,252] :=
  bySlopes [(5,437),(5,437),(17,257),(11,149),(5,437),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_81_182_195 : resolved [78,81,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_85_182_195 : resolved [78,85,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_89_182_195 : resolved [78,89,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_91_182_260 : resolved [78,91,182,260] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_95_182_195 : resolved [78,95,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_99_182_195 : resolved [78,99,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_103_182_195 : resolved [78,103,182,195] :=
  bySlopes [(19,115),(67,163),(19,115),(67,163),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_107_182_195 : resolved [78,107,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_111_182_195 : resolved [78,111,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_115_182_195 : resolved [78,115,182,195] :=
  bySlopes [(61,367),(11,149),(61,367),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_120_182_195 : resolved [78,120,182,195] :=
  bySlopes [(47,395),(11,149),(47,395),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_124_182_195 : resolved [78,124,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_128_182_195 : resolved [78,128,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_132_182_195 : resolved [78,132,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_136_182_195 : resolved [78,136,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_140_182_195 : resolved [78,140,182,195] :=
  bySlopes [(37,487),(17,257),(37,487),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_144_182_195 : resolved [78,144,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_148_182_195 : resolved [78,148,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_152_182_195 : resolved [78,152,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_157_182_195 : resolved [78,157,182,195] :=
  bySlopes [(5,437),(53,443),(5,437),(53,443),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_161_182_195 : resolved [78,161,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_165_182_195 : resolved [78,165,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_169_182_195 : resolved [78,169,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_173_182_195 : resolved [78,173,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_177_182_195 : resolved [78,177,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_181_182_195 : resolved [78,181,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_186_195 : resolved [78,182,186,195] :=
  bySlopes [(5,437),(25,415),(5,437),(11,149),(5,437),(25,415),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_190_195 : resolved [78,182,190,195] :=
  bySlopes [(5,437),(25,415),(19,115),(11,149),(5,437),(25,415),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_194_195 : resolved [78,182,194,195] :=
  bySlopes [(5,437),(137,275),(47,395),(11,149),(5,437),(137,275),(47,395),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_199 : resolved [78,182,195,199] :=
  bySlopes [(5,437),(23,95),(17,257),(11,149),(5,437),(23,95),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_203 : resolved [78,182,195,203] :=
  bySlopes [(23,95),(23,95),(17,257),(11,149),(23,95),(23,95),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_207 : resolved [78,182,195,207] :=
  bySlopes [(47,395),(19,115),(11,149),(11,149),(47,395),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_212 : resolved [78,182,195,212] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_216 : resolved [78,182,195,216] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_220 : resolved [78,182,195,220] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_224 : resolved [78,182,195,224] :=
  bySlopes [(19,115),(23,95),(11,149),(11,149),(19,115),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_228 : resolved [78,182,195,228] :=
  bySlopes [(23,95),(5,437),(11,149),(11,149),(23,95),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_232 : resolved [78,182,195,232] :=
  bySlopes [(79,235),(5,437),(11,149),(11,149),(79,235),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_237 : resolved [78,182,195,237] :=
  bySlopes [(47,395),(5,437),(11,149),(11,149),(47,395),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_241 : resolved [78,182,195,241] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_245 : resolved [78,182,195,245] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_249 : resolved [78,182,195,249] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_253 : resolved [78,182,195,253] :=
  bySlopes [(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_257 : resolved [78,182,195,257] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_261 : resolved [78,182,195,261] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_265 : resolved [78,182,195,265] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_269 : resolved [78,182,195,269] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_208_260 : resolved [78,182,208,260] :=
  bySlopes [(11,149),(17,257),(11,149),(11,149),(11,149),(17,257),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_81_91_182_192 : resolved [81,91,182,192] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_82_100_182_264 : resolved [82,100,182,264] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_98_175_182 : resolved [84,98,175,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_117_156_182 : resolved [84,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_86_117_156_182 : resolved [86,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_87_117_156_182 : resolved [87,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_90_91_182_183 : resolved [90,91,182,183] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(71,323),(71,323),(71,323),(71,323),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_90_117_156_182 : resolved [90,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(47,395),(47,395),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_102_171_182 : resolved [91,102,171,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_111_162_182 : resolved [91,111,162,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_120_153_182 : resolved [91,120,153,182] :=
  bySlopes [(1,1),(1,1),(19,115),(19,115),(31,229),(31,229),(31,229),(31,229),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_130_182_195 : resolved [91,130,182,195] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(5,437),(19,115),(5,437),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_156_182_195 : resolved [91,156,182,195] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(5,437),(19,115),(5,437),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_93_117_156_182 : resolved [93,117,156,182] :=
  bySlopes [(1,1),(1,1),(31,229),(31,229),(37,487),(37,487),(31,229),(31,229),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_96_117_156_182 : resolved [96,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_117_156_182 : resolved [98,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_147_182_245 : resolved [98,147,182,245] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_101_117_156_182 : resolved [101,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_117_130_182 : resolved [104,117,130,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_117_182_260 : resolved [104,117,182,260] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(19,115),(29,113),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_112_161_182 : resolved [105,112,161,182] :=
  bySlopes [(1,1),(1,1),(71,323),(71,323),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_140_182_224 : resolved [105,140,182,224] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_106_117_156_182 : resolved [106,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_109_117_156_182 : resolved [109,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(23,95),(23,95),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_111_120_162_182 : resolved [111,120,162,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_112_161_182_189 : resolved [112,161,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(31,229),(17,257),(31,229),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_113_132_160_182 : resolved [113,132,160,182] :=
  bySlopes [(1,1),(1,1),(31,229),(31,229),(11,149),(11,149),(17,257),(17,257),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_115_144_158_182 : resolved [115,144,158,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_119_156_182 : resolved [117,119,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_123_156_182 : resolved [117,123,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_127_156_182 : resolved [117,127,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_130_156_182 : resolved [117,130,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_132_156_182 : resolved [117,132,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(43,127),(43,127),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_136_156_182 : resolved [117,136,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_140_156_182 : resolved [117,140,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_143_182_260 : resolved [117,143,182,260] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_147_156_182 : resolved [117,147,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_151_156_182 : resolved [117,151,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_155_156_182 : resolved [117,155,156,182] :=
  bySlopes [(1,1),(1,1),(101,173),(101,173),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_160_182 : resolved [117,156,160,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_164_182 : resolved [117,156,164,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_168_182 : resolved [117,156,168,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_172_182 : resolved [117,156,172,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_176_182 : resolved [117,156,176,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_180_182 : resolved [117,156,180,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_185 : resolved [117,156,182,185] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_189 : resolved [117,156,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_193 : resolved [117,156,182,193] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_198 : resolved [117,156,182,198] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_202 : resolved [117,156,182,202] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_206 : resolved [117,156,182,206] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_210 : resolved [117,156,182,210] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_214 : resolved [117,156,182,214] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_218 : resolved [117,156,182,218] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_222 : resolved [117,156,182,222] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_226 : resolved [117,156,182,226] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_230 : resolved [117,156,182,230] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_235 : resolved [117,156,182,235] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_239 : resolved [117,156,182,239] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_243 : resolved [117,156,182,243] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_247 : resolved [117,156,182,247] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_251 : resolved [117,156,182,251] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_255 : resolved [117,156,182,255] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_259 : resolved [117,156,182,259] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_263 : resolved [117,156,182,263] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_267 : resolved [117,156,182,267] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_271 : resolved [117,156,182,271] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_147_154_182 : resolved [119,147,154,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(17,257),(17,257),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_154_182_210 : resolved [119,154,182,210] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_122_151_182_186 : resolved [122,151,182,186] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_126_147_182_189 : resolved [126,147,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_128_145_182_222 : resolved [128,145,182,222] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_130_156_182_234 : resolved [130,156,182,234] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(19,115),(11,149),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_133_140_182_189 : resolved [133,140,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_135_138_182_264 : resolved [135,138,182,264] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(19,115),(17,257),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_143_156_182_221 : resolved [143,156,182,221] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(5,437),(29,113),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
end CyclicSchur.Four.Table

/-! One inverse slope per orientation, in the order given by choices.
Each of the 16 projections would miss a required triangle. -/
namespace CyclicSchur.Four.Table
open Transfer Obstruction
set_option maxHeartbeats 2000000

theorem row_1_78_182_195 : resolved [1,78,182,195] :=
  bySlopes [(107,347),(137,275),(107,347),(137,275),(97,349),(89,227),(97,349),(89,227),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_2_78_182_195 : resolved [2,78,182,195] :=
  bySlopes [(79,235),(67,163),(79,235),(67,163),(55,139),(47,395),(55,139),(47,395),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_39_182_234 : resolved [3,39,182,234] :=
  bySlopes [(31,229),(37,487),(31,229),(37,487),(41,293),(37,487),(41,293),(37,487),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_135_138_182 : resolved [3,135,138,182] :=
  bySlopes [(29,113),(29,113),(29,113),(29,113),(61,367),(61,367),(31,229),(31,229),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1)] (by decide +kernel)
theorem row_4_78_182_195 : resolved [4,78,182,195] :=
  bySlopes [(23,95),(53,443),(23,95),(53,443),(41,293),(41,293),(41,293),(41,293),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_5_39_182_234 : resolved [5,39,182,234] :=
  bySlopes [(17,257),(23,95),(17,257),(23,95),(41,293),(23,95),(41,293),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_39_182_234 : resolved [6,39,182,234] :=
  bySlopes [(17,257),(23,95),(17,257),(23,95),(29,113),(23,95),(29,113),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_92_181_182 : resolved [6,92,181,182] :=
  bySlopes [(19,115),(19,115),(19,115),(19,115),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_21_182_266 : resolved [7,21,182,266] :=
  bySlopes [(17,257),(37,487),(17,257),(37,487),(17,257),(25,415),(17,257),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_78_182_195 : resolved [7,78,182,195] :=
  bySlopes [(23,95),(25,415),(23,95),(25,415),(29,113),(19,115),(29,113),(19,115),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_117_156_182 : resolved [7,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(23,95),(23,95),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_8_39_182_234 : resolved [8,39,182,234] :=
  bySlopes [(17,257),(23,95),(17,257),(23,95),(25,415),(11,149),(25,415),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_8_174_182_190 : resolved [8,174,182,190] :=
  bySlopes [(79,235),(11,149),(79,235),(11,149),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_91_182_264 : resolved [9,91,182,264] :=
  bySlopes [(19,115),(73,187),(19,115),(73,187),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_10_39_182_234 : resolved [10,39,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(11,149),(17,257),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_10_172_182_192 : resolved [10,172,182,192] :=
  bySlopes [(101,173),(11,149),(101,173),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_11_117_156_182 : resolved [11,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_89_182_184 : resolved [12,89,182,184] :=
  bySlopes [(17,257),(53,443),(17,257),(53,443),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_170_182_194 : resolved [12,170,182,194] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_13_78_182_260 : resolved [13,78,182,260] :=
  bySlopes [(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(11,149),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_21_35_182 : resolved [14,21,35,182] :=
  bySlopes [(71,323),(71,323),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_14_39_182_234 : resolved [14,39,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(11,149),(17,257),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_117_156_182 : resolved [14,117,156,182] :=
  bySlopes [(55,139),(55,139),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_168_182_259 : resolved [14,168,182,259] :=
  bySlopes [(11,149),(25,415),(11,149),(25,415),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_39_182_234 : resolved [15,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_117_156_182 : resolved [15,117,156,182] :=
  bySlopes [(43,127),(43,127),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_16_78_182_195 : resolved [16,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_17_39_182_234 : resolved [17,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_39_182_234 : resolved [18,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_94_179_182 : resolved [18,94,179,182] :=
  bySlopes [(19,115),(19,115),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_182_237_255 : resolved [18,182,237,255] :=
  bySlopes [(5,437),(5,437),(41,293),(11,149),(5,437),(5,437),(41,293),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_19_117_156_182 : resolved [19,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_20_120_182_253 : resolved [20,120,182,253] :=
  bySlopes [(47,395),(11,149),(47,395),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_35_182_238 : resolved [21,35,182,238] :=
  bySlopes [(5,437),(37,487),(5,437),(37,487),(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_63_182_196 : resolved [21,63,182,196] :=
  bySlopes [(37,487),(5,437),(37,487),(5,437),(19,115),(5,437),(19,115),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_98_175_182 : resolved [21,98,175,182] :=
  bySlopes [(43,127),(43,127),(19,115),(19,115),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_119_154_182 : resolved [21,119,154,182] :=
  bySlopes [(17,257),(17,257),(11,149),(11,149),(17,257),(17,257),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_182_189_238 : resolved [21,182,189,238] :=
  bySlopes [(11,149),(19,115),(5,437),(11,149),(11,149),(19,115),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_22_117_156_182 : resolved [22,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_23_78_182_195 : resolved [23,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(37,487),(5,437),(37,487),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_78_182_195 : resolved [24,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(37,487),(5,437),(37,487),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_117_156_182 : resolved [24,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(37,487),(37,487),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_25_39_182_234 : resolved [25,39,182,234] :=
  bySlopes [(11,149),(37,487),(11,149),(37,487),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_26_39_91_182 : resolved [26,39,91,182] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_27_78_182_195 : resolved [27,78,182,195] :=
  bySlopes [(47,395),(11,149),(47,395),(11,149),(29,113),(5,437),(29,113),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_27_162_182_246 : resolved [27,162,182,246] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_77_105_182 : resolved [28,77,105,182] :=
  bySlopes [(23,95),(23,95),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(17,257),(17,257),(11,149),(11,149),(17,257),(17,257),(1,1),(1,1)] (by decide +kernel)
theorem row_28_147_182_245 : resolved [28,147,182,245] :=
  bySlopes [(5,437),(23,95),(5,437),(23,95),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_168_182_245 : resolved [28,168,182,245] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_182_231_245 : resolved [28,182,231,245] :=
  bySlopes [(25,415),(11,149),(23,95),(11,149),(25,415),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_29_174_182_244 : resolved [29,174,182,244] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_91_182_243 : resolved [30,91,182,243] :=
  bySlopes [(61,367),(31,229),(61,367),(31,229),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_180_182_243 : resolved [30,180,182,243] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_31_117_156_182 : resolved [31,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_32_117_156_182 : resolved [32,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_78_182_195 : resolved [33,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_182_198_240 : resolved [33,182,198,240] :=
  bySlopes [(29,113),(5,437),(5,437),(5,437),(29,113),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_34_117_156_182 : resolved [34,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_78_182_195 : resolved [35,78,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_117_156_182 : resolved [35,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_182_231_238 : resolved [35,182,231,238] :=
  bySlopes [(11,149),(25,415),(5,437),(5,437),(11,149),(25,415),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_91_182_237 : resolved [36,91,182,237] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_182_201_237 : resolved [36,182,201,237] :=
  bySlopes [(43,127),(5,437),(5,437),(5,437),(43,127),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_37_117_156_182 : resolved [37,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_38_117_156_182 : resolved [38,117,156,182] :=
  bySlopes [(55,139),(55,139),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_41_182_234 : resolved [39,41,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_45_182_234 : resolved [39,45,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_49_182_234 : resolved [39,49,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_53_182_234 : resolved [39,53,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_57_182_234 : resolved [39,57,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_61_182_234 : resolved [39,61,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_65_182_208 : resolved [39,65,182,208] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(19,115),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_68_182_234 : resolved [39,68,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_72_182_234 : resolved [39,72,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_76_182_234 : resolved [39,76,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_80_182_234 : resolved [39,80,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_84_182_234 : resolved [39,84,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_88_182_234 : resolved [39,88,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_91_182_234 : resolved [39,91,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_95_182_234 : resolved [39,95,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_99_182_234 : resolved [39,99,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_103_182_234 : resolved [39,103,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(31,229),(5,437),(31,229),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_104_182_234 : resolved [39,104,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_108_182_234 : resolved [39,108,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_112_182_234 : resolved [39,112,182,234] :=
  bySlopes [(17,257),(37,487),(17,257),(37,487),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_116_182_234 : resolved [39,116,182,234] :=
  bySlopes [(11,149),(131,521),(11,149),(131,521),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_121_182_234 : resolved [39,121,182,234] :=
  bySlopes [(11,149),(37,487),(11,149),(37,487),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_125_182_234 : resolved [39,125,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_129_182_234 : resolved [39,129,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_133_182_234 : resolved [39,133,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_137_182_234 : resolved [39,137,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_141_182_234 : resolved [39,141,182,234] :=
  bySlopes [(11,149),(37,487),(11,149),(37,487),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_145_182_234 : resolved [39,145,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_149_182_234 : resolved [39,149,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_153_182_234 : resolved [39,153,182,234] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_158_182_234 : resolved [39,158,182,234] :=
  bySlopes [(53,443),(5,437),(53,443),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_162_182_234 : resolved [39,162,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_166_182_234 : resolved [39,166,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_169_182_234 : resolved [39,169,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_173_182_234 : resolved [39,173,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_177_182_234 : resolved [39,177,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_181_182_234 : resolved [39,181,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_186_234 : resolved [39,182,186,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_190_234 : resolved [39,182,190,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_194_234 : resolved [39,182,194,234] :=
  bySlopes [(53,443),(5,437),(101,173),(5,437),(53,443),(5,437),(101,173),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_199_234 : resolved [39,182,199,234] :=
  bySlopes [(17,257),(5,437),(25,415),(5,437),(17,257),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_203_234 : resolved [39,182,203,234] :=
  bySlopes [(17,257),(23,95),(11,149),(5,437),(17,257),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_207_234 : resolved [39,182,207,234] :=
  bySlopes [(17,257),(47,395),(11,149),(5,437),(17,257),(47,395),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_212_234 : resolved [39,182,212,234] :=
  bySlopes [(17,257),(19,115),(11,149),(5,437),(17,257),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_216_234 : resolved [39,182,216,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_220_234 : resolved [39,182,220,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_224_234 : resolved [39,182,224,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_228_234 : resolved [39,182,228,234] :=
  bySlopes [(11,149),(23,95),(11,149),(5,437),(11,149),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_232_234 : resolved [39,182,232,234] :=
  bySlopes [(11,149),(79,235),(11,149),(5,437),(11,149),(79,235),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_237 : resolved [39,182,234,237] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_241 : resolved [39,182,234,241] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_245 : resolved [39,182,234,245] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_249 : resolved [39,182,234,249] :=
  bySlopes [(25,415),(17,257),(5,437),(5,437),(25,415),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_253 : resolved [39,182,234,253] :=
  bySlopes [(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_257 : resolved [39,182,234,257] :=
  bySlopes [(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_262 : resolved [39,182,234,262] :=
  bySlopes [(17,257),(11,149),(5,437),(5,437),(17,257),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_266 : resolved [39,182,234,266] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_270 : resolved [39,182,234,270] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_40_117_156_182 : resolved [40,117,156,182] :=
  bySlopes [(43,127),(43,127),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_41_117_156_182 : resolved [41,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_78_182_195 : resolved [42,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_105_182_231 : resolved [42,105,182,231] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_140_182_224 : resolved [42,140,182,224] :=
  bySlopes [(11,149),(11,149),(11,149),(11,149),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_43_78_182_195 : resolved [43,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_44_117_156_182 : resolved [44,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_45_91_182_228 : resolved [45,91,182,228] :=
  bySlopes [(71,323),(53,443),(71,323),(53,443),(89,227),(5,437),(89,227),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_45_182_228_270 : resolved [45,182,228,270] :=
  bySlopes [(131,521),(113,29),(5,437),(5,437),(131,521),(113,29),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_46_182_227_270 : resolved [46,182,227,270] :=
  bySlopes [(127,43),(121,361),(5,437),(5,437),(127,43),(121,361),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_78_182_195 : resolved [48,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_117_156_182 : resolved [48,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_63_182_224 : resolved [49,63,182,224] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(19,115),(5,437),(19,115),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_117_156_182 : resolved [49,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_182_210_224 : resolved [49,182,210,224] :=
  bySlopes [(19,115),(17,257),(19,115),(5,437),(19,115),(17,257),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_50_117_156_182 : resolved [50,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_51_91_182_222 : resolved [51,91,182,222] :=
  bySlopes [(25,415),(41,293),(25,415),(41,293),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_51_182_222_240 : resolved [51,182,222,240] :=
  bySlopes [(19,115),(19,115),(5,437),(5,437),(19,115),(19,115),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_91_182_195 : resolved [52,91,182,195] :=
  bySlopes [(5,437),(29,113),(5,437),(29,113),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_182_195_221 : resolved [52,182,195,221] :=
  bySlopes [(19,115),(19,115),(29,113),(5,437),(19,115),(19,115),(29,113),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_53_117_156_182 : resolved [53,117,156,182] :=
  bySlopes [(43,127),(43,127),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_91_182_219 : resolved [54,91,182,219] :=
  bySlopes [(17,257),(37,487),(17,257),(37,487),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_165_182_219 : resolved [54,165,182,219] :=
  bySlopes [(59,509),(5,437),(59,509),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_55_182_216_218 : resolved [55,182,216,218] :=
  bySlopes [(17,257),(83,125),(23,95),(5,437),(17,257),(83,125),(23,95),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_105_182_217 : resolved [56,105,182,217] :=
  bySlopes [(71,323),(23,95),(71,323),(23,95),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_133_182_189 : resolved [56,133,182,189] :=
  bySlopes [(71,323),(5,437),(71,323),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_57_78_182_195 : resolved [57,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_57_159_182_216 : resolved [57,159,182,216] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(41,293),(5,437),(41,293),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_58_124_182_240 : resolved [58,124,182,240] :=
  bySlopes [(83,125),(11,149),(83,125),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_59_182_192_214 : resolved [59,182,192,214] :=
  bySlopes [(25,415),(41,293),(11,149),(5,437),(25,415),(41,293),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_101_172_182 : resolved [60,101,172,182] :=
  bySlopes [(23,95),(23,95),(41,293),(41,293),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_182_186_213 : resolved [60,182,186,213] :=
  bySlopes [(25,415),(5,437),(11,149),(5,437),(25,415),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_62_78_182_195 : resolved [62,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_70_112_182 : resolved [63,70,112,182] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_78_182_195 : resolved [63,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_98_182_266 : resolved [63,98,182,266] :=
  bySlopes [(19,115),(31,229),(19,115),(31,229),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_140_182_189 : resolved [63,140,182,189] :=
  bySlopes [(71,323),(5,437),(71,323),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_182_210_231 : resolved [63,182,210,231] :=
  bySlopes [(11,149),(11,149),(23,95),(5,437),(11,149),(11,149),(23,95),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_64_117_156_182 : resolved [64,117,156,182] :=
  bySlopes [(29,113),(29,113),(31,229),(31,229),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_65_117_156_182 : resolved [65,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_91_182_207 : resolved [66,91,182,207] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_141_182_207 : resolved [66,141,182,207] :=
  bySlopes [(73,187),(5,437),(73,187),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_67_144_182_206 : resolved [67,144,182,206] :=
  bySlopes [(43,127),(5,437),(43,127),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_68_138_182_205 : resolved [68,138,182,205] :=
  bySlopes [(155,155),(5,437),(155,155),(5,437),(59,509),(5,437),(59,509),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_69_117_156_182 : resolved [69,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_105_112_182 : resolved [70,105,112,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_112_182_189 : resolved [70,112,182,189] :=
  bySlopes [(37,487),(11,149),(37,487),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_147_182_217 : resolved [70,147,182,217] :=
  bySlopes [(29,113),(5,437),(29,113),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_182_203_252 : resolved [70,182,203,252] :=
  bySlopes [(25,415),(17,257),(5,437),(5,437),(25,415),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_78_182_195 : resolved [72,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_110_182_254 : resolved [72,110,182,254] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_73_78_182_195 : resolved [73,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_74_102_182_199 : resolved [74,102,182,199] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_75_91_182_198 : resolved [75,91,182,198] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_75_123_182_198 : resolved [75,123,182,198] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_76_117_156_182 : resolved [76,117,156,182] :=
  bySlopes [(41,293),(41,293),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_147_182_196 : resolved [77,147,182,196] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_182_210_259 : resolved [77,182,210,259] :=
  bySlopes [(11,149),(17,257),(11,149),(11,149),(11,149),(17,257),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_82_182_195 : resolved [78,82,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_86_182_195 : resolved [78,86,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_90_182_195 : resolved [78,90,182,195] :=
  bySlopes [(5,437),(59,509),(5,437),(59,509),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_92_182_195 : resolved [78,92,182,195] :=
  bySlopes [(5,437),(67,163),(5,437),(67,163),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_96_182_195 : resolved [78,96,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_100_182_195 : resolved [78,100,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_104_182_234 : resolved [78,104,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_108_182_195 : resolved [78,108,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_112_182_195 : resolved [78,112,182,195] :=
  bySlopes [(37,487),(11,149),(37,487),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_116_182_195 : resolved [78,116,182,195] :=
  bySlopes [(131,521),(11,149),(131,521),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_121_182_195 : resolved [78,121,182,195] :=
  bySlopes [(37,487),(11,149),(37,487),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_125_182_195 : resolved [78,125,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_129_182_195 : resolved [78,129,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_133_182_195 : resolved [78,133,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_137_182_195 : resolved [78,137,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_141_182_195 : resolved [78,141,182,195] :=
  bySlopes [(37,487),(17,257),(37,487),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_145_182_195 : resolved [78,145,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_149_182_195 : resolved [78,149,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_153_182_195 : resolved [78,153,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_158_182_195 : resolved [78,158,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_162_182_195 : resolved [78,162,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_166_182_195 : resolved [78,166,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_170_182_195 : resolved [78,170,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_174_182_195 : resolved [78,174,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_178_182_195 : resolved [78,178,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_183_195 : resolved [78,182,183,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_187_195 : resolved [78,182,187,195] :=
  bySlopes [(5,437),(25,415),(19,115),(11,149),(5,437),(25,415),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_191_195 : resolved [78,182,191,195] :=
  bySlopes [(5,437),(53,443),(19,115),(11,149),(5,437),(53,443),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_196 : resolved [78,182,195,196] :=
  bySlopes [(5,437),(79,235),(59,509),(11,149),(5,437),(79,235),(59,509),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_200 : resolved [78,182,195,200] :=
  bySlopes [(5,437),(23,95),(17,257),(11,149),(5,437),(23,95),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_204 : resolved [78,182,195,204] :=
  bySlopes [(23,95),(19,115),(17,257),(11,149),(23,95),(19,115),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_209 : resolved [78,182,195,209] :=
  bySlopes [(37,487),(19,115),(11,149),(11,149),(37,487),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_213 : resolved [78,182,195,213] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_217 : resolved [78,182,195,217] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_221 : resolved [78,182,195,221] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_225 : resolved [78,182,195,225] :=
  bySlopes [(19,115),(23,95),(11,149),(11,149),(19,115),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_229 : resolved [78,182,195,229] :=
  bySlopes [(23,95),(5,437),(11,149),(11,149),(23,95),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_233 : resolved [78,182,195,233] :=
  bySlopes [(107,347),(5,437),(11,149),(11,149),(107,347),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_238 : resolved [78,182,195,238] :=
  bySlopes [(47,395),(5,437),(11,149),(11,149),(47,395),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_242 : resolved [78,182,195,242] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_246 : resolved [78,182,195,246] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_250 : resolved [78,182,195,250] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_254 : resolved [78,182,195,254] :=
  bySlopes [(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_258 : resolved [78,182,195,258] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_262 : resolved [78,182,195,262] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_266 : resolved [78,182,195,266] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_270 : resolved [78,182,195,270] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_79_117_156_182 : resolved [79,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_81_96_177_182 : resolved [81,96,177,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_82_117_156_182 : resolved [82,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_98_182_266 : resolved [84,98,182,266] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_147_182_189 : resolved [84,147,182,189] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_87_91_182_186 : resolved [87,91,182,186] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(23,95),(23,95),(23,95),(23,95),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_88_94_182_270 : resolved [88,94,182,270] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(29,113),(29,113),(29,113),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_90_92_182_272 : resolved [90,92,182,272] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(71,323),(71,323),(71,323),(71,323),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_93_180_182 : resolved [91,93,180,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(37,487),(37,487),(83,125),(83,125),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_104_117_182 : resolved [91,104,117,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_114_159_182 : resolved [91,114,159,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(193,331),(193,331),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_123_150_182 : resolved [91,123,150,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(23,95),(23,95),(23,95),(23,95),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_130_182_234 : resolved [91,130,182,234] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_156_182_208 : resolved [91,156,182,208] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_94_117_156_182 : resolved [94,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(37,487),(37,487),(25,415),(25,415),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_97_117_156_182 : resolved [97,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_126_175_182 : resolved [98,126,175,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(29,113),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_147_182_266 : resolved [98,147,182,266] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_102_108_165_182 : resolved [102,108,165,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_117_156_182 : resolved [104,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_130_182_234 : resolved [104,130,182,234] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(19,115),(29,113),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_112_182_231 : resolved [105,112,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(19,115),(17,257),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_147_168_182 : resolved [105,147,168,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_107_117_156_182 : resolved [107,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_110_114_163_182 : resolved [110,114,163,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_112_117_156_182 : resolved [112,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(37,487),(37,487),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_112_161_182_231 : resolved [112,161,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_114_117_156_182 : resolved [114,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_116_117_156_182 : resolved [116,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(55,139),(55,139),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_120_156_182 : resolved [117,120,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_124_156_182 : resolved [117,124,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_128_156_182 : resolved [117,128,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_130_182_195 : resolved [117,130,182,195] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(11,149),(29,113),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_133_156_182 : resolved [117,133,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(43,127),(43,127),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_137_156_182 : resolved [117,137,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_141_156_182 : resolved [117,141,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_144_156_182 : resolved [117,144,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_148_156_182 : resolved [117,148,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_152_156_182 : resolved [117,152,156,182] :=
  bySlopes [(1,1),(1,1),(31,229),(31,229),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_157_182 : resolved [117,156,157,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_161_182 : resolved [117,156,161,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_165_182 : resolved [117,156,165,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_169_182 : resolved [117,156,169,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_173_182 : resolved [117,156,173,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_177_182 : resolved [117,156,177,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_181_182 : resolved [117,156,181,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_186 : resolved [117,156,182,186] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_190 : resolved [117,156,182,190] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_194 : resolved [117,156,182,194] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(53,443),(11,149),(53,443),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_199 : resolved [117,156,182,199] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_203 : resolved [117,156,182,203] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_207 : resolved [117,156,182,207] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_211 : resolved [117,156,182,211] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_215 : resolved [117,156,182,215] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_219 : resolved [117,156,182,219] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_223 : resolved [117,156,182,223] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_227 : resolved [117,156,182,227] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_231 : resolved [117,156,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_236 : resolved [117,156,182,236] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_240 : resolved [117,156,182,240] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_244 : resolved [117,156,182,244] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_248 : resolved [117,156,182,248] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_252 : resolved [117,156,182,252] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_256 : resolved [117,156,182,256] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_260 : resolved [117,156,182,260] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_264 : resolved [117,156,182,264] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_268 : resolved [117,156,182,268] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_272 : resolved [117,156,182,272] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_147_182_266 : resolved [119,147,182,266] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_154_182_231 : resolved [119,154,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_123_150_182_192 : resolved [123,150,182,192] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_126_147_182_210 : resolved [126,147,182,210] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_129_144_182_228 : resolved [129,144,182,228] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_131_142_182_240 : resolved [131,142,182,240] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_133_140_182_210 : resolved [133,140,182,210] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_136_137_182_270 : resolved [136,137,182,270] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(53,443),(55,139),(53,443),(55,139),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_147_154_182_231 : resolved [147,154,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
end CyclicSchur.Four.Table

/-! One inverse slope per orientation, in the order given by choices.
Each of the 16 projections would miss a required triangle. -/
namespace CyclicSchur.Four.Table
open Transfer Obstruction
set_option maxHeartbeats 2000000

theorem row_1_117_156_182 : resolved [1,117,156,182] :=
  bySlopes [(85,379),(85,379),(101,173),(101,173),(149,11),(149,11),(83,125),(83,125),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_2_117_156_182 : resolved [2,117,156,182] :=
  bySlopes [(43,127),(43,127),(59,509),(59,509),(79,235),(79,235),(41,293),(41,293),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_78_182_195 : resolved [3,78,182,195] :=
  bySlopes [(37,487),(53,443),(37,487),(53,443),(41,293),(41,293),(41,293),(41,293),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_3_182_267_270 : resolved [3,182,267,270] :=
  bySlopes [(29,113),(29,113),(53,443),(55,139),(29,113),(29,113),(53,443),(55,139),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_4_117_156_182 : resolved [4,117,156,182] :=
  bySlopes [(29,113),(29,113),(31,229),(31,229),(37,487),(37,487),(31,229),(31,229),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_5_78_182_195 : resolved [5,78,182,195] :=
  bySlopes [(23,95),(25,415),(23,95),(25,415),(37,487),(19,115),(37,487),(19,115),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_78_182_195 : resolved [6,78,182,195] :=
  bySlopes [(23,95),(25,415),(23,95),(25,415),(29,113),(19,115),(29,113),(19,115),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_6_117_156_182 : resolved [6,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(23,95),(23,95),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_39_182_234 : resolved [7,39,182,234] :=
  bySlopes [(17,257),(23,95),(17,257),(23,95),(25,415),(23,95),(25,415),(23,95),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_84_182_266 : resolved [7,84,182,266] :=
  bySlopes [(17,257),(25,415),(17,257),(25,415),(17,257),(25,415),(17,257),(25,415),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_7_126_182_266 : resolved [7,126,182,266] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(25,415),(19,115),(25,415),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_8_48_182_265 : resolved [8,48,182,265] :=
  bySlopes [(17,257),(29,113),(17,257),(29,113),(17,257),(23,95),(17,257),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_39_182_234 : resolved [9,39,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(25,415),(11,149),(25,415),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_9_117_156_182 : resolved [9,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_10_60_182_263 : resolved [10,60,182,263] :=
  bySlopes [(11,149),(11,149),(11,149),(11,149),(17,257),(17,257),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_11_39_182_234 : resolved [11,39,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(11,149),(17,257),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_39_182_234 : resolved [12,39,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(11,149),(17,257),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_91_182_261 : resolved [12,91,182,261] :=
  bySlopes [(55,139),(31,229),(55,139),(31,229),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_12_182_249_261 : resolved [12,182,249,261] :=
  bySlopes [(53,443),(17,257),(31,229),(17,257),(53,443),(17,257),(31,229),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_13_117_156_182 : resolved [13,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_21_63_182 : resolved [14,21,63,182] :=
  bySlopes [(11,149),(11,149),(17,257),(17,257),(11,149),(11,149),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_14_63_182_259 : resolved [14,63,182,259] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(29,113),(17,257),(29,113),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_147_182_196 : resolved [14,147,182,196] :=
  bySlopes [(23,95),(17,257),(23,95),(17,257),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_14_175_182_189 : resolved [14,175,182,189] :=
  bySlopes [(71,323),(11,149),(71,323),(11,149),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_78_182_195 : resolved [15,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_15_129_144_182 : resolved [15,129,144,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(17,257),(17,257),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_16_96_182_257 : resolved [16,96,182,257] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_17_78_182_195 : resolved [17,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(5,437),(19,115),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_78_182_195 : resolved [18,78,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(5,437),(19,115),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_18_108_182_255 : resolved [18,108,182,255] :=
  bySlopes [(23,95),(17,257),(23,95),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_19_39_182_234 : resolved [19,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_20_39_182_234 : resolved [20,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_20_162_182_202 : resolved [20,162,182,202] :=
  bySlopes [(23,95),(5,437),(23,95),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_39_182_234 : resolved [21,39,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_77_182_196 : resolved [21,77,182,196] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(19,115),(5,437),(19,115),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_98_182_266 : resolved [21,98,182,266] :=
  bySlopes [(71,323),(19,115),(71,323),(19,115),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_21_126_147_182 : resolved [21,126,147,182] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(17,257),(17,257),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_21_182_196_217 : resolved [21,182,196,217] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_22_132_182_251 : resolved [22,132,182,251] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_23_117_156_182 : resolved [23,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(37,487),(37,487),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_87_182_186 : resolved [24,87,182,186] :=
  bySlopes [(11,149),(29,113),(11,149),(29,113),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_24_144_182_249 : resolved [24,144,182,249] :=
  bySlopes [(5,437),(41,293),(5,437),(41,293),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_25_78_182_195 : resolved [25,78,182,195] :=
  bySlopes [(37,487),(11,149),(37,487),(11,149),(29,113),(5,437),(29,113),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_26_117_156_182 : resolved [26,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_27_91_182_246 : resolved [27,91,182,246] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_27_182_219_246 : resolved [27,182,219,246] :=
  bySlopes [(17,257),(11,149),(47,395),(11,149),(17,257),(11,149),(47,395),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_78_182_195 : resolved [28,78,182,195] :=
  bySlopes [(23,95),(11,149),(23,95),(11,149),(29,113),(5,437),(29,113),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_154_182_189 : resolved [28,154,182,189] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_28_182_189_245 : resolved [28,182,189,245] :=
  bySlopes [(25,415),(71,323),(5,437),(11,149),(25,415),(71,323),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_29_39_182_234 : resolved [29,39,182,234] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_39_182_234 : resolved [30,39,182,234] :=
  bySlopes [(11,149),(23,95),(11,149),(23,95),(11,149),(11,149),(11,149),(11,149),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_96_177_182 : resolved [30,96,177,182] :=
  bySlopes [(41,293),(41,293),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_30_182_213_243 : resolved [30,182,213,243] :=
  bySlopes [(167,461),(11,149),(5,437),(11,149),(167,461),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_31_182_186_242 : resolved [31,182,186,242] :=
  bySlopes [(5,437),(23,95),(5,437),(11,149),(5,437),(23,95),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_32_150_182_214 : resolved [32,150,182,214] :=
  bySlopes [(37,487),(5,437),(37,487),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_91_182_240 : resolved [33,91,182,240] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_33_182_207_240 : resolved [33,182,207,240] :=
  bySlopes [(19,115),(11,149),(5,437),(5,437),(19,115),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_34_148_182_216 : resolved [34,148,182,216] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_84_182_238 : resolved [35,84,182,238] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_35_126_182_238 : resolved [35,126,182,238] :=
  bySlopes [(5,437),(23,95),(5,437),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_39_182_234 : resolved [36,39,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_97_176_182 : resolved [36,97,176,182] :=
  bySlopes [(41,293),(41,293),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_36_182_216_237 : resolved [36,182,216,237] :=
  bySlopes [(11,149),(37,487),(5,437),(5,437),(11,149),(37,487),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_37_182_222_236 : resolved [37,182,222,236] :=
  bySlopes [(11,149),(23,95),(5,437),(5,437),(11,149),(23,95),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_38_144_182_220 : resolved [38,144,182,220] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_42_182_234 : resolved [39,42,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_46_182_234 : resolved [39,46,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_50_182_234 : resolved [39,50,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_54_182_234 : resolved [39,54,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_58_182_234 : resolved [39,58,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_62_182_234 : resolved [39,62,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_65_182_234 : resolved [39,65,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_69_182_234 : resolved [39,69,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_73_182_234 : resolved [39,73,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_77_182_234 : resolved [39,77,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_81_182_234 : resolved [39,81,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_85_182_234 : resolved [39,85,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_89_182_234 : resolved [39,89,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_92_182_234 : resolved [39,92,182,234] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_96_182_234 : resolved [39,96,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_100_182_234 : resolved [39,100,182,234] :=
  bySlopes [(25,415),(19,115),(25,415),(19,115),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_104_117_182 : resolved [39,104,117,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_105_182_234 : resolved [39,105,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_109_182_234 : resolved [39,109,182,234] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_113_182_234 : resolved [39,113,182,234] :=
  bySlopes [(17,257),(37,487),(17,257),(37,487),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_118_182_234 : resolved [39,118,182,234] :=
  bySlopes [(11,149),(131,521),(11,149),(131,521),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_122_182_234 : resolved [39,122,182,234] :=
  bySlopes [(11,149),(37,487),(11,149),(37,487),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_126_182_234 : resolved [39,126,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_130_182_234 : resolved [39,130,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_134_182_234 : resolved [39,134,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_138_182_234 : resolved [39,138,182,234] :=
  bySlopes [(11,149),(19,115),(11,149),(19,115),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_142_182_234 : resolved [39,142,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_146_182_234 : resolved [39,146,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_150_182_234 : resolved [39,150,182,234] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_154_182_234 : resolved [39,154,182,234] :=
  bySlopes [(59,509),(5,437),(59,509),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_159_182_234 : resolved [39,159,182,234] :=
  bySlopes [(53,443),(5,437),(53,443),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_163_182_234 : resolved [39,163,182,234] :=
  bySlopes [(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_167_182_234 : resolved [39,167,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_170_182_234 : resolved [39,170,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_174_182_234 : resolved [39,174,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_178_182_234 : resolved [39,178,182,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_183_234 : resolved [39,182,183,234] :=
  bySlopes [(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_187_234 : resolved [39,182,187,234] :=
  bySlopes [(11,149),(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_191_234 : resolved [39,182,191,234] :=
  bySlopes [(11,149),(5,437),(31,229),(5,437),(11,149),(5,437),(31,229),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_196_234 : resolved [39,182,196,234] :=
  bySlopes [(59,509),(5,437),(95,23),(5,437),(59,509),(5,437),(95,23),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_200_234 : resolved [39,182,200,234] :=
  bySlopes [(17,257),(5,437),(25,415),(5,437),(17,257),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_204_234 : resolved [39,182,204,234] :=
  bySlopes [(17,257),(23,95),(11,149),(5,437),(17,257),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_209_234 : resolved [39,182,209,234] :=
  bySlopes [(17,257),(37,487),(11,149),(5,437),(17,257),(37,487),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_213_234 : resolved [39,182,213,234] :=
  bySlopes [(17,257),(19,115),(11,149),(5,437),(17,257),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_217_234 : resolved [39,182,217,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_221_234 : resolved [39,182,221,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_225_234 : resolved [39,182,225,234] :=
  bySlopes [(11,149),(19,115),(11,149),(5,437),(11,149),(19,115),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_229_234 : resolved [39,182,229,234] :=
  bySlopes [(11,149),(23,95),(11,149),(5,437),(11,149),(23,95),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_233_234 : resolved [39,182,233,234] :=
  bySlopes [(11,149),(107,347),(11,149),(5,437),(11,149),(107,347),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_238 : resolved [39,182,234,238] :=
  bySlopes [(11,149),(17,257),(5,437),(5,437),(11,149),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_242 : resolved [39,182,234,242] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_246 : resolved [39,182,234,246] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_250 : resolved [39,182,234,250] :=
  bySlopes [(25,415),(17,257),(5,437),(5,437),(25,415),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_254 : resolved [39,182,234,254] :=
  bySlopes [(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_258 : resolved [39,182,234,258] :=
  bySlopes [(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_263 : resolved [39,182,234,263] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_267 : resolved [39,182,234,267] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_39_182_234_271 : resolved [39,182,234,271] :=
  bySlopes [(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_40_142_182_222 : resolved [40,142,182,222] :=
  bySlopes [(43,127),(5,437),(43,127),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_41_182_232_246 : resolved [41,182,232,246] :=
  bySlopes [(17,257),(17,257),(5,437),(5,437),(17,257),(17,257),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_84_182_189 : resolved [42,84,182,189] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_117_156_182 : resolved [42,117,156,182] :=
  bySlopes [(29,113),(29,113),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_42_161_182_203 : resolved [42,161,182,203] :=
  bySlopes [(23,95),(5,437),(23,95),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_43_117_156_182 : resolved [43,117,156,182] :=
  bySlopes [(29,113),(29,113),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_44_138_182_226 : resolved [44,138,182,226] :=
  bySlopes [(31,229),(17,257),(31,229),(17,257),(31,229),(5,437),(31,229),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_45_114_159_182 : resolved [45,114,159,182] :=
  bySlopes [(71,323),(71,323),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_46_78_182_195 : resolved [46,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_47_78_182_195 : resolved [47,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_83_182_190 : resolved [48,83,182,190] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_48_134_182_230 : resolved [48,134,182,230] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_78_182_195 : resolved [49,78,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_147_182_224 : resolved [49,147,182,224] :=
  bySlopes [(31,229),(5,437),(31,229),(5,437),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_49_182_224_252 : resolved [49,182,224,252] :=
  bySlopes [(19,115),(25,415),(5,437),(5,437),(19,115),(25,415),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_50_132_182_232 : resolved [50,132,182,232] :=
  bySlopes [(71,323),(19,115),(71,323),(19,115),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_51_111_162_182 : resolved [51,111,162,182] :=
  bySlopes [(73,187),(73,187),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_78_130_182 : resolved [52,78,130,182] :=
  bySlopes [(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_52_91_182_234 : resolved [52,91,182,234] :=
  bySlopes [(29,113),(5,437),(29,113),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_52_182_195_247 : resolved [52,182,195,247] :=
  bySlopes [(19,115),(5,437),(5,437),(5,437),(19,115),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_53_182_220_228 : resolved [53,182,220,228] :=
  bySlopes [(23,95),(23,95),(25,415),(5,437),(23,95),(23,95),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_100_173_182 : resolved [54,100,173,182] :=
  bySlopes [(23,95),(23,95),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_54_182_219_222 : resolved [54,182,219,222] :=
  bySlopes [(23,95),(23,95),(25,415),(5,437),(23,95),(23,95),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_63_119_182 : resolved [56,63,119,182] :=
  bySlopes [(71,323),(71,323),(5,437),(5,437),(25,415),(25,415),(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1)] (by decide +kernel)
theorem row_56_117_156_182 : resolved [56,117,156,182] :=
  bySlopes [(43,127),(43,127),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_56_182_189_217 : resolved [56,182,189,217] :=
  bySlopes [(37,487),(25,415),(31,229),(5,437),(37,487),(25,415),(31,229),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_57_91_182_216 : resolved [57,91,182,216] :=
  bySlopes [(17,257),(113,29),(17,257),(113,29),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_57_182_204_216 : resolved [57,182,204,216] :=
  bySlopes [(17,257),(23,95),(17,257),(5,437),(17,257),(23,95),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_58_182_198_215 : resolved [58,182,198,215] :=
  bySlopes [(31,229),(23,95),(17,257),(5,437),(31,229),(23,95),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_78_182_195 : resolved [60,78,182,195] :=
  bySlopes [(5,437),(31,229),(5,437),(31,229),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_60_117_156_182 : resolved [60,117,156,182] :=
  bySlopes [(29,113),(29,113),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_61_78_182_195 : resolved [61,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_62_117_156_182 : resolved [62,117,156,182] :=
  bySlopes [(29,113),(29,113),(25,415),(25,415),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_70_182_203 : resolved [63,70,182,203] :=
  bySlopes [(29,113),(5,437),(29,113),(5,437),(23,95),(5,437),(23,95),(5,437),(17,257),(5,437),(17,257),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_84_182_189 : resolved [63,84,182,189] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_112_161_182 : resolved [63,112,161,182] :=
  bySlopes [(11,149),(11,149),(31,229),(31,229),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_140_182_224 : resolved [63,140,182,224] :=
  bySlopes [(37,487),(29,113),(37,487),(29,113),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_63_182_224_259 : resolved [63,182,224,259] :=
  bySlopes [(11,149),(23,95),(5,437),(5,437),(11,149),(23,95),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_64_118_182_246 : resolved [64,118,182,246] :=
  bySlopes [(47,395),(11,149),(47,395),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_65_156_182_208 : resolved [65,156,182,208] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_102_171_182 : resolved [66,102,171,182] :=
  bySlopes [(31,229),(31,229),(19,115),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_66_150_182_207 : resolved [66,150,182,207] :=
  bySlopes [(19,115),(5,437),(19,115),(5,437),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_68_78_182_195 : resolved [68,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_69_78_182_195 : resolved [69,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_69_132_182_204 : resolved [69,132,182,204] :=
  bySlopes [(53,443),(5,437),(53,443),(5,437),(29,113),(5,437),(29,113),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_105_175_182 : resolved [70,105,175,182] :=
  bySlopes [(17,257),(17,257),(17,257),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_112_182_252 : resolved [70,112,182,252] :=
  bySlopes [(43,127),(17,257),(43,127),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_70_168_182_203 : resolved [70,168,182,203] :=
  bySlopes [(17,257),(5,437),(17,257),(5,437),(25,415),(5,437),(25,415),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_71_78_182_195 : resolved [71,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_79_182_194 : resolved [72,79,182,194] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_72_114_182_201 : resolved [72,114,182,201] :=
  bySlopes [(17,257),(11,149),(17,257),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_73_108_182_200 : resolved [73,108,182,200] :=
  bySlopes [(17,257),(79,235),(17,257),(79,235),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_74_108_182_256 : resolved [74,108,182,256] :=
  bySlopes [(11,149),(17,257),(11,149),(17,257),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_75_96_182_198 : resolved [75,96,182,198] :=
  bySlopes [(31,229),(19,115),(31,229),(19,115),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_76_78_182_195 : resolved [76,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_78_182_195 : resolved [77,78,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_77_168_182_196 : resolved [77,168,182,196] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_79_182_195 : resolved [78,79,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(23,95),(11,149),(23,95),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_83_182_195 : resolved [78,83,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_87_182_195 : resolved [78,87,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_91_156_182 : resolved [78,91,156,182] :=
  bySlopes [(5,437),(5,437),(5,437),(5,437),(19,115),(19,115),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1)] (by decide +kernel)
theorem row_78_93_182_195 : resolved [78,93,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_97_182_195 : resolved [78,97,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_101_182_195 : resolved [78,101,182,195] :=
  bySlopes [(19,115),(25,415),(19,115),(25,415),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_105_182_195 : resolved [78,105,182,195] :=
  bySlopes [(19,115),(59,509),(19,115),(59,509),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_109_182_195 : resolved [78,109,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(23,95),(11,149),(23,95),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_113_182_195 : resolved [78,113,182,195] :=
  bySlopes [(37,487),(11,149),(37,487),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_118_182_195 : resolved [78,118,182,195] :=
  bySlopes [(121,361),(11,149),(121,361),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_122_182_195 : resolved [78,122,182,195] :=
  bySlopes [(37,487),(11,149),(37,487),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_126_182_195 : resolved [78,126,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_130_182_195 : resolved [78,130,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_134_182_195 : resolved [78,134,182,195] :=
  bySlopes [(19,115),(11,149),(19,115),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_138_182_195 : resolved [78,138,182,195] :=
  bySlopes [(19,115),(17,257),(19,115),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_142_182_195 : resolved [78,142,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_146_182_195 : resolved [78,146,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_150_182_195 : resolved [78,150,182,195] :=
  bySlopes [(5,437),(17,257),(5,437),(17,257),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_154_182_195 : resolved [78,154,182,195] :=
  bySlopes [(5,437),(31,229),(5,437),(31,229),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_159_182_195 : resolved [78,159,182,195] :=
  bySlopes [(5,437),(25,415),(5,437),(25,415),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_163_182_195 : resolved [78,163,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_167_182_195 : resolved [78,167,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_171_182_195 : resolved [78,171,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_175_182_195 : resolved [78,175,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_179_182_195 : resolved [78,179,182,195] :=
  bySlopes [(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_184_195 : resolved [78,182,184,195] :=
  bySlopes [(5,437),(17,257),(5,437),(11,149),(5,437),(17,257),(5,437),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_188_195 : resolved [78,182,188,195] :=
  bySlopes [(5,437),(25,415),(19,115),(11,149),(5,437),(25,415),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_192_195 : resolved [78,182,192,195] :=
  bySlopes [(5,437),(53,443),(19,115),(11,149),(5,437),(53,443),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_197 : resolved [78,182,195,197] :=
  bySlopes [(5,437),(23,95),(31,229),(11,149),(5,437),(23,95),(31,229),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_201 : resolved [78,182,195,201] :=
  bySlopes [(5,437),(23,95),(17,257),(11,149),(5,437),(23,95),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_205 : resolved [78,182,195,205] :=
  bySlopes [(23,95),(19,115),(17,257),(11,149),(23,95),(19,115),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_210 : resolved [78,182,195,210] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_214 : resolved [78,182,195,214] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_218 : resolved [78,182,195,218] :=
  bySlopes [(19,115),(19,115),(11,149),(11,149),(19,115),(19,115),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_222 : resolved [78,182,195,222] :=
  bySlopes [(19,115),(23,95),(11,149),(11,149),(19,115),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_226 : resolved [78,182,195,226] :=
  bySlopes [(23,95),(23,95),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_230 : resolved [78,182,195,230] :=
  bySlopes [(23,95),(5,437),(11,149),(11,149),(23,95),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_235 : resolved [78,182,195,235] :=
  bySlopes [(89,227),(5,437),(11,149),(11,149),(89,227),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_239 : resolved [78,182,195,239] :=
  bySlopes [(19,115),(5,437),(11,149),(11,149),(19,115),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_243 : resolved [78,182,195,243] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_247 : resolved [78,182,195,247] :=
  bySlopes [(19,115),(5,437),(17,257),(11,149),(19,115),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_251 : resolved [78,182,195,251] :=
  bySlopes [(5,437),(5,437),(17,257),(11,149),(5,437),(5,437),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_255 : resolved [78,182,195,255] :=
  bySlopes [(5,437),(5,437),(25,415),(11,149),(5,437),(5,437),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_259 : resolved [78,182,195,259] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_263 : resolved [78,182,195,263] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_267 : resolved [78,182,195,267] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_78_182_195_271 : resolved [78,182,195,271] :=
  bySlopes [(5,437),(5,437),(11,149),(11,149),(5,437),(5,437),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_80_102_182_262 : resolved [80,102,182,262] :=
  bySlopes [(17,257),(19,115),(17,257),(19,115),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_81_111_182_192 : resolved [81,111,182,192] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_83_117_156_182 : resolved [83,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_84_105_168_182 : resolved [84,105,168,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_85_117_156_182 : resolved [85,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(23,95),(23,95),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_87_93_180_182 : resolved [87,93,180,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(23,95),(23,95),(23,95),(23,95),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_88_117_156_182 : resolved [88,117,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_90_93_182_183 : resolved [90,93,182,183] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(59,509),(71,323),(59,509),(71,323),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_96_177_182 : resolved [91,96,177,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(19,115),(41,293),(41,293),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_105_168_182 : resolved [91,105,168,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(25,415),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_117_182_234 : resolved [91,117,182,234] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(17,257),(11,149),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_126_147_182 : resolved [91,126,147,182] :=
  bySlopes [(1,1),(1,1),(23,95),(23,95),(5,437),(5,437),(5,437),(5,437),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_132_141_182 : resolved [91,132,141,182] :=
  bySlopes [(1,1),(1,1),(47,395),(47,395),(11,149),(11,149),(5,437),(5,437),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_91_156_182_234 : resolved [91,156,182,234] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(5,437),(11,149),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_95_117_156_182 : resolved [95,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_105_147_182 : resolved [98,105,147,182] :=
  bySlopes [(1,1),(1,1),(19,115),(19,115),(25,415),(25,415),(19,115),(19,115),(1,1),(1,1),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_98_133_182_231 : resolved [98,133,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(19,115),(25,415),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_99_117_156_182 : resolved [99,117,156,182] :=
  bySlopes [(1,1),(1,1),(25,415),(25,415),(19,115),(19,115),(19,115),(19,115),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_102_117_156_182 : resolved [102,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_117_169_182 : resolved [104,117,169,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_104_156_169_182 : resolved [104,156,169,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_117_156_182 : resolved [105,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(19,115),(19,115),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_105_147_182_266 : resolved [105,147,182,266] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(19,115),(17,257),(19,115),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_108_109_164_182 : resolved [108,109,164,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(59,509),(59,509),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_110_117_156_182 : resolved [110,117,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(23,95),(23,95),(17,257),(17,257),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_112_126_161_182 : resolved [112,126,161,182] :=
  bySlopes [(1,1),(1,1),(37,487),(37,487),(11,149),(11,149),(17,257),(17,257),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_112_161_182_252 : resolved [112,161,182,252] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(17,257),(17,257),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_114_138_159_182 : resolved [114,138,159,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_116_150_157_182 : resolved [116,150,157,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_121_156_182 : resolved [117,121,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_125_156_182 : resolved [117,125,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_129_156_182 : resolved [117,129,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_130_182_247 : resolved [117,130,182,247] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_134_156_182 : resolved [117,134,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(43,127),(43,127),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_138_156_182 : resolved [117,138,156,182] :=
  bySlopes [(1,1),(1,1),(11,149),(11,149),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_142_156_182 : resolved [117,142,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_145_156_182 : resolved [117,145,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_149_156_182 : resolved [117,149,156,182] :=
  bySlopes [(1,1),(1,1),(17,257),(17,257),(29,113),(29,113),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_153_156_182 : resolved [117,153,156,182] :=
  bySlopes [(1,1),(1,1),(31,229),(31,229),(41,293),(41,293),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_158_182 : resolved [117,156,158,182] :=
  bySlopes [(1,1),(1,1),(29,113),(29,113),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(5,437),(5,437),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_162_182 : resolved [117,156,162,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_166_182 : resolved [117,156,166,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_170_182 : resolved [117,156,170,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_174_182 : resolved [117,156,174,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_178_182 : resolved [117,156,178,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_183 : resolved [117,156,182,183] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_187 : resolved [117,156,182,187] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_191 : resolved [117,156,182,191] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_196 : resolved [117,156,182,196] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(59,509),(11,149),(59,509),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_200 : resolved [117,156,182,200] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_204 : resolved [117,156,182,204] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_208 : resolved [117,156,182,208] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_212 : resolved [117,156,182,212] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_216 : resolved [117,156,182,216] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_220 : resolved [117,156,182,220] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_224 : resolved [117,156,182,224] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_228 : resolved [117,156,182,228] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_232 : resolved [117,156,182,232] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_237 : resolved [117,156,182,237] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_241 : resolved [117,156,182,241] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_245 : resolved [117,156,182,245] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_249 : resolved [117,156,182,249] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(17,257),(11,149),(17,257),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_253 : resolved [117,156,182,253] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(11,149),(25,415),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_257 : resolved [117,156,182,257] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_261 : resolved [117,156,182,261] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_265 : resolved [117,156,182,265] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_117_156_182_269 : resolved [117,156,182,269] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_118_155_162_182 : resolved [118,155,162,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_119_154_168_182 : resolved [119,154,168,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_120_153_174_182 : resolved [120,153,174,182] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_124_149_182_198 : resolved [124,149,182,198] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(29,113),(11,149),(29,113),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_126_147_182_231 : resolved [126,147,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(11,149),(11,149),(11,149),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_130_143_182_195 : resolved [130,143,182,195] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(5,437),(19,115),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_132_141_182_246 : resolved [132,141,182,246] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_133_140_182_252 : resolved [133,140,182,252] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(19,115),(11,149),(19,115),(11,149),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_140_147_182_224 : resolved [140,147,182,224] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(25,415),(17,257),(25,415),(17,257),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
theorem row_154_161_182_231 : resolved [154,161,182,231] :=
  bySlopes [(1,1),(1,1),(1,1),(1,1),(23,95),(5,437),(23,95),(5,437),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(1,1)] (by decide +kernel)
end CyclicSchur.Four.Table

/-! For each selected slope at least one of a short list of colour
equalities is necessary. The empty list rules out the projection. -/
namespace CyclicSchur.Four
open Obstruction Transfer

def near (q v a b c : Nat) :=
  let x := times v a
  let y := times v b
  let z := times v c
  (x%q = 0 ∧ y%q = 0 ∧ z%q = 0) ∧
    ((x+y+z = 546 ∧ (546 ≤ x+161*q ∨ 546 ≤ y+161*q ∨ 546 ≤ z+161*q)) ∨
     (x+y+z = 1092 ∧ (x ≤ 161*q ∨ y ≤ 161*q ∨ z ≤ 161*q)))

instance (q v a b c : Nat) : Decidable (near q v a b c) := by unfold near; infer_instance

private theorem included {q v a b c : Nat} (ok : 1 ≤ q ∧ q ≤ 3)
    (p : path q v a b c) : near q v a b c := by
  obtain ⟨i,j,hi,hj,le,k⟩ := p
  unfold near
  rcases (show q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl|rfl|rfl <;> omega

abbrev Trio := Nat × Nat × Nat

def captures (ts : List Trio) (a b c : Nat) :=
  ∃ t ∈ ts, seen [t.1] a b c ∧ seen [t.2.1] a b c ∧ seen [t.2.2] a b c

instance (ts : List Trio) (a b c : Nat) : Decidable (captures ts a b c) := by
  unfold captures
  infer_instance

def same (f : Paint) (t : Trio) :=
  f t.1 = f t.2.1 ∧ f t.1 = f t.2.2

def check (q v : Nat) (ts : List Trio) : Scan :=
  fun a b c => decide (near q v a b c → captures ts a b c)

theorem demands {S : List Nat} {f : Paint} {L : Ink} (p : Projection S f L) (five : FiveBound)
    (q u v : Nat) (ts : List Trio) (ok : 1 ≤ q ∧ q ≤ 3) (inv : v*u%546 = 1)
    (ck : scan S (check q v ts) = true) : ∃ t ∈ ts, same f t := by
  obtain ⟨a,b,c,ha,hb,hc,eq,ab,ac,vis⟩ := scaled p five inv ok
  have h := every ck ha hb hc eq (p.triangles a b c ha hb hc eq ab ac)
  unfold check at h
  obtain ⟨t,ht,x,y,z⟩ := of_decide_eq_true h (included ok vis)
  have unfoldGap (i : Nat) (hi : internal i) : f (fold i) = f i := by
    unfold fold
    by_cases le : i ≤ 546-i
    · rw [Nat.min_eq_left le]
    · rw [Nat.min_eq_right (by omega),p.mirror _ hi]
  have col (i : Nat) (hs : seen [i] a b c) : f i = f a := by
    simp only [seen,List.mem_singleton] at hs
    rcases hs with rfl|rfl|rfl
    · exact unfoldGap _ ⟨ha,by omega⟩
    · exact (unfoldGap _ ⟨hb,by omega⟩).trans ab.symm
    · exact (unfoldGap _ ⟨hc,by omega⟩).trans ac.symm
  exact ⟨t,ht,(col _ x).trans (col _ y).symm,(col _ x).trans (col _ z).symm⟩

theorem forbiddenTriple {S : List Nat} {f : Paint} {L : Ink} (p : Projection S f L)
    (a b c : Nat) (ck : 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 546 ∧ ¬allowed S a b c) :
    ¬same f (fold a,fold b,fold c) := by
  rintro ⟨e,h⟩
  exact clash p ck.1 ck.2.1 ck.2.2.1 ck.2.2.2.1 ck.2.2.2.2 rfl e.symm h.symm

end CyclicSchur.Four

/-! The 65 cases needing joint restrictions on colours or terminal sites.
Each application of demands checks a list of alternatives in the kernel. -/
namespace CyclicSchur.Four.Table
open Transfer Obstruction
set_option maxHeartbeats 4000000

private theorem impossible7_189_196_364 (five : FiveBound) : ¬graph [7,189,196,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_7_182_189_196 : resolved [7,182,189,196] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[7,182,189,350]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[7,182,196,357]) (by decide +kernel)
    (absent five (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[7,189,196,364]) (by decide +kernel)
    (impossible7_189_196_364 five)
  have h3 := mustFail pr sd (S:=[7,189,350,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,189,196,539]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,350,357,539]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[189,196,364,539]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[196,357,364,539]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[350,357,364,539]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 7 189 (by decide)
  have f1 := forbidden pr 7 350 (by decide)
  have f2 := forbidden pr 7 357 (by decide)
  have f3 := forbidden pr 7 539 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 357 (by decide)
  have f7 := forbidden pr 189 350 (by decide)
  have f8 := forbidden pr 189 357 (by decide)
  have f9 := forbidden pr 196 350 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_13_26_39_182 : resolved [13,26,39,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[13,26,182,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[13,26,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[13,39,182,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[13,39,364,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,39,182,533]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,39,364,533]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,182,520,533]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,364,520,533]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,507,520,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[364,507,520,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 13 13 (by decide)
  have f1 := forbidden pr 13 507 (by decide)
  have f2 := forbidden pr 13 533 (by decide)
  have f3 := forbidden pr 26 507 (by decide)
  have f4 := forbidden pr 26 520 (by decide)
  have f5 := forbidden pr 39 507 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible13_39_182_260 (five : FiveBound) : ¬graph [13,39,182,260] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(13,13,26)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(26,260,260)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 149 11 [(13,39,52),(39,247,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (13,26,39) := forbiddenTriple p 13 26 507 (by decide +kernel)
  simp [same] at e0 e1 e2 n0
  grind only

private theorem impossible13_39_260_364 (five : FiveBound) : ¬graph [13,39,260,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 437 5 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_13_39_182_260 : resolved [13,39,182,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[13,39,182,260]) (by decide +kernel)
    (impossible13_39_182_260 five)
  have h1 := mustFail pr sd (S:=[13,39,182,286]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[13,39,260,364]) (by decide +kernel)
    (impossible13_39_260_364 five)
  have h3 := mustFail pr sd (S:=[13,39,286,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[13,182,260,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[13,182,286,507]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[13,260,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[13,286,364,507]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,182,260,533]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,182,286,533]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[39,260,364,533]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[39,286,364,533]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,260,507,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,286,507,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[260,364,507,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[286,364,507,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 13 533 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_13_156_169_182 : resolved [13,156,169,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[13,156,182,377]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[13,156,364,377]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[13,169,182,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[13,169,364,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,169,182,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[156,169,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[169,182,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,377,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[364,377,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 13 156 (by decide)
  have f1 := forbidden pr 13 377 (by decide)
  have f2 := forbidden pr 13 533 (by decide)
  have f3 := forbidden pr 156 377 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 169 364 (by decide)
  have f6 := forbidden pr 169 377 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible13_156_182_260 (five : FiveBound) : ¬graph [13,156,182,260] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 113 29 [(130,156,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (130,130,260) := forbiddenTriple p 130 130 286 (by decide +kernel)
  simp [same] at e0 n0
  grind only

private theorem impossible13_156_260_364 (five : FiveBound) : ¬graph [13,156,260,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 113 29 [(130,156,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (130,130,260) := forbiddenTriple p 130 130 286 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_13_156_182_260 : resolved [13,156,182,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[13,156,182,260]) (by decide +kernel)
    (impossible13_156_182_260 five)
  have h1 := mustFail pr sd (S:=[13,156,182,286]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[13,156,260,364]) (by decide +kernel)
    (impossible13_156_260_364 five)
  have h3 := mustFail pr sd (S:=[13,156,286,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[13,182,260,390]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[13,182,286,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[13,260,364,390]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[13,286,364,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[156,182,260,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[156,182,286,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[156,260,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[156,286,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,260,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,286,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[260,364,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[286,364,390,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 13 533 (by decide)
  have f1 := forbidden pr 156 390 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible13_195_208_364 (five : FiveBound) : ¬graph [13,195,208,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_13_182_195_208 : resolved [13,182,195,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[13,182,195,338]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[13,182,208,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[13,195,208,364]) (by decide +kernel)
    (impossible13_195_208_364 five)
  have h3 := mustFail pr sd (S:=[13,195,338,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,195,208,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,338,351,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[195,208,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[208,351,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[338,351,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 13 195 (by decide)
  have f1 := forbidden pr 13 338 (by decide)
  have f2 := forbidden pr 13 351 (by decide)
  have f3 := forbidden pr 13 533 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 351 (by decide)
  have f7 := forbidden pr 195 338 (by decide)
  have f8 := forbidden pr 195 351 (by decide)
  have f9 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible21_63_182_336 (five : FiveBound) : ¬graph [21,63,182,336] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 415 25 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible21_63_336_364 (five : FiveBound) : ¬graph [21,63,336,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_21_63_182_210 : resolved [21,63,182,210] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[21,63,182,210]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[21,63,182,336]) (by decide +kernel)
    (impossible21_63_182_336 five)
  have h2 := mustFail pr sd (S:=[21,63,210,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[21,63,336,364]) (by decide +kernel)
    (impossible21_63_336_364 five)
  have h4 := mustFail pr sd (S:=[21,182,210,483]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[21,182,336,483]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[21,210,364,483]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[21,336,364,483]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[63,182,210,525]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[63,182,336,525]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[63,210,364,525]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[63,336,364,525]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,210,483,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,336,483,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[210,364,483,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[336,364,483,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 21 525 (by decide)
  have f1 := forbidden pr 63 483 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 210 336 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible21_105_182_378 (five : FiveBound) : ¬graph [21,105,182,378] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible21_105_364_378 (five : FiveBound) : ¬graph [21,105,364,378] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_21_105_168_182 : resolved [21,105,168,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[21,105,168,182]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[21,105,168,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[21,105,182,378]) (by decide +kernel)
    (impossible21_105_182_378 five)
  have h3 := mustFail pr sd (S:=[21,105,364,378]) (by decide +kernel)
    (impossible21_105_364_378 five)
  have h4 := mustFail pr sd (S:=[21,168,182,441]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[21,168,364,441]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[21,182,378,441]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[21,364,378,441]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[105,168,182,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[105,168,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[105,182,378,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[105,364,378,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[168,182,441,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[168,364,441,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[182,378,441,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[364,378,441,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 21 525 (by decide)
  have f1 := forbidden pr 105 441 (by decide)
  have f2 := forbidden pr 168 378 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible21_182_189_294 (five : FiveBound) : ¬graph [21,182,189,294] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 437 5 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible21_189_294_364 (five : FiveBound) : ¬graph [21,189,294,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_21_182_189_252 : resolved [21,182,189,252] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[21,182,189,252]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[21,182,189,294]) (by decide +kernel)
    (impossible21_182_189_294 five)
  have h2 := mustFail pr sd (S:=[21,182,252,357]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[21,182,294,357]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[21,189,252,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[21,189,294,364]) (by decide +kernel)
    (impossible21_189_294_364 five)
  have h6 := mustFail pr sd (S:=[21,252,357,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[21,294,357,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,189,252,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,189,294,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,252,357,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,294,357,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[189,252,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[189,294,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[252,357,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[294,357,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 21 525 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 189 357 (by decide)
  have f4 := forbidden pr 252 294 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible21_203_224_364 (five : FiveBound) : ¬graph [21,203,224,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 127 43 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_21_182_203_224 : resolved [21,182,203,224] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[21,182,203,322]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[21,182,224,343]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[21,203,224,364]) (by decide +kernel)
    (impossible21_203_224_364 five)
  have h3 := mustFail pr sd (S:=[21,203,322,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,203,224,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,322,343,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[203,224,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[224,343,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[322,343,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 21 203 (by decide)
  have f1 := forbidden pr 21 322 (by decide)
  have f2 := forbidden pr 21 343 (by decide)
  have f3 := forbidden pr 21 525 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 343 (by decide)
  have f7 := forbidden pr 203 322 (by decide)
  have f8 := forbidden pr 203 343 (by decide)
  have f9 := forbidden pr 224 322 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_21_182_231_252 : resolved [21,182,231,252] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[21,182,231,294]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[21,182,252,315]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[21,231,294,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[21,252,315,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,231,252,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,252,315,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,294,315,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[231,252,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[252,315,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[294,315,364,525]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 21 231 (by decide)
  have f1 := forbidden pr 21 294 (by decide)
  have f2 := forbidden pr 21 525 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 231 294 (by decide)
  have f6 := forbidden pr 231 315 (by decide)
  have f7 := forbidden pr 252 294 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_39_104_182 (five : FiveBound) : ¬graph [26,39,104,182] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 115 19 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 113 29 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(26,39,65),(26,104,130)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,52,78) := forbiddenTriple p 26 52 468 (by decide +kernel)
  have n1 : ¬same f (52,52,104) := forbiddenTriple p 52 52 442 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

private theorem impossible26_39_104_364 (five : FiveBound) : ¬graph [26,39,104,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 115 19 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 113 29 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(26,39,65),(26,104,130)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,52,78) := forbiddenTriple p 26 52 468 (by decide +kernel)
  have n1 : ¬same f (52,52,104) := forbiddenTriple p 52 52 442 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

theorem row_26_39_104_182 : resolved [26,39,104,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,39,104,182]) (by decide +kernel)
    (impossible26_39_104_182 five)
  have h1 := mustFail pr sd (S:=[26,39,104,364]) (by decide +kernel)
    (impossible26_39_104_364 five)
  have h2 := mustFail pr sd (S:=[26,39,182,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,39,364,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,104,182,507]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,104,364,507]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,182,442,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,364,442,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,104,182,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,104,364,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[39,182,442,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[39,364,442,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[104,182,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[104,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[182,442,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[364,442,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 104 442 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_39_182_195 (five : FiveBound) : ¬graph [26,39,182,195] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(26,195,221)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 2 113 29 [(26,182,208)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 149 11 [(39,195,234),(156,195,195)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,156,182) := forbiddenTriple p 26 156 364 (by decide +kernel)
  have n1 : ¬same f (26,208,234) := forbiddenTriple p 26 208 312 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

private theorem impossible26_39_195_364 (five : FiveBound) : ¬graph [26,39,195,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 113 29 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_26_39_182_195 : resolved [26,39,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,39,182,195]) (by decide +kernel)
    (impossible26_39_182_195 five)
  have h1 := mustFail pr sd (S:=[26,39,182,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,39,195,364]) (by decide +kernel)
    (impossible26_39_195_364 five)
  have h3 := mustFail pr sd (S:=[26,39,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,182,195,507]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,182,351,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,195,364,507]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,351,364,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,182,195,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,182,351,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[39,195,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[39,351,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,195,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,351,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[195,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[351,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_39_208_364 (five : FiveBound) : ¬graph [26,39,208,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(39,208,247)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(26,39,65)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 437 5 [(26,208,234),(130,208,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (65,65,130) := forbiddenTriple p 65 65 416 (by decide +kernel)
  have n1 : ¬same f (65,234,247) := forbiddenTriple p 65 234 247 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

theorem row_26_39_182_208 : resolved [26,39,182,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,39,182,338]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,39,208,364]) (by decide +kernel)
    (impossible26_39_208_364 five)
  have h2 := mustFail pr sd (S:=[26,182,338,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,208,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,182,208,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[39,208,364,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,338,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,208,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[208,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[338,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 182 (by decide)
  have f1 := forbidden pr 26 338 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 39 507 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 338 (by decide)
  have f7 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_39_182_312 (five : FiveBound) : ¬graph [26,39,182,312] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(39,195,234)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 113 29 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,234,234) := forbiddenTriple p 78 234 234 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

private theorem impossible26_39_312_364 (five : FiveBound) : ¬graph [26,39,312,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(39,195,234)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 113 29 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,234,234) := forbiddenTriple p 78 234 234 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_26_39_182_234 : resolved [26,39,182,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,39,182,234]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,39,182,312]) (by decide +kernel)
    (impossible26_39_182_312 five)
  have h2 := mustFail pr sd (S:=[26,39,234,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,39,312,364]) (by decide +kernel)
    (impossible26_39_312_364 five)
  have h4 := mustFail pr sd (S:=[26,182,234,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,182,312,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,234,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,312,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,182,234,520]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,182,312,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[39,234,364,520]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[39,312,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,234,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,312,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[234,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[312,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_39_182_299 (five : FiveBound) : ¬graph [26,39,182,299] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(26,221,247)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,247,247) := forbiddenTriple p 52 247 247 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

private theorem impossible26_39_299_364 (five : FiveBound) : ¬graph [26,39,299,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 113 29 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_26_39_182_247 : resolved [26,39,182,247] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,39,182,247]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,39,182,299]) (by decide +kernel)
    (impossible26_39_182_299 five)
  have h2 := mustFail pr sd (S:=[26,39,247,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,39,299,364]) (by decide +kernel)
    (impossible26_39_299_364 five)
  have h4 := mustFail pr sd (S:=[26,182,247,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,182,299,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,247,364,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,299,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,182,247,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,182,299,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[39,247,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[39,299,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,247,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,299,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[247,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[299,364,507,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 247 299 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_26_78_104_182 : resolved [26,78,104,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,78,182,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,78,364,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,104,182,468]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,104,364,468]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,104,182,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,104,364,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[104,182,468,520]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,442,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[364,442,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 78 (by decide)
  have f1 := forbidden pr 26 442 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 78 442 (by decide)
  have f4 := forbidden pr 78 468 (by decide)
  have f5 := forbidden pr 104 364 (by decide)
  have f6 := forbidden pr 104 442 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_26_78_156_182 : resolved [26,78,156,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,78,182,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,78,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,156,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,182,390,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,182,390,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,364,390,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[156,182,468,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,390,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[364,390,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 156 (by decide)
  have f1 := forbidden pr 26 364 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 78 78 (by decide)
  have f4 := forbidden pr 78 468 (by decide)
  have f5 := forbidden pr 156 364 (by decide)
  have f6 := forbidden pr 156 390 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_78_182_195 (five : FiveBound) : ¬graph [26,78,182,195] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(156,195,195)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 113 29 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 437 5 [(26,78,104),(26,195,221)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,52,78) := forbiddenTriple p 26 52 468 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0
  grind only

private theorem impossible26_78_195_364 (five : FiveBound) : ¬graph [26,78,195,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(156,195,195)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 113 29 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 437 5 [(26,78,104),(26,195,221)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,52,78) := forbiddenTriple p 26 52 468 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0
  grind only

theorem row_26_78_182_195 : resolved [26,78,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,78,182,195]) (by decide +kernel)
    (impossible26_78_182_195 five)
  have h1 := mustFail pr sd (S:=[26,78,182,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,78,195,364]) (by decide +kernel)
    (impossible26_78_195_364 five)
  have h3 := mustFail pr sd (S:=[26,78,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,182,195,468]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,182,351,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,195,364,468]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,351,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[78,182,195,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[78,182,351,520]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[78,195,364,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[78,351,364,520]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,195,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,351,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[195,364,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[351,364,468,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 78 468 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_91_156_364 (five : FiveBound) : ¬graph [26,91,156,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(26,91,117)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 113 29 [(91,156,247)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (117,117,234) := forbiddenTriple p 117 117 312 (by decide +kernel)
  simp [same] at e0 e1 e2 n0
  grind only

theorem row_26_91_156_182 : resolved [26,91,156,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,91,156,364]) (by decide +kernel)
    (impossible26_91_156_364 five)
  have h1 := mustFail pr sd (S:=[26,91,182,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,156,364,455]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,182,390,455]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[91,156,182,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[91,364,390,520]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[156,182,455,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,390,455,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[364,390,455,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 156 (by decide)
  have f1 := forbidden pr 26 364 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 91 91 (by decide)
  have f4 := forbidden pr 91 455 (by decide)
  have f5 := forbidden pr 156 364 (by decide)
  have f6 := forbidden pr 156 390 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_156_299_364 (five : FiveBound) : ¬graph [26,156,299,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(26,221,247)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,247,247) := forbiddenTriple p 52 247 247 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_26_156_182_247 : resolved [26,156,182,247] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,156,247,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,156,299,364]) (by decide +kernel)
    (impossible26_156_299_364 five)
  have h2 := mustFail pr sd (S:=[26,182,247,390]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,182,299,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,182,247,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[156,182,299,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,247,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,299,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[247,364,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[299,364,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 156 (by decide)
  have f1 := forbidden pr 26 364 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 156 364 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f7 := forbidden pr 247 299 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_26_169_182_195 : resolved [26,169,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,169,182,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,169,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,182,195,377]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,195,364,377]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[169,182,195,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[169,195,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,351,377,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[195,364,377,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[351,364,377,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 169 (by decide)
  have f1 := forbidden pr 26 351 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 169 351 (by decide)
  have f4 := forbidden pr 169 377 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 182 195 (by decide)
  have f8 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_182_195_247 (five : FiveBound) : ¬graph [26,182,195,247] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(26,26,52)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 113 29 [(52,247,247)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 437 5 [(26,195,221),(104,195,247)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,221,247) := forbiddenTriple p 26 221 299 (by decide +kernel)
  have n1 : ¬same f (52,52,104) := forbiddenTriple p 52 52 442 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

private theorem impossible26_195_247_364 (five : FiveBound) : ¬graph [26,195,247,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 113 29 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_26_182_195_247 : resolved [26,182,195,247] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,182,195,247]) (by decide +kernel)
    (impossible26_182_195_247 five)
  have h1 := mustFail pr sd (S:=[26,182,195,299]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,182,247,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,182,299,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,195,247,364]) (by decide +kernel)
    (impossible26_195_247_364 five)
  have h5 := mustFail pr sd (S:=[26,195,299,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,247,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,299,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,247,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,195,299,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,247,351,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,299,351,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[195,247,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[195,299,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[247,351,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[299,351,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 195 351 (by decide)
  have f4 := forbidden pr 247 299 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_208_234_364 (five : FiveBound) : ¬graph [26,208,234,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(104,208,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (104,104,208) := forbiddenTriple p 104 104 338 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_26_182_208_234 : resolved [26,182,208,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,182,208,312]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[26,182,234,338]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,208,234,364]) (by decide +kernel)
    (impossible26_208_234_364 five)
  have h3 := mustFail pr sd (S:=[26,208,312,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,208,234,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,312,338,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[208,234,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[234,338,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[312,338,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 208 (by decide)
  have f1 := forbidden pr 26 312 (by decide)
  have f2 := forbidden pr 26 338 (by decide)
  have f3 := forbidden pr 26 520 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 338 (by decide)
  have f7 := forbidden pr 208 312 (by decide)
  have f8 := forbidden pr 208 338 (by decide)
  have f9 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible26_182_234_247 (five : FiveBound) : ¬graph [26,182,234,247] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 257 17 [(26,234,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,260,260) := forbiddenTriple p 26 260 260 (by decide +kernel)
  simp [same] at e0 n0
  grind only

private theorem impossible26_234_247_364 (five : FiveBound) : ¬graph [26,234,247,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 257 17 [(26,234,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,260,260) := forbiddenTriple p 26 260 260 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_26_182_234_247 : resolved [26,182,234,247] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[26,182,234,247]) (by decide +kernel)
    (impossible26_182_234_247 five)
  have h1 := mustFail pr sd (S:=[26,182,234,299]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,182,247,312]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,182,299,312]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,234,247,364]) (by decide +kernel)
    (impossible26_234_247_364 five)
  have h5 := mustFail pr sd (S:=[26,234,299,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[26,247,312,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,299,312,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,234,247,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,234,299,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,247,312,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,299,312,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[234,247,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[234,299,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[247,312,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[299,312,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 234 312 (by decide)
  have f4 := forbidden pr 247 299 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible35_217_252_364 (five : FiveBound) : ¬graph [35,217,252,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 437 5 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_35_182_217_252 : resolved [35,182,217,252] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[35,182,217,294]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[35,182,252,329]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[35,217,252,364]) (by decide +kernel)
    (impossible35_217_252_364 five)
  have h3 := mustFail pr sd (S:=[35,217,294,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,217,252,511]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,294,329,511]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[217,252,364,511]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[252,329,364,511]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[294,329,364,511]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 35 217 (by decide)
  have f1 := forbidden pr 35 294 (by decide)
  have f2 := forbidden pr 35 329 (by decide)
  have f3 := forbidden pr 35 511 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 329 (by decide)
  have f7 := forbidden pr 217 294 (by decide)
  have f8 := forbidden pr 217 329 (by decide)
  have f9 := forbidden pr 252 294 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_39_78_182_195 : resolved [39,78,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,182,195,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[39,182,351,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,195,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,351,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,182,195,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,182,351,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[78,195,364,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[78,351,364,507]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,468,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,351,468,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[195,364,468,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[351,364,468,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 39 (by decide)
  have f1 := forbidden pr 39 507 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_39_117_156_182 : resolved [39,117,156,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,117,182,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[39,117,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,156,182,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,156,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[117,156,182,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[117,156,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[156,182,429,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[156,364,429,507]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,390,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[364,390,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 117 (by decide)
  have f1 := forbidden pr 39 390 (by decide)
  have f2 := forbidden pr 39 507 (by decide)
  have f3 := forbidden pr 117 390 (by decide)
  have f4 := forbidden pr 117 429 (by decide)
  have f5 := forbidden pr 156 390 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_117_182_312 (five : FiveBound) : ¬graph [39,117,182,312] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 257 17 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible39_117_312_364 (five : FiveBound) : ¬graph [39,117,312,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_39_117_182_234 : resolved [39,117,182,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,117,182,312]) (by decide +kernel)
    (impossible39_117_182_312 five)
  have h1 := mustFail pr sd (S:=[39,117,312,364]) (by decide +kernel)
    (impossible39_117_312_364 five)
  have h2 := mustFail pr sd (S:=[39,182,234,429]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,182,312,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,234,364,429]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[39,312,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[117,182,312,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[117,312,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,234,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,312,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[234,364,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[312,364,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 117 117 (by decide)
  have f2 := forbidden pr 117 429 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_117_182_260 (five : FiveBound) : ¬graph [39,117,182,260] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(39,247,260)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 2 437 5 [(104,182,260)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 1 1 [(39,39,78),(39,117,156)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,104,182) := forbiddenTriple p 78 104 364 (by decide +kernel)
  have n1 : ¬same f (104,156,260) := forbiddenTriple p 104 156 286 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

private theorem impossible39_117_260_364 (five : FiveBound) : ¬graph [39,117,260,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 437 5 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_39_117_182_260 : resolved [39,117,182,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,117,182,260]) (by decide +kernel)
    (impossible39_117_182_260 five)
  have h1 := mustFail pr sd (S:=[39,117,182,286]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,117,260,364]) (by decide +kernel)
    (impossible39_117_260_364 five)
  have h3 := mustFail pr sd (S:=[39,117,286,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,182,260,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[39,182,286,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,260,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,286,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[117,182,260,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,182,286,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[117,260,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[117,286,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,260,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,286,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[260,364,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[286,364,429,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 117 429 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_156_182_234 (five : FiveBound) : ¬graph [39,156,182,234] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 149 11 [(39,156,195),(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,78,156) := forbiddenTriple p 78 78 390 (by decide +kernel)
  have n1 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 e1 n0 n1
  grind only

private theorem impossible39_156_234_364 (five : FiveBound) : ¬graph [39,156,234,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 149 11 [(39,156,195),(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,78,156) := forbiddenTriple p 78 78 390 (by decide +kernel)
  have n1 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 e1 n0 n1
  grind only

theorem row_39_156_182_234 : resolved [39,156,182,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,156,182,234]) (by decide +kernel)
    (impossible39_156_182_234 five)
  have h1 := mustFail pr sd (S:=[39,156,234,364]) (by decide +kernel)
    (impossible39_156_234_364 five)
  have h2 := mustFail pr sd (S:=[39,182,234,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,182,312,390]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,234,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[39,312,364,390]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[156,182,234,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[156,234,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,234,390,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,312,390,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[234,364,390,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[312,364,390,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 156 156 (by decide)
  have f2 := forbidden pr 156 390 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_182_195_208 (five : FiveBound) : ¬graph [39,182,195,208] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible39_195_208_364 (five : FiveBound) : ¬graph [39,195,208,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_39_182_195_208 : resolved [39,182,195,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,182,195,208]) (by decide +kernel)
    (impossible39_182_195_208 five)
  have h1 := mustFail pr sd (S:=[39,182,195,338]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,182,208,351]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,182,338,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,195,208,364]) (by decide +kernel)
    (impossible39_195_208_364 five)
  have h5 := mustFail pr sd (S:=[39,195,338,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,208,351,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,338,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,208,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,195,338,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,208,351,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,338,351,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[195,208,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[195,338,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[208,351,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[338,351,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 195 351 (by decide)
  have f4 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_182_234_351 (five : FiveBound) : ¬graph [39,182,234,351] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(39,156,195)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 n0
  grind only

private theorem impossible39_234_351_364 (five : FiveBound) : ¬graph [39,234,351,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(39,156,195)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_39_182_195_234 : resolved [39,182,195,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,182,195,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[39,182,234,351]) (by decide +kernel)
    (impossible39_182_234_351 five)
  have h2 := mustFail pr sd (S:=[39,195,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,234,351,364]) (by decide +kernel)
    (impossible39_234_351_364 five)
  have h4 := mustFail pr sd (S:=[182,195,234,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,234,351,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,312,351,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[195,234,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[234,351,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[312,351,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 195 (by decide)
  have f1 := forbidden pr 39 312 (by decide)
  have f2 := forbidden pr 39 507 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 195 312 (by decide)
  have f6 := forbidden pr 195 351 (by decide)
  have f7 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_182_208_312 (five : FiveBound) : ¬graph [39,182,208,312] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(39,195,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,234,234) := forbiddenTriple p 78 234 234 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

private theorem impossible39_208_312_364 (five : FiveBound) : ¬graph [39,208,312,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(39,195,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,234,234) := forbiddenTriple p 78 234 234 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_39_182_208_234 : resolved [39,182,208,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,182,208,234]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[39,182,208,312]) (by decide +kernel)
    (impossible39_182_208_312 five)
  have h2 := mustFail pr sd (S:=[39,182,234,338]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,182,312,338]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,208,234,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[39,208,312,364]) (by decide +kernel)
    (impossible39_208_312_364 five)
  have h6 := mustFail pr sd (S:=[39,234,338,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,312,338,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,208,234,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,208,312,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,234,338,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,312,338,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[208,234,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[208,312,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[234,338,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[312,338,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 208 338 (by decide)
  have f4 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_221_260_364 (five : FiveBound) : ¬graph [39,221,260,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 437 5 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_39_182_221_260 : resolved [39,182,221,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,182,221,286]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[39,182,260,325]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,221,260,364]) (by decide +kernel)
    (impossible39_221_260_364 five)
  have h3 := mustFail pr sd (S:=[39,221,286,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,221,260,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,286,325,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[221,260,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[260,325,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[286,325,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 221 (by decide)
  have f1 := forbidden pr 39 286 (by decide)
  have f2 := forbidden pr 39 325 (by decide)
  have f3 := forbidden pr 39 507 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 325 (by decide)
  have f7 := forbidden pr 221 286 (by decide)
  have f8 := forbidden pr 221 325 (by decide)
  have f9 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_182_234_260 (five : FiveBound) : ¬graph [39,182,234,260] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(26,260,260)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 149 11 [(39,247,260),(52,234,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,26,52) := forbiddenTriple p 26 26 494 (by decide +kernel)
  have n1 : ¬same f (26,234,260) := forbiddenTriple p 26 234 286 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0 n1
  grind only

private theorem impossible39_234_260_364 (five : FiveBound) : ¬graph [39,234,260,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(39,39,78)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(26,260,260)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 149 11 [(39,247,260),(52,234,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,26,52) := forbiddenTriple p 26 26 494 (by decide +kernel)
  have n1 : ¬same f (26,234,260) := forbiddenTriple p 26 234 286 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0 n1
  grind only

theorem row_39_182_234_260 : resolved [39,182,234,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[39,182,234,260]) (by decide +kernel)
    (impossible39_182_234_260 five)
  have h1 := mustFail pr sd (S:=[39,182,234,286]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,182,260,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[39,182,286,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,234,260,364]) (by decide +kernel)
    (impossible39_234_260_364 five)
  have h5 := mustFail pr sd (S:=[39,234,286,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,260,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,286,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,234,260,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,234,286,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,260,312,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,286,312,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[234,260,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[234,286,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[260,312,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[286,312,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 234 312 (by decide)
  have f4 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_52_65_117_182 : resolved [52,65,117,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,65,182,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[52,65,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,117,182,481]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[52,117,364,481]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[65,117,182,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[65,117,364,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[117,182,481,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,429,481,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[364,429,481,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 65 (by decide)
  have f1 := forbidden pr 52 429 (by decide)
  have f2 := forbidden pr 52 494 (by decide)
  have f3 := forbidden pr 65 429 (by decide)
  have f4 := forbidden pr 65 481 (by decide)
  have f5 := forbidden pr 117 364 (by decide)
  have f6 := forbidden pr 117 429 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible52_117_156_182 (five : FiveBound) : ¬graph [52,117,156,182] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(52,52,104)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(117,117,234)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 113 29 [(52,117,169),(52,156,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,104,156) := forbiddenTriple p 52 104 390 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0
  grind only

private theorem impossible52_117_156_364 (five : FiveBound) : ¬graph [52,117,156,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(52,52,104)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(117,117,234)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 113 29 [(52,117,169),(52,156,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,104,156) := forbiddenTriple p 52 104 390 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0
  grind only

theorem row_52_117_156_182 : resolved [52,117,156,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,117,156,182]) (by decide +kernel)
    (impossible52_117_156_182 five)
  have h1 := mustFail pr sd (S:=[52,117,156,364]) (by decide +kernel)
    (impossible52_117_156_364 five)
  have h2 := mustFail pr sd (S:=[52,117,182,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[52,117,364,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[52,156,182,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[52,156,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[52,182,390,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[52,364,390,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[117,156,182,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,156,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[117,182,390,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[117,364,390,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[156,182,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[156,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[182,390,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[364,390,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 494 (by decide)
  have f1 := forbidden pr 117 429 (by decide)
  have f2 := forbidden pr 156 390 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible52_117_182_195 (five : FiveBound) : ¬graph [52,117,182,195] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 257 17 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible52_117_195_364 (five : FiveBound) : ¬graph [52,117,195,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 113 29 [(52,117,169)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 2 257 17 [(52,130,182)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 437 5 [(117,117,234),(117,195,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,182,234) := forbiddenTriple p 52 182 312 (by decide +kernel)
  simp [same] at e0 e1 e2 n0
  grind only

theorem row_52_117_182_195 : resolved [52,117,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,117,182,195]) (by decide +kernel)
    (impossible52_117_182_195 five)
  have h1 := mustFail pr sd (S:=[52,117,182,351]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,117,195,364]) (by decide +kernel)
    (impossible52_117_195_364 five)
  have h3 := mustFail pr sd (S:=[52,117,351,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[52,182,195,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[52,182,351,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[52,195,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[52,351,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[117,182,195,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,182,351,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[117,195,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[117,351,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,195,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,351,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[195,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[351,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 494 (by decide)
  have f1 := forbidden pr 117 429 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible52_117_182_221 (five : FiveBound) : ¬graph [52,117,182,221] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 257 17 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible52_117_221_364 (five : FiveBound) : ¬graph [52,117,221,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(52,52,104)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(104,221,221)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 113 29 [(52,117,169),(117,208,221)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,169,221) := forbiddenTriple p 52 169 325 (by decide +kernel)
  have n1 : ¬same f (104,104,208) := forbiddenTriple p 104 104 338 (by decide +kernel)
  simp [same] at e0 e1 e2 n0 n1
  grind only

theorem row_52_117_182_221 : resolved [52,117,182,221] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,117,182,221]) (by decide +kernel)
    (impossible52_117_182_221 five)
  have h1 := mustFail pr sd (S:=[52,117,182,325]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,117,221,364]) (by decide +kernel)
    (impossible52_117_221_364 five)
  have h3 := mustFail pr sd (S:=[52,117,325,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[52,182,221,429]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[52,182,325,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[52,221,364,429]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[52,325,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[117,182,221,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,182,325,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[117,221,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[117,325,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,221,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[182,325,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[221,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[325,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 494 (by decide)
  have f1 := forbidden pr 117 429 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 221 325 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_52_156_182_208 : resolved [52,156,182,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,156,182,338]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[52,156,338,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,182,208,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[52,208,364,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,182,208,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[156,208,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,338,390,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[208,364,390,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[338,364,390,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 156 (by decide)
  have f1 := forbidden pr 52 338 (by decide)
  have f2 := forbidden pr 52 494 (by decide)
  have f3 := forbidden pr 156 338 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 182 208 (by decide)
  have f8 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible52_156_234_364 (five : FiveBound) : ¬graph [52,156,234,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(52,52,104)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 113 29 [(52,156,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (52,104,156) := forbiddenTriple p 52 104 390 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_52_156_182_234 : resolved [52,156,182,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,156,182,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[52,156,234,364]) (by decide +kernel)
    (impossible52_156_234_364 five)
  have h2 := mustFail pr sd (S:=[52,182,312,390]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[52,234,364,390]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,182,234,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[156,234,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,234,390,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[234,364,390,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[312,364,390,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 182 (by decide)
  have f1 := forbidden pr 52 312 (by decide)
  have f2 := forbidden pr 52 494 (by decide)
  have f3 := forbidden pr 156 156 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 182 312 (by decide)
  have f8 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible52_234_286_364 (five : FiveBound) : ¬graph [52,234,286,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 257 17 [(26,234,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (26,260,260) := forbiddenTriple p 26 260 260 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_52_182_234_260 : resolved [52,182,234,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[52,182,234,260]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[52,182,286,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,234,260,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[52,234,286,364]) (by decide +kernel)
    (impossible52_234_286_364 five)
  have h4 := mustFail pr sd (S:=[182,234,286,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,260,312,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[234,286,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[260,312,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[286,312,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 234 (by decide)
  have f1 := forbidden pr 52 260 (by decide)
  have f2 := forbidden pr 52 312 (by decide)
  have f3 := forbidden pr 52 494 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 312 (by decide)
  have f7 := forbidden pr 234 260 (by decide)
  have f8 := forbidden pr 234 312 (by decide)
  have f9 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible56_189_238_364 (five : FiveBound) : ¬graph [56,189,238,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(119,189,238)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (119,119,238) := forbiddenTriple p 119 119 308 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_56_182_189_238 : resolved [56,182,189,238] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[56,182,189,308]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[56,182,308,357]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[56,189,238,364]) (by decide +kernel)
    (impossible56_189_238_364 five)
  have h3 := mustFail pr sd (S:=[56,238,357,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,189,238,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,238,357,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[189,238,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[189,308,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[238,357,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[308,357,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 56 182 (by decide)
  have f1 := forbidden pr 56 308 (by decide)
  have f2 := forbidden pr 56 490 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 308 (by decide)
  have f6 := forbidden pr 189 357 (by decide)
  have f7 := forbidden pr 238 308 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_63_105_168_182 : resolved [63,105,168,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[63,105,182,378]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[63,105,364,378]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[63,168,182,441]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[63,168,364,441]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[105,168,182,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[105,168,364,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[168,182,441,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[168,364,441,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,378,441,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[364,378,441,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 63 105 (by decide)
  have f1 := forbidden pr 63 378 (by decide)
  have f2 := forbidden pr 63 483 (by decide)
  have f3 := forbidden pr 105 378 (by decide)
  have f4 := forbidden pr 105 441 (by decide)
  have f5 := forbidden pr 168 378 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_63_147_182_210 : resolved [63,147,182,210] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[63,147,182,336]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[63,147,336,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[63,182,210,399]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[63,210,364,399]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[147,182,210,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[147,210,364,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,210,399,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,336,399,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[210,364,399,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[336,364,399,483]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 63 147 (by decide)
  have f1 := forbidden pr 63 336 (by decide)
  have f2 := forbidden pr 63 483 (by decide)
  have f3 := forbidden pr 147 336 (by decide)
  have f4 := forbidden pr 147 399 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f7 := forbidden pr 210 336 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible65_78_247_364 (five : FiveBound) : ¬graph [65,78,247,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(78,221,247)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(65,78,143)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,143,221) := forbiddenTriple p 78 143 325 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_65_78_182_247 : resolved [65,78,182,247] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[65,78,182,299]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[65,78,247,364]) (by decide +kernel)
    (impossible65_78_247_364 five)
  have h2 := mustFail pr sd (S:=[65,182,299,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[65,247,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,182,247,481]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,247,364,481]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[78,299,364,481]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,247,468,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[247,364,468,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[299,364,468,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 65 182 (by decide)
  have f1 := forbidden pr 65 299 (by decide)
  have f2 := forbidden pr 65 481 (by decide)
  have f3 := forbidden pr 78 468 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 299 (by decide)
  have f7 := forbidden pr 247 299 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_65_130_182_195 : resolved [65,130,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[65,130,182,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[65,130,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[65,182,195,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[65,195,364,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[130,182,195,481]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[130,195,364,481]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,195,416,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,351,416,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[195,364,416,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[351,364,416,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 65 65 (by decide)
  have f1 := forbidden pr 65 351 (by decide)
  have f2 := forbidden pr 65 481 (by decide)
  have f3 := forbidden pr 130 351 (by decide)
  have f4 := forbidden pr 130 416 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f7 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible65_182_195_208 (five : FiveBound) : ¬graph [65,182,195,208] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible65_195_208_364 (five : FiveBound) : ¬graph [65,195,208,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_65_182_195_208 : resolved [65,182,195,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[65,182,195,208]) (by decide +kernel)
    (impossible65_182_195_208 five)
  have h1 := mustFail pr sd (S:=[65,182,195,338]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[65,182,208,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[65,182,338,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[65,195,208,364]) (by decide +kernel)
    (impossible65_195_208_364 five)
  have h5 := mustFail pr sd (S:=[65,195,338,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[65,208,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[65,338,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,208,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,195,338,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,208,351,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,338,351,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[195,208,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[195,338,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[208,351,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[338,351,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 65 481 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 195 351 (by decide)
  have f4 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible65_182_208_234 (five : FiveBound) : ¬graph [65,182,208,234] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(104,208,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (104,104,208) := forbiddenTriple p 104 104 338 (by decide +kernel)
  simp [same] at e0 n0
  grind only

private theorem impossible65_208_234_364 (five : FiveBound) : ¬graph [65,208,234,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 149 11 [(104,208,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (104,104,208) := forbiddenTriple p 104 104 338 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_65_182_208_234 : resolved [65,182,208,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[65,182,208,234]) (by decide +kernel)
    (impossible65_182_208_234 five)
  have h1 := mustFail pr sd (S:=[65,182,208,312]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[65,182,234,338]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[65,182,312,338]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[65,208,234,364]) (by decide +kernel)
    (impossible65_208_234_364 five)
  have h5 := mustFail pr sd (S:=[65,208,312,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[65,234,338,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[65,312,338,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,208,234,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,208,312,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,234,338,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,312,338,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[208,234,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[208,312,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[234,338,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[312,338,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 65 481 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 208 338 (by decide)
  have f4 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_91_104_364 (five : FiveBound) : ¬graph [78,91,104,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(91,104,195)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 115 19 [(78,91,169)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 e1 e2 n0
  grind only

theorem row_78_91_104_182 : resolved [78,91,104,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,91,104,364]) (by decide +kernel)
    (impossible78_91_104_364 five)
  have h1 := mustFail pr sd (S:=[78,91,182,442]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,104,364,455]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,442,455]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[91,104,182,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[91,364,442,468]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[104,182,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,442,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[364,442,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 104 (by decide)
  have f1 := forbidden pr 78 364 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 91 91 (by decide)
  have f4 := forbidden pr 91 455 (by decide)
  have f5 := forbidden pr 104 364 (by decide)
  have f6 := forbidden pr 104 442 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_91_351_364 (five : FiveBound) : ¬graph [78,91,351,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 149 11 [(91,104,195)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 115 19 [(78,91,169),(78,117,195)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 e1 e2 n0
  grind only

theorem row_78_91_182_195 : resolved [78,91,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,91,195,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,91,351,364]) (by decide +kernel)
    (impossible78_91_351_364 five)
  have h2 := mustFail pr sd (S:=[78,182,195,455]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,351,455]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,195,364,455]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,351,364,455]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[91,195,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[91,351,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,351,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[195,364,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[351,364,455,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 468 (by decide)
  have f1 := forbidden pr 91 91 (by decide)
  have f2 := forbidden pr 91 455 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_104_364_377 (five : FiveBound) : ¬graph [78,104,364,377] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(104,104,208)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(65,104,169)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (169,169,208) := forbiddenTriple p 169 169 208 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_78_104_169_182 : resolved [78,104,169,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,104,169,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,104,364,377]) (by decide +kernel)
    (impossible78_104_364_377 five)
  have h2 := mustFail pr sd (S:=[78,169,182,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,377,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[104,169,182,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[104,182,377,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[169,182,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[169,364,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,377,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[364,377,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 104 (by decide)
  have f1 := forbidden pr 78 364 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 104 364 (by decide)
  have f4 := forbidden pr 104 442 (by decide)
  have f5 := forbidden pr 169 377 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_104_351_364 (five : FiveBound) : ¬graph [78,104,351,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(78,117,195)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (156,195,195) := forbiddenTriple p 156 195 195 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_78_104_182_195 : resolved [78,104,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,104,195,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,104,351,364]) (by decide +kernel)
    (impossible78_104_351_364 five)
  have h2 := mustFail pr sd (S:=[78,182,195,442]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,351,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[104,182,195,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[104,182,351,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,195,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,351,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[195,364,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[351,364,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 104 (by decide)
  have f1 := forbidden pr 78 364 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 104 364 (by decide)
  have f4 := forbidden pr 104 442 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f7 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible117_156_182_468 (five : FiveBound) : ¬graph [117,156,182,468] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 149 11 [(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

private theorem impossible117_156_364_468 (five : FiveBound) : ¬graph [117,156,364,468] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 149 11 [(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_78_117_156_182 : resolved [78,117,156,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,117,182,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,117,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,390,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,364,390,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[117,156,182,468]) (by decide +kernel)
    (impossible117_156_182_468 five)
  have h5 := mustFail pr sd (S:=[117,156,364,468]) (by decide +kernel)
    (impossible117_156_364_468 five)
  have h6 := mustFail pr sd (S:=[117,182,390,468]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[117,364,390,468]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[156,182,429,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[156,364,429,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,390,429,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[364,390,429,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 78 (by decide)
  have f1 := forbidden pr 78 468 (by decide)
  have f2 := forbidden pr 117 429 (by decide)
  have f3 := forbidden pr 156 390 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_78_117_182_195 : resolved [78,117,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,117,182,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,117,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,195,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,195,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[117,182,195,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[117,195,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,195,429,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,351,429,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[195,364,429,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[351,364,429,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 117 (by decide)
  have f1 := forbidden pr 78 351 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 117 351 (by decide)
  have f4 := forbidden pr 117 429 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f7 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_130_143_182 (five : FiveBound) : ¬graph [78,130,143,182] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(78,130,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (130,208,208) := forbiddenTriple p 130 208 208 (by decide +kernel)
  simp [same] at e0 n0
  grind only

private theorem impossible78_130_143_364 (five : FiveBound) : ¬graph [78,130,143,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(78,130,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (130,208,208) := forbiddenTriple p 130 208 208 (by decide +kernel)
  simp [same] at e0 n0
  grind only

theorem row_78_130_143_182 : resolved [78,130,143,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,130,143,182]) (by decide +kernel)
    (impossible78_130_143_182 five)
  have h1 := mustFail pr sd (S:=[78,130,143,364]) (by decide +kernel)
    (impossible78_130_143_364 five)
  have h2 := mustFail pr sd (S:=[78,130,182,403]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,130,364,403]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,143,182,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,143,364,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[78,182,403,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[78,364,403,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[130,143,182,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[130,143,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[130,182,403,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[130,364,403,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[143,182,416,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[143,364,416,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[182,403,416,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[364,403,416,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 468 (by decide)
  have f1 := forbidden pr 130 416 (by decide)
  have f2 := forbidden pr 143 403 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_78_143_182_221 : resolved [78,143,182,221] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,143,182,325]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,143,325,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,221,403]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,221,364,403]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[143,182,221,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[143,221,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,325,403,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[221,364,403,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[325,364,403,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 143 (by decide)
  have f1 := forbidden pr 78 325 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 143 325 (by decide)
  have f4 := forbidden pr 143 403 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 182 221 (by decide)
  have f8 := forbidden pr 221 325 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem row_78_156_182_208 : resolved [78,156,182,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,182,208,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,182,338,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,208,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,338,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,182,208,468]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[156,338,364,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,338,390,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[208,364,390,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[338,364,390,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 78 (by decide)
  have f1 := forbidden pr 78 468 (by decide)
  have f2 := forbidden pr 156 182 (by decide)
  have f3 := forbidden pr 156 208 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 182 208 (by decide)
  have f8 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible156_182_234_468 (five : FiveBound) : ¬graph [156,182,234,468] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

private theorem impossible156_234_364_468 (five : FiveBound) : ¬graph [156,234,364,468] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_78_156_182_234 : resolved [78,156,182,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,156,182,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,156,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,234,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,234,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[156,182,234,468]) (by decide +kernel)
    (impossible156_182_234_468 five)
  have h5 := mustFail pr sd (S:=[156,234,364,468]) (by decide +kernel)
    (impossible156_234_364_468 five)
  have h6 := mustFail pr sd (S:=[182,312,390,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[312,364,390,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 78 (by decide)
  have f1 := forbidden pr 78 312 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 156 156 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f7 := forbidden pr 234 234 (by decide)
  have f8 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_182_195_208 (five : FiveBound) : ¬graph [78,182,195,208] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(130,208,208)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(156,195,195)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 115 19 [(78,208,260),(143,195,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,130,208) := forbiddenTriple p 78 130 338 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0
  grind only

private theorem impossible78_195_208_364 (five : FiveBound) : ¬graph [78,195,208,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(130,208,208)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 257 17 [(156,195,195)] (by decide) (by decide) (by decide +kernel)
  have e3 := demands p five 1 115 19 [(78,208,260),(143,195,208)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,130,208) := forbiddenTriple p 78 130 338 (by decide +kernel)
  simp [same] at e0 e1 e2 e3 n0
  grind only

theorem row_78_182_195_208 : resolved [78,182,195,208] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,182,195,208]) (by decide +kernel)
    (impossible78_182_195_208 five)
  have h1 := mustFail pr sd (S:=[78,182,195,338]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,208,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,338,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,195,208,364]) (by decide +kernel)
    (impossible78_195_208_364 five)
  have h5 := mustFail pr sd (S:=[78,195,338,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[78,208,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[78,338,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,208,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,195,338,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,208,351,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,338,351,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[195,208,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[195,338,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h14 := mustFail pr sd (S:=[208,351,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h15 := mustFail pr sd (S:=[338,351,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 468 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 195 351 (by decide)
  have f4 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_182_195_234 (five : FiveBound) : ¬graph [78,182,195,234] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234),(117,195,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  have n1 : ¬same f (117,117,234) := forbiddenTriple p 117 117 312 (by decide +kernel)
  simp [same] at e0 e1 n0 n1
  grind only

private theorem impossible78_195_234_364 (five : FiveBound) : ¬graph [78,195,234,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234),(117,195,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  have n1 : ¬same f (117,117,234) := forbiddenTriple p 117 117 312 (by decide +kernel)
  simp [same] at e0 e1 n0 n1
  grind only

theorem row_78_182_195_234 : resolved [78,182,195,234] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,182,195,234]) (by decide +kernel)
    (impossible78_182_195_234 five)
  have h1 := mustFail pr sd (S:=[78,182,195,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,182,234,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,182,312,351]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,195,234,364]) (by decide +kernel)
    (impossible78_195_234_364 five)
  have h5 := mustFail pr sd (S:=[78,195,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[78,234,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[78,312,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[182,195,312,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[182,312,351,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[195,312,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[312,351,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 468 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 195 351 (by decide)
  have f4 := forbidden pr 234 234 (by decide)
  have f5 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible78_234_260_364 (five : FiveBound) : ¬graph [78,234,260,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(78,78,156)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 437 5 [(78,234,234)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (78,156,234) := forbiddenTriple p 78 156 312 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only

theorem row_78_182_234_260 : resolved [78,182,234,260] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[78,182,234,286]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,182,286,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[78,234,260,364]) (by decide +kernel)
    (impossible78_234_260_364 five)
  have h3 := mustFail pr sd (S:=[78,234,286,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,260,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,234,260,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,260,312,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[260,312,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[286,312,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 182 (by decide)
  have f1 := forbidden pr 78 286 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 286 (by decide)
  have f6 := forbidden pr 234 234 (by decide)
  have f7 := forbidden pr 234 312 (by decide)
  have f8 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible91_156_364_429 (five : FiveBound) : ¬graph [91,156,364,429] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 1 1 [(26,91,117)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 257 17 [(156,156,234)] (by decide) (by decide) (by decide +kernel)
  have e2 := demands p five 1 113 29 [(91,156,247)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (117,117,234) := forbiddenTriple p 117 117 312 (by decide +kernel)
  simp [same] at e0 e1 e2 n0
  grind only

theorem row_91_117_156_182 : resolved [91,117,156,182] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[91,117,156,364]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[91,117,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[91,156,364,429]) (by decide +kernel)
    (impossible91_156_364_429 five)
  have h3 := mustFail pr sd (S:=[91,364,390,429]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[117,156,182,455]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[117,156,364,455]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[117,182,390,455]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[117,364,390,455]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[156,182,429,455]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[156,364,429,455]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,390,429,455]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[364,390,429,455]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 91 91 (by decide)
  have f1 := forbidden pr 91 455 (by decide)
  have f2 := forbidden pr 117 429 (by decide)
  have f3 := forbidden pr 156 390 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible117_182_351_390 (five : FiveBound) : ¬graph [117,182,351,390] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

private theorem impossible117_351_364_390 (five : FiveBound) : ¬graph [117,351,364,390] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 2 1 1 [] (by decide) (by decide) (by decide +kernel)
  simp at e0

theorem row_117_156_182_195 : resolved [117,156,182,195] := by
  right
  intro five w pr sd
  have h0 := mustFail pr sd (S:=[117,156,182,195]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[117,156,182,351]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[117,156,195,364]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[117,156,351,364]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[117,182,351,390]) (by decide +kernel)
    (impossible117_182_351_390 five)
  have h5 := mustFail pr sd (S:=[117,351,364,390]) (by decide +kernel)
    (impossible117_351_364_390 five)
  have h6 := mustFail pr sd (S:=[156,182,195,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[156,182,351,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[156,195,364,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[156,351,364,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,351,390,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[351,364,390,429]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 117 429 (by decide)
  have f1 := forbidden pr 156 390 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 195 195 (by decide)
  have f5 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

end CyclicSchur.Four.Table

/-! Combine the checks on all 1,306 broad candidates with the three
graph arguments and the 18 entries passed on to the matrix. -/
namespace CyclicSchur.Four.Table
open Obstruction
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem row_13_130_182_234 : resolved [13,130,182,234] := .inl (by decide +kernel)
theorem row_14_182_196_231 : resolved [14,182,196,231] := .inl (by decide +kernel)
theorem row_26_130_182_195 : resolved [26,130,182,195] := .inl (by decide +kernel)
theorem row_26_156_182_208 : resolved [26,156,182,208] := .inl (by decide +kernel)
theorem row_26_156_182_221 : resolved [26,156,182,221] := .inl (by decide +kernel)
theorem row_26_182_195_208 : resolved [26,182,195,208] := .inl (by decide +kernel)
theorem row_39_78_182_234 : resolved [39,78,182,234] := .inr (fun five _ pr => four39 five pr)
theorem row_39_104_182_260 : resolved [39,104,182,260] := .inl (by decide +kernel)
theorem row_39_182_208_260 : resolved [39,182,208,260] := .inl (by decide +kernel)
theorem row_52_117_130_182 : resolved [52,117,130,182] := .inl (by decide +kernel)
theorem row_52_117_182_260 : resolved [52,117,182,260] := .inl (by decide +kernel)
theorem row_52_130_182_234 : resolved [52,130,182,234] := .inl (by decide +kernel)
theorem row_52_182_195_208 : resolved [52,182,195,208] := .inl (by decide +kernel)
theorem row_56_105_182_238 : resolved [56,105,182,238] := .inl (by decide +kernel)
theorem row_56_182_231_238 : resolved [56,182,231,238] := .inl (by decide +kernel)
theorem row_65_78_104_182 : resolved [65,78,104,182] := .inl (by decide +kernel)
theorem row_65_182_234_247 : resolved [65,182,234,247] := .inl (by decide +kernel)
theorem row_78_104_182_260 : resolved [78,104,182,260] := .inl (by decide +kernel)
theorem row_78_156_182_195 : resolved [78,156,182,195] := .inr (fun five _ pr => four78 five pr)
theorem row_78_182_247_260 : resolved [78,182,247,260] := .inl (by decide +kernel)
theorem row_117_156_182_234 : resolved [117,156,182,234] := .inr (fun five _ pr => four117 five pr)
theorem done273 : Finished t273 := .nil
theorem rest272 : Solved r272.i r272.keep :=
  Solved.nil
theorem done272 : Finished t272 := .cons (r:=r272) (t:=t273) rest272 done273
theorem rest271 : Solved r271.i r271.keep :=
  Solved.nil
theorem done271 : Finished t271 := .cons (r:=r271) (t:=t272) rest271 done272
theorem rest270 : Solved r270.i r270.keep :=
  Solved.nil
theorem done270 : Finished t270 := .cons (r:=r270) (t:=t271) rest270 done271
theorem rest269 : Solved r269.i r269.keep :=
  Solved.nil
theorem done269 : Finished t269 := .cons (r:=r269) (t:=t270) rest269 done270
theorem rest268 : Solved r268.i r268.keep :=
  Solved.nil
theorem done268 : Finished t268 := .cons (r:=r268) (t:=t269) rest268 done269
theorem rest267 : Solved r267.i r267.keep :=
  Solved.nil
theorem done267 : Finished t267 := .cons (r:=r267) (t:=t268) rest267 done268
theorem rest266 : Solved r266.i r266.keep :=
  Solved.nil
theorem done266 : Finished t266 := .cons (r:=r266) (t:=t267) rest266 done267
theorem rest265 : Solved r265.i r265.keep :=
  Solved.nil
theorem done265 : Finished t265 := .cons (r:=r265) (t:=t266) rest265 done266
theorem rest264 : Solved r264.i r264.keep :=
  Solved.nil
theorem done264 : Finished t264 := .cons (r:=r264) (t:=t265) rest264 done265
theorem rest263 : Solved r263.i r263.keep :=
  Solved.nil
theorem done263 : Finished t263 := .cons (r:=r263) (t:=t264) rest263 done264
theorem rest262 : Solved r262.i r262.keep :=
  Solved.nil
theorem done262 : Finished t262 := .cons (r:=r262) (t:=t263) rest262 done263
theorem rest261 : Solved r261.i r261.keep :=
  Solved.nil
theorem done261 : Finished t261 := .cons (r:=r261) (t:=t262) rest261 done262
theorem rest260 : Solved r260.i r260.keep :=
  Solved.nil
theorem done260 : Finished t260 := .cons (r:=r260) (t:=t261) rest260 done261
theorem rest259 : Solved r259.i r259.keep :=
  Solved.nil
theorem done259 : Finished t259 := .cons (r:=r259) (t:=t260) rest259 done260
theorem rest258 : Solved r258.i r258.keep :=
  Solved.nil
theorem done258 : Finished t258 := .cons (r:=r258) (t:=t259) rest258 done259
theorem rest257 : Solved r257.i r257.keep :=
  Solved.nil
theorem done257 : Finished t257 := .cons (r:=r257) (t:=t258) rest257 done258
theorem rest256 : Solved r256.i r256.keep :=
  Solved.nil
theorem done256 : Finished t256 := .cons (r:=r256) (t:=t257) rest256 done257
theorem rest255 : Solved r255.i r255.keep :=
  Solved.nil
theorem done255 : Finished t255 := .cons (r:=r255) (t:=t256) rest255 done256
theorem rest254 : Solved r254.i r254.keep :=
  Solved.nil
theorem done254 : Finished t254 := .cons (r:=r254) (t:=t255) rest254 done255
theorem rest253 : Solved r253.i r253.keep :=
  Solved.nil
theorem done253 : Finished t253 := .cons (r:=r253) (t:=t254) rest253 done254
theorem rest252 : Solved r252.i r252.keep :=
  Solved.nil
theorem done252 : Finished t252 := .cons (r:=r252) (t:=t253) rest252 done253
theorem rest251 : Solved r251.i r251.keep :=
  Solved.nil
theorem done251 : Finished t251 := .cons (r:=r251) (t:=t252) rest251 done252
theorem rest250 : Solved r250.i r250.keep :=
  Solved.nil
theorem done250 : Finished t250 := .cons (r:=r250) (t:=t251) rest250 done251
theorem rest249 : Solved r249.i r249.keep :=
  Solved.nil
theorem done249 : Finished t249 := .cons (r:=r249) (t:=t250) rest249 done250
theorem rest248 : Solved r248.i r248.keep :=
  Solved.nil
theorem done248 : Finished t248 := .cons (r:=r248) (t:=t249) rest248 done249
theorem rest247 : Solved r247.i r247.keep :=
  Solved.nil
theorem done247 : Finished t247 := .cons (r:=r247) (t:=t248) rest247 done248
theorem rest246 : Solved r246.i r246.keep :=
  Solved.nil
theorem done246 : Finished t246 := .cons (r:=r246) (t:=t247) rest246 done247
theorem rest245 : Solved r245.i r245.keep :=
  Solved.nil
theorem done245 : Finished t245 := .cons (r:=r245) (t:=t246) rest245 done246
theorem rest244 : Solved r244.i r244.keep :=
  Solved.nil
theorem done244 : Finished t244 := .cons (r:=r244) (t:=t245) rest244 done245
theorem rest243 : Solved r243.i r243.keep :=
  Solved.nil
theorem done243 : Finished t243 := .cons (r:=r243) (t:=t244) rest243 done244
theorem rest242 : Solved r242.i r242.keep :=
  Solved.nil
theorem done242 : Finished t242 := .cons (r:=r242) (t:=t243) rest242 done243
theorem rest241 : Solved r241.i r241.keep :=
  Solved.nil
theorem done241 : Finished t241 := .cons (r:=r241) (t:=t242) rest241 done242
theorem rest240 : Solved r240.i r240.keep :=
  Solved.nil
theorem done240 : Finished t240 := .cons (r:=r240) (t:=t241) rest240 done241
theorem rest239 : Solved r239.i r239.keep :=
  Solved.nil
theorem done239 : Finished t239 := .cons (r:=r239) (t:=t240) rest239 done240
theorem rest238 : Solved r238.i r238.keep :=
  Solved.nil
theorem done238 : Finished t238 := .cons (r:=r238) (t:=t239) rest238 done239
theorem rest237 : Solved r237.i r237.keep :=
  Solved.nil
theorem done237 : Finished t237 := .cons (r:=r237) (t:=t238) rest237 done238
theorem rest236 : Solved r236.i r236.keep :=
  Solved.nil
theorem done236 : Finished t236 := .cons (r:=r236) (t:=t237) rest236 done237
theorem rest235 : Solved r235.i r235.keep :=
  Solved.nil
theorem done235 : Finished t235 := .cons (r:=r235) (t:=t236) rest235 done236
theorem rest234 : Solved r234.i r234.keep :=
  Solved.nil
theorem done234 : Finished t234 := .cons (r:=r234) (t:=t235) rest234 done235
theorem rest233 : Solved r233.i r233.keep :=
  Solved.nil
theorem done233 : Finished t233 := .cons (r:=r233) (t:=t234) rest233 done234
theorem rest232 : Solved r232.i r232.keep :=
  Solved.nil
theorem done232 : Finished t232 := .cons (r:=r232) (t:=t233) rest232 done233
theorem rest231 : Solved r231.i r231.keep :=
  Solved.nil
theorem done231 : Finished t231 := .cons (r:=r231) (t:=t232) rest231 done232
theorem rest230 : Solved r230.i r230.keep :=
  Solved.nil
theorem done230 : Finished t230 := .cons (r:=r230) (t:=t231) rest230 done231
theorem rest229 : Solved r229.i r229.keep :=
  Solved.nil
theorem done229 : Finished t229 := .cons (r:=r229) (t:=t230) rest229 done230
theorem rest228 : Solved r228.i r228.keep :=
  Solved.nil
theorem done228 : Finished t228 := .cons (r:=r228) (t:=t229) rest228 done229
theorem rest227 : Solved r227.i r227.keep :=
  Solved.nil
theorem done227 : Finished t227 := .cons (r:=r227) (t:=t228) rest227 done228
theorem rest226 : Solved r226.i r226.keep :=
  Solved.nil
theorem done226 : Finished t226 := .cons (r:=r226) (t:=t227) rest226 done227
theorem rest225 : Solved r225.i r225.keep :=
  Solved.nil
theorem done225 : Finished t225 := .cons (r:=r225) (t:=t226) rest225 done226
theorem rest224 : Solved r224.i r224.keep :=
  Solved.nil
theorem done224 : Finished t224 := .cons (r:=r224) (t:=t225) rest224 done225
theorem rest223 : Solved r223.i r223.keep :=
  Solved.nil
theorem done223 : Finished t223 := .cons (r:=r223) (t:=t224) rest223 done224
theorem rest222 : Solved r222.i r222.keep :=
  Solved.nil
theorem done222 : Finished t222 := .cons (r:=r222) (t:=t223) rest222 done223
theorem rest221 : Solved r221.i r221.keep :=
  Solved.nil
theorem done221 : Finished t221 := .cons (r:=r221) (t:=t222) rest221 done222
theorem rest220 : Solved r220.i r220.keep :=
  Solved.nil
theorem done220 : Finished t220 := .cons (r:=r220) (t:=t221) rest220 done221
theorem rest219 : Solved r219.i r219.keep :=
  Solved.nil
theorem done219 : Finished t219 := .cons (r:=r219) (t:=t220) rest219 done220
theorem rest218 : Solved r218.i r218.keep :=
  Solved.nil
theorem done218 : Finished t218 := .cons (r:=r218) (t:=t219) rest218 done219
theorem rest217 : Solved r217.i r217.keep :=
  Solved.nil
theorem done217 : Finished t217 := .cons (r:=r217) (t:=t218) rest217 done218
theorem rest216 : Solved r216.i r216.keep :=
  Solved.nil
theorem done216 : Finished t216 := .cons (r:=r216) (t:=t217) rest216 done217
theorem rest215 : Solved r215.i r215.keep :=
  Solved.nil
theorem done215 : Finished t215 := .cons (r:=r215) (t:=t216) rest215 done216
theorem rest214 : Solved r214.i r214.keep :=
  Solved.nil
theorem done214 : Finished t214 := .cons (r:=r214) (t:=t215) rest214 done215
theorem rest213 : Solved r213.i r213.keep :=
  Solved.nil
theorem done213 : Finished t213 := .cons (r:=r213) (t:=t214) rest213 done214
theorem rest212 : Solved r212.i r212.keep :=
  Solved.nil
theorem done212 : Finished t212 := .cons (r:=r212) (t:=t213) rest212 done213
theorem rest211 : Solved r211.i r211.keep :=
  Solved.nil
theorem done211 : Finished t211 := .cons (r:=r211) (t:=t212) rest211 done212
theorem rest210 : Solved r210.i r210.keep :=
  Solved.nil
theorem done210 : Finished t210 := .cons (r:=r210) (t:=t211) rest210 done211
theorem rest209 : Solved r209.i r209.keep :=
  Solved.nil
theorem done209 : Finished t209 := .cons (r:=r209) (t:=t210) rest209 done210
theorem rest208 : Solved r208.i r208.keep :=
  Solved.nil
theorem done208 : Finished t208 := .cons (r:=r208) (t:=t209) rest208 done209
theorem rest207 : Solved r207.i r207.keep :=
  Solved.nil
theorem done207 : Finished t207 := .cons (r:=r207) (t:=t208) rest207 done208
theorem rest206 : Solved r206.i r206.keep :=
  Solved.nil
theorem done206 : Finished t206 := .cons (r:=r206) (t:=t207) rest206 done207
theorem rest205 : Solved r205.i r205.keep :=
  Solved.nil
theorem done205 : Finished t205 := .cons (r:=r205) (t:=t206) rest205 done206
theorem rest204 : Solved r204.i r204.keep :=
  Solved.nil
theorem done204 : Finished t204 := .cons (r:=r204) (t:=t205) rest204 done205
theorem rest203 : Solved r203.i r203.keep :=
  Solved.nil
theorem done203 : Finished t203 := .cons (r:=r203) (t:=t204) rest203 done204
theorem rest202 : Solved r202.i r202.keep :=
  Solved.nil
theorem done202 : Finished t202 := .cons (r:=r202) (t:=t203) rest202 done203
theorem rest201 : Solved r201.i r201.keep :=
  Solved.nil
theorem done201 : Finished t201 := .cons (r:=r201) (t:=t202) rest201 done202
theorem rest200 : Solved r200.i r200.keep :=
  Solved.nil
theorem done200 : Finished t200 := .cons (r:=r200) (t:=t201) rest200 done201
theorem rest199 : Solved r199.i r199.keep :=
  Solved.nil
theorem done199 : Finished t199 := .cons (r:=r199) (t:=t200) rest199 done200
theorem rest198 : Solved r198.i r198.keep :=
  Solved.nil
theorem done198 : Finished t198 := .cons (r:=r198) (t:=t199) rest198 done199
theorem rest197 : Solved r197.i r197.keep :=
  Solved.nil
theorem done197 : Finished t197 := .cons (r:=r197) (t:=t198) rest197 done198
theorem rest196 : Solved r196.i r196.keep :=
  Solved.nil
theorem done196 : Finished t196 := .cons (r:=r196) (t:=t197) rest196 done197
theorem rest195 : Solved r195.i r195.keep :=
  Solved.nil
theorem done195 : Finished t195 := .cons (r:=r195) (t:=t196) rest195 done196
theorem rest194 : Solved r194.i r194.keep :=
  Solved.nil
theorem done194 : Finished t194 := .cons (r:=r194) (t:=t195) rest194 done195
theorem rest193 : Solved r193.i r193.keep :=
  Solved.nil
theorem done193 : Finished t193 := .cons (r:=r193) (t:=t194) rest193 done194
theorem rest192 : Solved r192.i r192.keep :=
  Solved.nil
theorem done192 : Finished t192 := .cons (r:=r192) (t:=t193) rest192 done193
theorem rest191 : Solved r191.i r191.keep :=
  Solved.nil
theorem done191 : Finished t191 := .cons (r:=r191) (t:=t192) rest191 done192
theorem rest190 : Solved r190.i r190.keep :=
  Solved.nil
theorem done190 : Finished t190 := .cons (r:=r190) (t:=t191) rest190 done191
theorem rest189 : Solved r189.i r189.keep :=
  Solved.nil
theorem done189 : Finished t189 := .cons (r:=r189) (t:=t190) rest189 done190
theorem rest188 : Solved r188.i r188.keep :=
  Solved.nil
theorem done188 : Finished t188 := .cons (r:=r188) (t:=t189) rest188 done189
theorem rest187 : Solved r187.i r187.keep :=
  Solved.nil
theorem done187 : Finished t187 := .cons (r:=r187) (t:=t188) rest187 done188
theorem rest186 : Solved r186.i r186.keep :=
  Solved.nil
theorem done186 : Finished t186 := .cons (r:=r186) (t:=t187) rest186 done187
theorem rest185 : Solved r185.i r185.keep :=
  Solved.nil
theorem done185 : Finished t185 := .cons (r:=r185) (t:=t186) rest185 done186
theorem rest184 : Solved r184.i r184.keep :=
  Solved.nil
theorem done184 : Finished t184 := .cons (r:=r184) (t:=t185) rest184 done185
theorem rest183 : Solved r183.i r183.keep :=
  Solved.nil
theorem done183 : Finished t183 := .cons (r:=r183) (t:=t184) rest183 done184
theorem rest181 : Solved r181.i r181.keep :=
  Solved.nil
theorem done181 : Finished t181 := .cons (r:=r181) (t:=t183) rest181 done183
theorem rest180 : Solved r180.i r180.keep :=
  Solved.nil
theorem done180 : Finished t180 := .cons (r:=r180) (t:=t181) rest180 done181
theorem rest179 : Solved r179.i r179.keep :=
  Solved.nil
theorem done179 : Finished t179 := .cons (r:=r179) (t:=t180) rest179 done180
theorem rest178 : Solved r178.i r178.keep :=
  Solved.nil
theorem done178 : Finished t178 := .cons (r:=r178) (t:=t179) rest178 done179
theorem rest177 : Solved r177.i r177.keep :=
  Solved.nil
theorem done177 : Finished t177 := .cons (r:=r177) (t:=t178) rest177 done178
theorem rest176 : Solved r176.i r176.keep :=
  Solved.nil
theorem done176 : Finished t176 := .cons (r:=r176) (t:=t177) rest176 done177
theorem rest175 : Solved r175.i r175.keep :=
  Solved.nil
theorem done175 : Finished t175 := .cons (r:=r175) (t:=t176) rest175 done176
theorem rest174 : Solved r174.i r174.keep :=
  Solved.nil
theorem done174 : Finished t174 := .cons (r:=r174) (t:=t175) rest174 done175
theorem rest173 : Solved r173.i r173.keep :=
  Solved.nil
theorem done173 : Finished t173 := .cons (r:=r173) (t:=t174) rest173 done174
theorem rest172 : Solved r172.i r172.keep :=
  Solved.nil
theorem done172 : Finished t172 := .cons (r:=r172) (t:=t173) rest172 done173
theorem rest171 : Solved r171.i r171.keep :=
  Solved.nil
theorem done171 : Finished t171 := .cons (r:=r171) (t:=t172) rest171 done172
theorem rest170 : Solved r170.i r170.keep :=
  Solved.nil
theorem done170 : Finished t170 := .cons (r:=r170) (t:=t171) rest170 done171
theorem rest169 : Solved r169.i r169.keep :=
  Solved.nil
theorem done169 : Finished t169 := .cons (r:=r169) (t:=t170) rest169 done170
theorem rest168 : Solved r168.i r168.keep :=
  Solved.nil
theorem done168 : Finished t168 := .cons (r:=r168) (t:=t169) rest168 done169
theorem rest167 : Solved r167.i r167.keep :=
  Solved.nil
theorem done167 : Finished t167 := .cons (r:=r167) (t:=t168) rest167 done168
theorem rest166 : Solved r166.i r166.keep :=
  Solved.nil
theorem done166 : Finished t166 := .cons (r:=r166) (t:=t167) rest166 done167
theorem rest165 : Solved r165.i r165.keep :=
  Solved.nil
theorem done165 : Finished t165 := .cons (r:=r165) (t:=t166) rest165 done166
theorem rest164 : Solved r164.i r164.keep :=
  Solved.nil
theorem done164 : Finished t164 := .cons (r:=r164) (t:=t165) rest164 done165
theorem rest163 : Solved r163.i r163.keep :=
  Solved.nil
theorem done163 : Finished t163 := .cons (r:=r163) (t:=t164) rest163 done164
theorem rest162 : Solved r162.i r162.keep :=
  Solved.nil
theorem done162 : Finished t162 := .cons (r:=r162) (t:=t163) rest162 done163
theorem rest161 : Solved r161.i r161.keep :=
  Solved.nil
theorem done161 : Finished t161 := .cons (r:=r161) (t:=t162) rest161 done162
theorem rest160 : Solved r160.i r160.keep :=
  Solved.nil
theorem done160 : Finished t160 := .cons (r:=r160) (t:=t161) rest160 done161
theorem rest159 : Solved r159.i r159.keep :=
  Solved.nil
theorem done159 : Finished t159 := .cons (r:=r159) (t:=t160) rest159 done160
theorem rest158 : Solved r158.i r158.keep :=
  Solved.nil
theorem done158 : Finished t158 := .cons (r:=r158) (t:=t159) rest158 done159
theorem rest157 : Solved r157.i r157.keep :=
  Solved.nil
theorem done157 : Finished t157 := .cons (r:=r157) (t:=t158) rest157 done158
theorem rest156 : Solved r156.i r156.keep :=
  Solved.nil
theorem done156 : Finished t156 := .cons (r:=r156) (t:=t157) rest156 done157
theorem rest155 : Solved r155.i r155.keep :=
  Solved.nil
theorem done155 : Finished t155 := .cons (r:=r155) (t:=t156) rest155 done156
theorem rest154 : Solved r154.i r154.keep :=
  (.cons row_154_161_182_231 Solved.nil)
theorem done154 : Finished t154 := .cons (r:=r154) (t:=t155) rest154 done155
theorem rest153 : Solved r153.i r153.keep :=
  Solved.nil
theorem done153 : Finished t153 := .cons (r:=r153) (t:=t154) rest153 done154
theorem rest152 : Solved r152.i r152.keep :=
  Solved.nil
theorem done152 : Finished t152 := .cons (r:=r152) (t:=t153) rest152 done153
theorem rest151 : Solved r151.i r151.keep :=
  Solved.nil
theorem done151 : Finished t151 := .cons (r:=r151) (t:=t152) rest151 done152
theorem rest150 : Solved r150.i r150.keep :=
  Solved.nil
theorem done150 : Finished t150 := .cons (r:=r150) (t:=t151) rest150 done151
theorem rest149 : Solved r149.i r149.keep :=
  Solved.nil
theorem done149 : Finished t149 := .cons (r:=r149) (t:=t150) rest149 done150
theorem rest148 : Solved r148.i r148.keep :=
  Solved.nil
theorem done148 : Finished t148 := .cons (r:=r148) (t:=t149) rest148 done149
theorem rest147 : Solved r147.i r147.keep :=
  (.cons row_147_154_182_231 Solved.nil)
theorem done147 : Finished t147 := .cons (r:=r147) (t:=t148) rest147 done148
theorem rest146 : Solved r146.i r146.keep :=
  Solved.nil
theorem done146 : Finished t146 := .cons (r:=r146) (t:=t147) rest146 done147
theorem rest145 : Solved r145.i r145.keep :=
  Solved.nil
theorem done145 : Finished t145 := .cons (r:=r145) (t:=t146) rest145 done146
theorem rest144 : Solved r144.i r144.keep :=
  Solved.nil
theorem done144 : Finished t144 := .cons (r:=r144) (t:=t145) rest144 done145
theorem rest143 : Solved r143.i r143.keep :=
  (.cons row_143_156_182_208 (.cons row_143_156_182_221 Solved.nil))
theorem done143 : Finished t143 := .cons (r:=r143) (t:=t144) rest143 done144
theorem rest142 : Solved r142.i r142.keep :=
  Solved.nil
theorem done142 : Finished t142 := .cons (r:=r142) (t:=t143) rest142 done143
theorem rest141 : Solved r141.i r141.keep :=
  Solved.nil
theorem done141 : Finished t141 := .cons (r:=r141) (t:=t142) rest141 done142
theorem rest140 : Solved r140.i r140.keep :=
  (.cons row_140_147_182_224 Solved.nil)
theorem done140 : Finished t140 := .cons (r:=r140) (t:=t141) rest140 done141
theorem rest139 : Solved r139.i r139.keep :=
  Solved.nil
theorem done139 : Finished t139 := .cons (r:=r139) (t:=t140) rest139 done140
theorem rest138 : Solved r138.i r138.keep :=
  Solved.nil
theorem done138 : Finished t138 := .cons (r:=r138) (t:=t139) rest138 done139
theorem rest137 : Solved r137.i r137.keep :=
  Solved.nil
theorem done137 : Finished t137 := .cons (r:=r137) (t:=t138) rest137 done138
theorem rest136 : Solved r136.i r136.keep :=
  (.cons row_136_137_182_270 Solved.nil)
theorem done136 : Finished t136 := .cons (r:=r136) (t:=t137) rest136 done137
theorem rest135 : Solved r135.i r135.keep :=
  (.cons row_135_138_182_264 Solved.nil)
theorem done135 : Finished t135 := .cons (r:=r135) (t:=t136) rest135 done136
theorem rest134 : Solved r134.i r134.keep :=
  (.cons row_134_139_182_258 Solved.nil)
theorem done134 : Finished t134 := .cons (r:=r134) (t:=t135) rest134 done135
theorem rest133 : Solved r133.i r133.keep :=
  (.cons row_133_140_147_182 (.cons row_133_140_182_189 (.cons row_133_140_182_210 (.cons row_133_140_182_252 Solved.nil))))
theorem done133 : Finished t133 := .cons (r:=r133) (t:=t134) rest133 done134
theorem rest132 : Solved r132.i r132.keep :=
  (.cons row_132_141_182_246 Solved.nil)
theorem done132 : Finished t132 := .cons (r:=r132) (t:=t133) rest132 done133
theorem rest131 : Solved r131.i r131.keep :=
  (.cons row_131_142_182_240 Solved.nil)
theorem done131 : Finished t131 := .cons (r:=r131) (t:=t132) rest131 done132
theorem rest130 : Solved r130.i r130.keep :=
  (.cons row_130_143_182_195 (.cons row_130_143_182_234 (.cons row_130_156_182_234 Solved.nil)))
theorem done130 : Finished t130 := .cons (r:=r130) (t:=t131) rest130 done131
theorem rest129 : Solved r129.i r129.keep :=
  (.cons row_129_144_182_228 Solved.nil)
theorem done129 : Finished t129 := .cons (r:=r129) (t:=t130) rest129 done130
theorem rest128 : Solved r128.i r128.keep :=
  (.cons row_128_145_182_222 Solved.nil)
theorem done128 : Finished t128 := .cons (r:=r128) (t:=t129) rest128 done129
theorem rest127 : Solved r127.i r127.keep :=
  (.cons row_127_146_182_216 Solved.nil)
theorem done127 : Finished t127 := .cons (r:=r127) (t:=t128) rest127 done128
theorem rest126 : Solved r126.i r126.keep :=
  (.cons row_126_147_182_189 (.cons row_126_147_182_210 (.cons row_126_147_182_231 Solved.nil)))
theorem done126 : Finished t126 := .cons (r:=r126) (t:=t127) rest126 done127
theorem rest125 : Solved r125.i r125.keep :=
  (.cons row_125_148_182_204 Solved.nil)
theorem done125 : Finished t125 := .cons (r:=r125) (t:=t126) rest125 done126
theorem rest124 : Solved r124.i r124.keep :=
  (.cons row_124_149_182_198 Solved.nil)
theorem done124 : Finished t124 := .cons (r:=r124) (t:=t125) rest124 done125
theorem rest123 : Solved r123.i r123.keep :=
  (.cons row_123_150_182_192 Solved.nil)
theorem done123 : Finished t123 := .cons (r:=r123) (t:=t124) rest123 done124
theorem rest122 : Solved r122.i r122.keep :=
  (.cons row_122_151_182_186 Solved.nil)
theorem done122 : Finished t122 := .cons (r:=r122) (t:=t123) rest122 done123
theorem rest121 : Solved r121.i r121.keep :=
  (.cons row_121_152_180_182 Solved.nil)
theorem done121 : Finished t121 := .cons (r:=r121) (t:=t122) rest121 done122
theorem rest120 : Solved r120.i r120.keep :=
  (.cons row_120_153_174_182 Solved.nil)
theorem done120 : Finished t120 := .cons (r:=r120) (t:=t121) rest120 done121
theorem rest119 : Solved r119.i r119.keep :=
  (.cons row_119_126_182_245 (.cons row_119_147_154_182 (.cons row_119_147_182_266 (.cons row_119_154_168_182 (.cons row_119_154_182_189 (.cons row_119_154_182_210 (.cons row_119_154_182_231 Solved.nil)))))))
theorem done119 : Finished t119 := .cons (r:=r119) (t:=t120) rest119 done120
theorem rest118 : Solved r118.i r118.keep :=
  (.cons row_118_155_162_182 Solved.nil)
theorem done118 : Finished t118 := .cons (r:=r118) (t:=t119) rest118 done119
theorem rest117 : Solved r117.i r117.keep :=
  (.cons row_117_118_156_182 (.cons row_117_119_156_182 (.cons row_117_120_156_182 (.cons row_117_121_156_182 (.cons row_117_122_156_182 (.cons row_117_123_156_182 (.cons row_117_124_156_182 (.cons row_117_125_156_182 (.cons row_117_126_156_182 (.cons row_117_127_156_182 (.cons row_117_128_156_182 (.cons row_117_129_156_182 (.cons row_117_130_143_182 (.cons row_117_130_156_182 (.cons row_117_130_182_195 (.cons row_117_130_182_247 (.cons row_117_131_156_182 (.cons row_117_132_156_182 (.cons row_117_133_156_182 (.cons row_117_134_156_182 (.cons row_117_135_156_182 (.cons row_117_136_156_182 (.cons row_117_137_156_182 (.cons row_117_138_156_182 (.cons row_117_139_156_182 (.cons row_117_140_156_182 (.cons row_117_141_156_182 (.cons row_117_142_156_182 (.cons row_117_143_156_182 (.cons row_117_143_182_260 (.cons row_117_144_156_182 (.cons row_117_145_156_182 (.cons row_117_146_156_182 (.cons row_117_147_156_182 (.cons row_117_148_156_182 (.cons row_117_149_156_182 (.cons row_117_150_156_182 (.cons row_117_151_156_182 (.cons row_117_152_156_182 (.cons row_117_153_156_182 (.cons row_117_154_156_182 (.cons row_117_155_156_182 (.cons row_117_156_157_182 (.cons row_117_156_158_182 (.cons row_117_156_159_182 (.cons row_117_156_160_182 (.cons row_117_156_161_182 (.cons row_117_156_162_182 (.cons row_117_156_163_182 (.cons row_117_156_164_182 (.cons row_117_156_165_182 (.cons row_117_156_166_182 (.cons row_117_156_167_182 (.cons row_117_156_168_182 (.cons row_117_156_169_182 (.cons row_117_156_170_182 (.cons row_117_156_171_182 (.cons row_117_156_172_182 (.cons row_117_156_173_182 (.cons row_117_156_174_182 (.cons row_117_156_175_182 (.cons row_117_156_176_182 (.cons row_117_156_177_182 (.cons row_117_156_178_182 (.cons row_117_156_179_182 (.cons row_117_156_180_182 (.cons row_117_156_181_182 (.cons row_117_156_182_183 (.cons row_117_156_182_184 (.cons row_117_156_182_185 (.cons row_117_156_182_186 (.cons row_117_156_182_187 (.cons row_117_156_182_188 (.cons row_117_156_182_189 (.cons row_117_156_182_190 (.cons row_117_156_182_191 (.cons row_117_156_182_192 (.cons row_117_156_182_193 (.cons row_117_156_182_194 (.cons row_117_156_182_195 (.cons row_117_156_182_196 (.cons row_117_156_182_197 (.cons row_117_156_182_198 (.cons row_117_156_182_199 (.cons row_117_156_182_200 (.cons row_117_156_182_201 (.cons row_117_156_182_202 (.cons row_117_156_182_203 (.cons row_117_156_182_204 (.cons row_117_156_182_205 (.cons row_117_156_182_206 (.cons row_117_156_182_207 (.cons row_117_156_182_208 (.cons row_117_156_182_209 (.cons row_117_156_182_210 (.cons row_117_156_182_211 (.cons row_117_156_182_212 (.cons row_117_156_182_213 (.cons row_117_156_182_214 (.cons row_117_156_182_215 (.cons row_117_156_182_216 (.cons row_117_156_182_217 (.cons row_117_156_182_218 (.cons row_117_156_182_219 (.cons row_117_156_182_220 (.cons row_117_156_182_221 (.cons row_117_156_182_222 (.cons row_117_156_182_223 (.cons row_117_156_182_224 (.cons row_117_156_182_225 (.cons row_117_156_182_226 (.cons row_117_156_182_227 (.cons row_117_156_182_228 (.cons row_117_156_182_229 (.cons row_117_156_182_230 (.cons row_117_156_182_231 (.cons row_117_156_182_232 (.cons row_117_156_182_233 (.cons row_117_156_182_234 (.cons row_117_156_182_235 (.cons row_117_156_182_236 (.cons row_117_156_182_237 (.cons row_117_156_182_238 (.cons row_117_156_182_239 (.cons row_117_156_182_240 (.cons row_117_156_182_241 (.cons row_117_156_182_242 (.cons row_117_156_182_243 (.cons row_117_156_182_244 (.cons row_117_156_182_245 (.cons row_117_156_182_246 (.cons row_117_156_182_247 (.cons row_117_156_182_248 (.cons row_117_156_182_249 (.cons row_117_156_182_250 (.cons row_117_156_182_251 (.cons row_117_156_182_252 (.cons row_117_156_182_253 (.cons row_117_156_182_254 (.cons row_117_156_182_255 (.cons row_117_156_182_256 (.cons row_117_156_182_257 (.cons row_117_156_182_258 (.cons row_117_156_182_259 (.cons row_117_156_182_260 (.cons row_117_156_182_261 (.cons row_117_156_182_262 (.cons row_117_156_182_263 (.cons row_117_156_182_264 (.cons row_117_156_182_265 (.cons row_117_156_182_266 (.cons row_117_156_182_267 (.cons row_117_156_182_268 (.cons row_117_156_182_269 (.cons row_117_156_182_270 (.cons row_117_156_182_271 (.cons row_117_156_182_272 Solved.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done117 : Finished t117 := .cons (r:=r117) (t:=t118) rest117 done118
theorem rest116 : Solved r116.i r116.keep :=
  (.cons row_116_117_156_182 (.cons row_116_150_157_182 Solved.nil))
theorem done116 : Finished t116 := .cons (r:=r116) (t:=t117) rest116 done117
theorem rest115 : Solved r115.i r115.keep :=
  (.cons row_115_117_156_182 (.cons row_115_144_158_182 Solved.nil))
theorem done115 : Finished t115 := .cons (r:=r115) (t:=t116) rest115 done116
theorem rest114 : Solved r114.i r114.keep :=
  (.cons row_114_117_156_182 (.cons row_114_138_159_182 Solved.nil))
theorem done114 : Finished t114 := .cons (r:=r114) (t:=t115) rest114 done115
theorem rest113 : Solved r113.i r113.keep :=
  (.cons row_113_117_156_182 (.cons row_113_132_160_182 Solved.nil))
theorem done113 : Finished t113 := .cons (r:=r113) (t:=t114) rest113 done114
theorem rest112 : Solved r112.i r112.keep :=
  (.cons row_112_117_156_182 (.cons row_112_126_161_182 (.cons row_112_161_168_182 (.cons row_112_161_182_189 (.cons row_112_161_182_231 (.cons row_112_161_182_252 Solved.nil))))))
theorem done112 : Finished t112 := .cons (r:=r112) (t:=t113) rest112 done113
theorem rest111 : Solved r111.i r111.keep :=
  (.cons row_111_117_156_182 (.cons row_111_120_162_182 Solved.nil))
theorem done111 : Finished t111 := .cons (r:=r111) (t:=t112) rest111 done112
theorem rest110 : Solved r110.i r110.keep :=
  (.cons row_110_114_163_182 (.cons row_110_117_156_182 Solved.nil))
theorem done110 : Finished t110 := .cons (r:=r110) (t:=t111) rest110 done111
theorem rest109 : Solved r109.i r109.keep :=
  (.cons row_109_117_156_182 Solved.nil)
theorem done109 : Finished t109 := .cons (r:=r109) (t:=t110) rest109 done110
theorem rest108 : Solved r108.i r108.keep :=
  (.cons row_108_109_164_182 (.cons row_108_117_156_182 Solved.nil))
theorem done108 : Finished t108 := .cons (r:=r108) (t:=t109) rest108 done109
theorem rest107 : Solved r107.i r107.keep :=
  (.cons row_107_117_156_182 Solved.nil)
theorem done107 : Finished t107 := .cons (r:=r107) (t:=t108) rest107 done108
theorem rest106 : Solved r106.i r106.keep :=
  (.cons row_106_117_156_182 Solved.nil)
theorem done106 : Finished t106 := .cons (r:=r106) (t:=t107) rest106 done107
theorem rest105 : Solved r105.i r105.keep :=
  (.cons row_105_112_161_182 (.cons row_105_112_182_231 (.cons row_105_117_156_182 (.cons row_105_133_140_182 (.cons row_105_140_182_224 (.cons row_105_147_168_182 (.cons row_105_147_182_266 (.cons row_105_154_182_259 Solved.nil))))))))
theorem done105 : Finished t105 := .cons (r:=r105) (t:=t106) rest105 done106
theorem rest104 : Solved r104.i r104.keep :=
  (.cons row_104_117_130_182 (.cons row_104_117_156_182 (.cons row_104_117_169_182 (.cons row_104_117_182_221 (.cons row_104_117_182_260 (.cons row_104_130_182_234 (.cons row_104_156_169_182 (.cons row_104_156_182_260 Solved.nil))))))))
theorem done104 : Finished t104 := .cons (r:=r104) (t:=t105) rest104 done105
theorem rest103 : Solved r103.i r103.keep :=
  (.cons row_103_117_156_182 Solved.nil)
theorem done103 : Finished t103 := .cons (r:=r103) (t:=t104) rest103 done104
theorem rest102 : Solved r102.i r102.keep :=
  (.cons row_102_108_165_182 (.cons row_102_117_156_182 Solved.nil))
theorem done102 : Finished t102 := .cons (r:=r102) (t:=t103) rest102 done103
theorem rest101 : Solved r101.i r101.keep :=
  (.cons row_101_117_156_182 Solved.nil)
theorem done101 : Finished t101 := .cons (r:=r101) (t:=t102) rest101 done102
theorem rest100 : Solved r100.i r100.keep :=
  (.cons row_100_117_156_182 Solved.nil)
theorem done100 : Finished t100 := .cons (r:=r100) (t:=t101) rest100 done101
theorem rest99 : Solved r99.i r99.keep :=
  (.cons row_99_117_156_182 Solved.nil)
theorem done99 : Finished t99 := .cons (r:=r99) (t:=t100) rest99 done100
theorem rest98 : Solved r98.i r98.keep :=
  (.cons row_98_105_147_182 (.cons row_98_105_175_182 (.cons row_98_117_156_182 (.cons row_98_126_175_182 (.cons row_98_133_182_231 (.cons row_98_147_175_182 (.cons row_98_147_182_245 (.cons row_98_147_182_266 Solved.nil))))))))
theorem done98 : Finished t98 := .cons (r:=r98) (t:=t99) rest98 done99
theorem rest97 : Solved r97.i r97.keep :=
  (.cons row_97_117_156_182 Solved.nil)
theorem done97 : Finished t97 := .cons (r:=r97) (t:=t98) rest97 done98
theorem rest96 : Solved r96.i r96.keep :=
  (.cons row_96_107_166_182 (.cons row_96_117_156_182 Solved.nil))
theorem done96 : Finished t96 := .cons (r:=r96) (t:=t97) rest96 done97
theorem rest95 : Solved r95.i r95.keep :=
  (.cons row_95_117_156_182 Solved.nil)
theorem done95 : Finished t95 := .cons (r:=r95) (t:=t96) rest95 done96
theorem rest94 : Solved r94.i r94.keep :=
  (.cons row_94_117_156_182 Solved.nil)
theorem done94 : Finished t94 := .cons (r:=r94) (t:=t95) rest94 done95
theorem rest93 : Solved r93.i r93.keep :=
  (.cons row_93_117_156_182 Solved.nil)
theorem done93 : Finished t93 := .cons (r:=r93) (t:=t94) rest93 done94
theorem rest92 : Solved r92.i r92.keep :=
  (.cons row_92_117_156_182 Solved.nil)
theorem done92 : Finished t92 := .cons (r:=r92) (t:=t93) rest92 done93
theorem rest91 : Solved r91.i r91.keep :=
  (.cons row_91_93_180_182 (.cons row_91_96_177_182 (.cons row_91_99_174_182 (.cons row_91_102_171_182 (.cons row_91_104_117_182 (.cons row_91_105_168_182 (.cons row_91_108_165_182 (.cons row_91_111_162_182 (.cons row_91_114_159_182 (.cons row_91_117_156_182 (.cons row_91_117_182_234 (.cons row_91_117_182_260 (.cons row_91_120_153_182 (.cons row_91_123_150_182 (.cons row_91_126_147_182 (.cons row_91_129_144_182 (.cons row_91_130_182_195 (.cons row_91_130_182_234 (.cons row_91_132_141_182 (.cons row_91_135_138_182 (.cons row_91_156_182_195 (.cons row_91_156_182_208 (.cons row_91_156_182_234 Solved.nil)))))))))))))))))))))))
theorem done91 : Finished t91 := .cons (r:=r91) (t:=t92) rest91 done92
theorem rest90 : Solved r90.i r90.keep :=
  (.cons row_90_91_182_183 (.cons row_90_92_182_272 (.cons row_90_93_182_183 (.cons row_90_106_167_182 (.cons row_90_117_156_182 Solved.nil)))))
theorem done90 : Finished t90 := .cons (r:=r90) (t:=t91) rest90 done91
theorem rest89 : Solved r89.i r89.keep :=
  (.cons row_89_117_156_182 Solved.nil)
theorem done89 : Finished t89 := .cons (r:=r89) (t:=t90) rest89 done90
theorem rest88 : Solved r88.i r88.keep :=
  (.cons row_88_94_182_270 (.cons row_88_117_156_182 Solved.nil))
theorem done88 : Finished t88 := .cons (r:=r88) (t:=t89) rest88 done89
theorem rest87 : Solved r87.i r87.keep :=
  (.cons row_87_91_182_186 (.cons row_87_93_180_182 (.cons row_87_99_182_186 (.cons row_87_117_156_182 Solved.nil))))
theorem done87 : Finished t87 := .cons (r:=r87) (t:=t88) rest87 done88
theorem rest86 : Solved r86.i r86.keep :=
  (.cons row_86_96_182_268 (.cons row_86_117_156_182 Solved.nil))
theorem done86 : Finished t86 := .cons (r:=r86) (t:=t87) rest86 done87
theorem rest85 : Solved r85.i r85.keep :=
  (.cons row_85_117_156_182 Solved.nil)
theorem done85 : Finished t85 := .cons (r:=r85) (t:=t86) rest85 done86
theorem rest84 : Solved r84.i r84.keep :=
  (.cons row_84_91_182_189 (.cons row_84_98_175_182 (.cons row_84_98_182_266 (.cons row_84_105_168_182 (.cons row_84_105_182_189 (.cons row_84_117_156_182 (.cons row_84_147_182_189 Solved.nil)))))))
theorem done84 : Finished t84 := .cons (r:=r84) (t:=t85) rest84 done85
theorem rest83 : Solved r83.i r83.keep :=
  (.cons row_83_117_156_182 Solved.nil)
theorem done83 : Finished t83 := .cons (r:=r83) (t:=t84) rest83 done84
theorem rest82 : Solved r82.i r82.keep :=
  (.cons row_82_100_182_264 (.cons row_82_117_156_182 Solved.nil))
theorem done82 : Finished t82 := .cons (r:=r82) (t:=t83) rest82 done83
theorem rest81 : Solved r81.i r81.keep :=
  (.cons row_81_91_182_192 (.cons row_81_96_177_182 (.cons row_81_111_182_192 (.cons row_81_117_156_182 Solved.nil))))
theorem done81 : Finished t81 := .cons (r:=r81) (t:=t82) rest81 done82
theorem rest80 : Solved r80.i r80.keep :=
  (.cons row_80_102_182_262 (.cons row_80_117_156_182 Solved.nil))
theorem done80 : Finished t80 := .cons (r:=r80) (t:=t81) rest80 done81
theorem rest79 : Solved r79.i r79.keep :=
  (.cons row_79_117_156_182 Solved.nil)
theorem done79 : Finished t79 := .cons (r:=r79) (t:=t80) rest79 done80
theorem rest78 : Solved r78.i r78.keep :=
  (.cons row_78_79_182_195 (.cons row_78_80_182_195 (.cons row_78_81_182_195 (.cons row_78_82_182_195 (.cons row_78_83_182_195 (.cons row_78_84_182_195 (.cons row_78_85_182_195 (.cons row_78_86_182_195 (.cons row_78_87_182_195 (.cons row_78_88_182_195 (.cons row_78_89_182_195 (.cons row_78_90_182_195 (.cons row_78_91_104_182 (.cons row_78_91_156_182 (.cons row_78_91_182_195 (.cons row_78_91_182_234 (.cons row_78_91_182_260 (.cons row_78_92_182_195 (.cons row_78_93_182_195 (.cons row_78_94_182_195 (.cons row_78_95_182_195 (.cons row_78_96_182_195 (.cons row_78_97_182_195 (.cons row_78_98_182_195 (.cons row_78_99_182_195 (.cons row_78_100_182_195 (.cons row_78_101_182_195 (.cons row_78_102_182_195 (.cons row_78_103_182_195 (.cons row_78_104_169_182 (.cons row_78_104_182_195 (.cons row_78_104_182_234 (.cons row_78_104_182_260 (.cons row_78_105_182_195 (.cons row_78_106_182_195 (.cons row_78_107_182_195 (.cons row_78_108_182_195 (.cons row_78_109_182_195 (.cons row_78_110_182_195 (.cons row_78_111_182_195 (.cons row_78_112_182_195 (.cons row_78_113_182_195 (.cons row_78_114_182_195 (.cons row_78_115_182_195 (.cons row_78_116_182_195 (.cons row_78_117_156_182 (.cons row_78_117_182_195 (.cons row_78_118_182_195 (.cons row_78_119_182_195 (.cons row_78_120_182_195 (.cons row_78_121_182_195 (.cons row_78_122_182_195 (.cons row_78_123_182_195 (.cons row_78_124_182_195 (.cons row_78_125_182_195 (.cons row_78_126_182_195 (.cons row_78_127_182_195 (.cons row_78_128_182_195 (.cons row_78_129_182_195 (.cons row_78_130_143_182 (.cons row_78_130_182_195 (.cons row_78_131_182_195 (.cons row_78_132_182_195 (.cons row_78_133_182_195 (.cons row_78_134_182_195 (.cons row_78_135_182_195 (.cons row_78_136_182_195 (.cons row_78_137_182_195 (.cons row_78_138_182_195 (.cons row_78_139_182_195 (.cons row_78_140_182_195 (.cons row_78_141_182_195 (.cons row_78_142_182_195 (.cons row_78_143_182_195 (.cons row_78_143_182_221 (.cons row_78_144_182_195 (.cons row_78_145_182_195 (.cons row_78_146_182_195 (.cons row_78_147_182_195 (.cons row_78_148_182_195 (.cons row_78_149_182_195 (.cons row_78_150_182_195 (.cons row_78_151_182_195 (.cons row_78_152_182_195 (.cons row_78_153_182_195 (.cons row_78_154_182_195 (.cons row_78_155_182_195 (.cons row_78_156_182_195 (.cons row_78_156_182_208 (.cons row_78_156_182_234 (.cons row_78_157_182_195 (.cons row_78_158_182_195 (.cons row_78_159_182_195 (.cons row_78_160_182_195 (.cons row_78_161_182_195 (.cons row_78_162_182_195 (.cons row_78_163_182_195 (.cons row_78_164_182_195 (.cons row_78_165_182_195 (.cons row_78_166_182_195 (.cons row_78_167_182_195 (.cons row_78_168_182_195 (.cons row_78_169_182_195 (.cons row_78_170_182_195 (.cons row_78_171_182_195 (.cons row_78_172_182_195 (.cons row_78_173_182_195 (.cons row_78_174_182_195 (.cons row_78_175_182_195 (.cons row_78_176_182_195 (.cons row_78_177_182_195 (.cons row_78_178_182_195 (.cons row_78_179_182_195 (.cons row_78_180_182_195 (.cons row_78_181_182_195 (.cons row_78_182_183_195 (.cons row_78_182_184_195 (.cons row_78_182_185_195 (.cons row_78_182_186_195 (.cons row_78_182_187_195 (.cons row_78_182_188_195 (.cons row_78_182_189_195 (.cons row_78_182_190_195 (.cons row_78_182_191_195 (.cons row_78_182_192_195 (.cons row_78_182_193_195 (.cons row_78_182_194_195 (.cons row_78_182_195_196 (.cons row_78_182_195_197 (.cons row_78_182_195_198 (.cons row_78_182_195_199 (.cons row_78_182_195_200 (.cons row_78_182_195_201 (.cons row_78_182_195_202 (.cons row_78_182_195_203 (.cons row_78_182_195_204 (.cons row_78_182_195_205 (.cons row_78_182_195_206 (.cons row_78_182_195_207 (.cons row_78_182_195_208 (.cons row_78_182_195_209 (.cons row_78_182_195_210 (.cons row_78_182_195_211 (.cons row_78_182_195_212 (.cons row_78_182_195_213 (.cons row_78_182_195_214 (.cons row_78_182_195_215 (.cons row_78_182_195_216 (.cons row_78_182_195_217 (.cons row_78_182_195_218 (.cons row_78_182_195_219 (.cons row_78_182_195_220 (.cons row_78_182_195_221 (.cons row_78_182_195_222 (.cons row_78_182_195_223 (.cons row_78_182_195_224 (.cons row_78_182_195_225 (.cons row_78_182_195_226 (.cons row_78_182_195_227 (.cons row_78_182_195_228 (.cons row_78_182_195_229 (.cons row_78_182_195_230 (.cons row_78_182_195_231 (.cons row_78_182_195_232 (.cons row_78_182_195_233 (.cons row_78_182_195_234 (.cons row_78_182_195_235 (.cons row_78_182_195_236 (.cons row_78_182_195_237 (.cons row_78_182_195_238 (.cons row_78_182_195_239 (.cons row_78_182_195_240 (.cons row_78_182_195_241 (.cons row_78_182_195_242 (.cons row_78_182_195_243 (.cons row_78_182_195_244 (.cons row_78_182_195_245 (.cons row_78_182_195_246 (.cons row_78_182_195_247 (.cons row_78_182_195_248 (.cons row_78_182_195_249 (.cons row_78_182_195_250 (.cons row_78_182_195_251 (.cons row_78_182_195_252 (.cons row_78_182_195_253 (.cons row_78_182_195_254 (.cons row_78_182_195_255 (.cons row_78_182_195_256 (.cons row_78_182_195_257 (.cons row_78_182_195_258 (.cons row_78_182_195_259 (.cons row_78_182_195_260 (.cons row_78_182_195_261 (.cons row_78_182_195_262 (.cons row_78_182_195_263 (.cons row_78_182_195_264 (.cons row_78_182_195_265 (.cons row_78_182_195_266 (.cons row_78_182_195_267 (.cons row_78_182_195_268 (.cons row_78_182_195_269 (.cons row_78_182_195_270 (.cons row_78_182_195_271 (.cons row_78_182_195_272 (.cons row_78_182_208_260 (.cons row_78_182_234_260 (.cons row_78_182_247_260 Solved.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done78 : Finished t78 := .cons (r:=r78) (t:=t79) rest78 done79
theorem rest77 : Solved r77.i r77.keep :=
  (.cons row_77_78_182_195 (.cons row_77_84_182_196 (.cons row_77_117_156_182 (.cons row_77_147_182_196 (.cons row_77_168_182_196 (.cons row_77_182_196_231 (.cons row_77_182_196_252 (.cons row_77_182_210_259 Solved.nil))))))))
theorem done77 : Finished t77 := .cons (r:=r77) (t:=t78) rest77 done78
theorem rest76 : Solved r76.i r76.keep :=
  (.cons row_76_78_182_195 (.cons row_76_90_182_197 (.cons row_76_106_182_258 (.cons row_76_117_156_182 Solved.nil))))
theorem done76 : Finished t76 := .cons (r:=r76) (t:=t77) rest76 done77
theorem rest75 : Solved r75.i r75.keep :=
  (.cons row_75_78_182_195 (.cons row_75_91_182_198 (.cons row_75_96_182_198 (.cons row_75_99_174_182 (.cons row_75_117_156_182 (.cons row_75_123_182_198 Solved.nil))))))
theorem done75 : Finished t75 := .cons (r:=r75) (t:=t76) rest75 done76
theorem rest74 : Solved r74.i r74.keep :=
  (.cons row_74_78_182_195 (.cons row_74_102_182_199 (.cons row_74_108_182_256 (.cons row_74_117_156_182 Solved.nil))))
theorem done74 : Finished t74 := .cons (r:=r74) (t:=t75) rest74 done75
theorem rest73 : Solved r73.i r73.keep :=
  (.cons row_73_78_182_195 (.cons row_73_108_182_200 (.cons row_73_117_156_182 Solved.nil)))
theorem done73 : Finished t73 := .cons (r:=r73) (t:=t74) rest73 done74
theorem rest72 : Solved r72.i r72.keep :=
  (.cons row_72_78_182_195 (.cons row_72_79_182_194 (.cons row_72_91_182_201 (.cons row_72_103_170_182 (.cons row_72_110_182_254 (.cons row_72_114_182_201 (.cons row_72_117_156_182 (.cons row_72_129_182_201 Solved.nil))))))))
theorem done72 : Finished t72 := .cons (r:=r72) (t:=t73) rest72 done73
theorem rest71 : Solved r71.i r71.keep :=
  (.cons row_71_78_182_195 (.cons row_71_117_156_182 (.cons row_71_120_182_202 Solved.nil)))
theorem done71 : Finished t71 := .cons (r:=r71) (t:=t72) rest71 done72
theorem rest70 : Solved r70.i r70.keep :=
  (.cons row_70_78_182_195 (.cons row_70_105_112_182 (.cons row_70_105_175_182 (.cons row_70_105_182_203 (.cons row_70_105_182_231 (.cons row_70_112_182_189 (.cons row_70_112_182_252 (.cons row_70_117_156_182 (.cons row_70_126_182_203 (.cons row_70_147_182_217 (.cons row_70_168_182_203 (.cons row_70_182_189_203 (.cons row_70_182_203_231 (.cons row_70_182_203_252 Solved.nil))))))))))))))
theorem done70 : Finished t70 := .cons (r:=r70) (t:=t71) rest70 done71
theorem rest69 : Solved r69.i r69.keep :=
  (.cons row_69_78_182_195 (.cons row_69_91_182_204 (.cons row_69_102_171_182 (.cons row_69_117_156_182 (.cons row_69_132_182_204 (.cons row_69_135_182_204 Solved.nil))))))
theorem done69 : Finished t69 := .cons (r:=r69) (t:=t70) rest69 done70
theorem rest68 : Solved r68.i r68.keep :=
  (.cons row_68_78_182_195 (.cons row_68_114_182_250 (.cons row_68_117_156_182 (.cons row_68_138_182_205 Solved.nil))))
theorem done68 : Finished t68 := .cons (r:=r68) (t:=t69) rest68 done69
theorem rest67 : Solved r67.i r67.keep :=
  (.cons row_67_78_182_195 (.cons row_67_117_156_182 (.cons row_67_144_182_206 Solved.nil)))
theorem done67 : Finished t67 := .cons (r:=r67) (t:=t68) rest67 done68
theorem rest66 : Solved r66.i r66.keep :=
  (.cons row_66_78_182_195 (.cons row_66_80_182_193 (.cons row_66_91_182_207 (.cons row_66_102_171_182 (.cons row_66_116_182_248 (.cons row_66_117_156_182 (.cons row_66_141_182_207 (.cons row_66_150_182_207 Solved.nil))))))))
theorem done66 : Finished t66 := .cons (r:=r66) (t:=t67) rest66 done67
theorem rest65 : Solved r65.i r65.keep :=
  (.cons row_65_78_104_182 (.cons row_65_78_182_195 (.cons row_65_78_182_247 (.cons row_65_117_156_182 (.cons row_65_130_182_195 (.cons row_65_156_182_208 (.cons row_65_182_195_208 (.cons row_65_182_208_234 (.cons row_65_182_234_247 Solved.nil)))))))))
theorem done65 : Finished t65 := .cons (r:=r65) (t:=t66) rest65 done66
theorem rest64 : Solved r64.i r64.keep :=
  (.cons row_64_78_182_195 (.cons row_64_117_156_182 (.cons row_64_118_182_246 (.cons row_64_162_182_209 Solved.nil))))
theorem done64 : Finished t64 := .cons (r:=r64) (t:=t65) rest64 done65
theorem rest63 : Solved r63.i r63.keep :=
  (.cons row_63_70_112_182 (.cons row_63_70_182_203 (.cons row_63_77_140_182 (.cons row_63_77_182_196 (.cons row_63_78_182_195 (.cons row_63_84_182_189 (.cons row_63_91_182_210 (.cons row_63_98_175_182 (.cons row_63_98_182_266 (.cons row_63_105_168_182 (.cons row_63_112_161_182 (.cons row_63_117_156_182 (.cons row_63_133_140_182 (.cons row_63_140_182_189 (.cons row_63_140_182_224 (.cons row_63_147_182_210 (.cons row_63_168_182_210 (.cons row_63_182_189_224 (.cons row_63_182_210_231 (.cons row_63_182_224_259 (.cons row_63_182_238_245 Solved.nil)))))))))))))))))))))
theorem done63 : Finished t63 := .cons (r:=r63) (t:=t64) rest63 done64
theorem rest62 : Solved r62.i r62.keep :=
  (.cons row_62_78_182_195 (.cons row_62_117_156_182 (.cons row_62_120_182_244 (.cons row_62_174_182_211 Solved.nil))))
theorem done62 : Finished t62 := .cons (r:=r62) (t:=t63) rest62 done63
theorem rest61 : Solved r61.i r61.keep :=
  (.cons row_61_78_182_195 (.cons row_61_117_156_182 (.cons row_61_180_182_212 Solved.nil)))
theorem done61 : Finished t61 := .cons (r:=r61) (t:=t62) rest61 done62
theorem rest60 : Solved r60.i r60.keep :=
  (.cons row_60_78_182_195 (.cons row_60_81_182_192 (.cons row_60_91_182_213 (.cons row_60_101_172_182 (.cons row_60_117_156_182 (.cons row_60_122_182_242 (.cons row_60_153_182_213 (.cons row_60_182_186_213 Solved.nil))))))))
theorem done60 : Finished t60 := .cons (r:=r60) (t:=t61) rest60 done61
theorem rest59 : Solved r59.i r59.keep :=
  (.cons row_59_78_182_195 (.cons row_59_117_156_182 (.cons row_59_182_192_214 Solved.nil)))
theorem done59 : Finished t59 := .cons (r:=r59) (t:=t60) rest59 done60
theorem rest58 : Solved r58.i r58.keep :=
  (.cons row_58_78_182_195 (.cons row_58_117_156_182 (.cons row_58_124_182_240 (.cons row_58_182_198_215 Solved.nil))))
theorem done58 : Finished t58 := .cons (r:=r58) (t:=t59) rest58 done59
theorem rest57 : Solved r57.i r57.keep :=
  (.cons row_57_78_182_195 (.cons row_57_91_182_216 (.cons row_57_108_165_182 (.cons row_57_117_156_182 (.cons row_57_159_182_216 (.cons row_57_182_204_216 Solved.nil))))))
theorem done57 : Finished t57 := .cons (r:=r57) (t:=t58) rest57 done58
theorem rest56 : Solved r56.i r56.keep :=
  (.cons row_56_63_119_182 (.cons row_56_78_182_195 (.cons row_56_84_182_217 (.cons row_56_105_182_217 (.cons row_56_105_182_238 (.cons row_56_117_156_182 (.cons row_56_126_182_217 (.cons row_56_126_182_238 (.cons row_56_133_182_189 (.cons row_56_182_189_217 (.cons row_56_182_189_238 (.cons row_56_182_210_217 (.cons row_56_182_217_231 (.cons row_56_182_231_238 Solved.nil))))))))))))))
theorem done56 : Finished t56 := .cons (r:=r56) (t:=t57) rest56 done57
theorem rest55 : Solved r55.i r55.keep :=
  (.cons row_55_78_182_195 (.cons row_55_117_156_182 (.cons row_55_182_216_218 Solved.nil)))
theorem done55 : Finished t55 := .cons (r:=r55) (t:=t56) rest55 done56
theorem rest54 : Solved r54.i r54.keep :=
  (.cons row_54_78_182_195 (.cons row_54_82_182_191 (.cons row_54_91_182_219 (.cons row_54_100_173_182 (.cons row_54_117_156_182 (.cons row_54_128_182_236 (.cons row_54_165_182_219 (.cons row_54_182_219_222 Solved.nil))))))))
theorem done54 : Finished t54 := .cons (r:=r54) (t:=t55) rest54 done55
theorem rest53 : Solved r53.i r53.keep :=
  (.cons row_53_78_182_195 (.cons row_53_117_156_182 (.cons row_53_182_220_228 Solved.nil)))
theorem done53 : Finished t53 := .cons (r:=r53) (t:=t54) rest53 done54
theorem rest52 : Solved r52.i r52.keep :=
  (.cons row_52_65_117_182 (.cons row_52_78_130_182 (.cons row_52_78_182_195 (.cons row_52_78_182_221 (.cons row_52_91_182_195 (.cons row_52_91_182_234 (.cons row_52_117_130_182 (.cons row_52_117_156_182 (.cons row_52_117_182_195 (.cons row_52_117_182_221 (.cons row_52_117_182_260 (.cons row_52_130_182_195 (.cons row_52_130_182_234 (.cons row_52_156_182_208 (.cons row_52_156_182_234 (.cons row_52_169_182_234 (.cons row_52_182_195_208 (.cons row_52_182_195_221 (.cons row_52_182_195_247 (.cons row_52_182_221_234 (.cons row_52_182_234_260 Solved.nil)))))))))))))))))))))
theorem done52 : Finished t52 := .cons (r:=r52) (t:=t53) rest52 done53
theorem rest51 : Solved r51.i r51.keep :=
  (.cons row_51_78_182_195 (.cons row_51_91_182_222 (.cons row_51_111_162_182 (.cons row_51_117_156_182 (.cons row_51_171_182_222 (.cons row_51_182_222_240 Solved.nil))))))
theorem done51 : Finished t51 := .cons (r:=r51) (t:=t52) rest51 done52
theorem rest50 : Solved r50.i r50.keep :=
  (.cons row_50_78_182_195 (.cons row_50_117_156_182 (.cons row_50_132_182_232 (.cons row_50_182_223_246 Solved.nil))))
theorem done50 : Finished t50 := .cons (r:=r50) (t:=t51) rest50 done51
theorem rest49 : Solved r49.i r49.keep :=
  (.cons row_49_63_182_224 (.cons row_49_78_182_195 (.cons row_49_84_133_182 (.cons row_49_105_182_224 (.cons row_49_117_156_182 (.cons row_49_147_182_224 (.cons row_49_182_189_224 (.cons row_49_182_189_238 (.cons row_49_182_210_224 (.cons row_49_182_224_252 (.cons row_49_182_231_266 Solved.nil)))))))))))
theorem done49 : Finished t49 := .cons (r:=r49) (t:=t50) rest49 done50
theorem rest48 : Solved r48.i r48.keep :=
  (.cons row_48_78_182_195 (.cons row_48_83_182_190 (.cons row_48_91_182_225 (.cons row_48_99_174_182 (.cons row_48_117_156_182 (.cons row_48_134_182_230 (.cons row_48_177_182_225 (.cons row_48_182_225_258 Solved.nil))))))))
theorem done48 : Finished t48 := .cons (r:=r48) (t:=t49) rest48 done49
theorem rest47 : Solved r47.i r47.keep :=
  (.cons row_47_78_182_195 (.cons row_47_117_156_182 (.cons row_47_182_226_264 Solved.nil)))
theorem done47 : Finished t47 := .cons (r:=r47) (t:=t48) rest47 done48
theorem rest46 : Solved r46.i r46.keep :=
  (.cons row_46_78_182_195 (.cons row_46_117_156_182 (.cons row_46_136_182_228 (.cons row_46_182_227_270 Solved.nil))))
theorem done46 : Finished t46 := .cons (r:=r46) (t:=t47) rest46 done47
theorem rest45 : Solved r45.i r45.keep :=
  (.cons row_45_78_182_195 (.cons row_45_91_182_228 (.cons row_45_114_159_182 (.cons row_45_117_156_182 (.cons row_45_182_183_228 (.cons row_45_182_228_270 Solved.nil))))))
theorem done45 : Finished t45 := .cons (r:=r45) (t:=t46) rest45 done46
theorem rest44 : Solved r44.i r44.keep :=
  (.cons row_44_78_182_195 (.cons row_44_117_156_182 (.cons row_44_138_182_226 (.cons row_44_182_229_264 Solved.nil))))
theorem done44 : Finished t44 := .cons (r:=r44) (t:=t45) rest44 done45
theorem rest43 : Solved r43.i r43.keep :=
  (.cons row_43_78_182_195 (.cons row_43_117_156_182 (.cons row_43_182_230_258 Solved.nil)))
theorem done43 : Finished t43 := .cons (r:=r43) (t:=t44) rest43 done44
theorem rest42 : Solved r42.i r42.keep :=
  (.cons row_42_49_182_224 (.cons row_42_63_182_231 (.cons row_42_78_182_195 (.cons row_42_84_182_189 (.cons row_42_91_182_231 (.cons row_42_98_175_182 (.cons row_42_105_182_231 (.cons row_42_117_156_182 (.cons row_42_119_154_182 (.cons row_42_133_140_182 (.cons row_42_140_182_224 (.cons row_42_161_182_203 (.cons row_42_182_189_231 (.cons row_42_182_231_252 Solved.nil))))))))))))))
theorem done42 : Finished t42 := .cons (r:=r42) (t:=t43) rest42 done43
theorem rest41 : Solved r41.i r41.keep :=
  (.cons row_41_78_182_195 (.cons row_41_117_156_182 (.cons row_41_182_232_246 Solved.nil)))
theorem done41 : Finished t41 := .cons (r:=r41) (t:=t42) rest41 done42
theorem rest40 : Solved r40.i r40.keep :=
  (.cons row_40_78_182_195 (.cons row_40_117_156_182 (.cons row_40_142_182_222 (.cons row_40_182_233_240 Solved.nil))))
theorem done40 : Finished t40 := .cons (r:=r40) (t:=t41) rest40 done41
theorem rest39 : Solved r39.i r39.keep :=
  (.cons row_39_40_182_234 (.cons row_39_41_182_234 (.cons row_39_42_182_234 (.cons row_39_43_182_234 (.cons row_39_44_182_234 (.cons row_39_45_182_234 (.cons row_39_46_182_234 (.cons row_39_47_182_234 (.cons row_39_48_182_234 (.cons row_39_49_182_234 (.cons row_39_50_182_234 (.cons row_39_51_182_234 (.cons row_39_52_182_234 (.cons row_39_53_182_234 (.cons row_39_54_182_234 (.cons row_39_55_182_234 (.cons row_39_56_182_234 (.cons row_39_57_182_234 (.cons row_39_58_182_234 (.cons row_39_59_182_234 (.cons row_39_60_182_234 (.cons row_39_61_182_234 (.cons row_39_62_182_234 (.cons row_39_63_182_234 (.cons row_39_64_182_234 (.cons row_39_65_182_208 (.cons row_39_65_182_234 (.cons row_39_66_182_234 (.cons row_39_67_182_234 (.cons row_39_68_182_234 (.cons row_39_69_182_234 (.cons row_39_70_182_234 (.cons row_39_71_182_234 (.cons row_39_72_182_234 (.cons row_39_73_182_234 (.cons row_39_74_182_234 (.cons row_39_75_182_234 (.cons row_39_76_182_234 (.cons row_39_77_182_234 (.cons row_39_78_91_182 (.cons row_39_78_182_195 (.cons row_39_78_182_234 (.cons row_39_79_182_234 (.cons row_39_80_182_234 (.cons row_39_81_182_234 (.cons row_39_82_182_234 (.cons row_39_83_182_234 (.cons row_39_84_182_234 (.cons row_39_85_182_234 (.cons row_39_86_182_234 (.cons row_39_87_182_234 (.cons row_39_88_182_234 (.cons row_39_89_182_234 (.cons row_39_90_182_234 (.cons row_39_91_182_208 (.cons row_39_91_182_234 (.cons row_39_92_182_234 (.cons row_39_93_182_234 (.cons row_39_94_182_234 (.cons row_39_95_182_234 (.cons row_39_96_182_234 (.cons row_39_97_182_234 (.cons row_39_98_182_234 (.cons row_39_99_182_234 (.cons row_39_100_182_234 (.cons row_39_101_182_234 (.cons row_39_102_182_234 (.cons row_39_103_182_234 (.cons row_39_104_117_182 (.cons row_39_104_143_182 (.cons row_39_104_169_182 (.cons row_39_104_182_234 (.cons row_39_104_182_260 (.cons row_39_105_182_234 (.cons row_39_106_182_234 (.cons row_39_107_182_234 (.cons row_39_108_182_234 (.cons row_39_109_182_234 (.cons row_39_110_182_234 (.cons row_39_111_182_234 (.cons row_39_112_182_234 (.cons row_39_113_182_234 (.cons row_39_114_182_234 (.cons row_39_115_182_234 (.cons row_39_116_182_234 (.cons row_39_117_156_182 (.cons row_39_117_182_234 (.cons row_39_117_182_260 (.cons row_39_118_182_234 (.cons row_39_119_182_234 (.cons row_39_120_182_234 (.cons row_39_121_182_234 (.cons row_39_122_182_234 (.cons row_39_123_182_234 (.cons row_39_124_182_234 (.cons row_39_125_182_234 (.cons row_39_126_182_234 (.cons row_39_127_182_234 (.cons row_39_128_182_234 (.cons row_39_129_182_234 (.cons row_39_130_182_234 (.cons row_39_131_182_234 (.cons row_39_132_182_234 (.cons row_39_133_182_234 (.cons row_39_134_182_234 (.cons row_39_135_182_234 (.cons row_39_136_182_234 (.cons row_39_137_182_234 (.cons row_39_138_182_234 (.cons row_39_139_182_234 (.cons row_39_140_182_234 (.cons row_39_141_182_234 (.cons row_39_142_182_234 (.cons row_39_143_182_234 (.cons row_39_144_182_234 (.cons row_39_145_182_234 (.cons row_39_146_182_234 (.cons row_39_147_182_234 (.cons row_39_148_182_234 (.cons row_39_149_182_234 (.cons row_39_150_182_234 (.cons row_39_151_182_234 (.cons row_39_152_182_234 (.cons row_39_153_182_234 (.cons row_39_154_182_234 (.cons row_39_155_182_234 (.cons row_39_156_182_234 (.cons row_39_157_182_234 (.cons row_39_158_182_234 (.cons row_39_159_182_234 (.cons row_39_160_182_234 (.cons row_39_161_182_234 (.cons row_39_162_182_234 (.cons row_39_163_182_234 (.cons row_39_164_182_234 (.cons row_39_165_182_234 (.cons row_39_166_182_234 (.cons row_39_167_182_234 (.cons row_39_168_182_234 (.cons row_39_169_182_208 (.cons row_39_169_182_234 (.cons row_39_170_182_234 (.cons row_39_171_182_234 (.cons row_39_172_182_234 (.cons row_39_173_182_234 (.cons row_39_174_182_234 (.cons row_39_175_182_234 (.cons row_39_176_182_234 (.cons row_39_177_182_234 (.cons row_39_178_182_234 (.cons row_39_179_182_234 (.cons row_39_180_182_234 (.cons row_39_181_182_234 (.cons row_39_182_183_234 (.cons row_39_182_184_234 (.cons row_39_182_185_234 (.cons row_39_182_186_234 (.cons row_39_182_187_234 (.cons row_39_182_188_234 (.cons row_39_182_189_234 (.cons row_39_182_190_234 (.cons row_39_182_191_234 (.cons row_39_182_192_234 (.cons row_39_182_193_234 (.cons row_39_182_194_234 (.cons row_39_182_195_208 (.cons row_39_182_195_234 (.cons row_39_182_196_234 (.cons row_39_182_197_234 (.cons row_39_182_198_234 (.cons row_39_182_199_234 (.cons row_39_182_200_234 (.cons row_39_182_201_234 (.cons row_39_182_202_234 (.cons row_39_182_203_234 (.cons row_39_182_204_234 (.cons row_39_182_205_234 (.cons row_39_182_206_234 (.cons row_39_182_207_234 (.cons row_39_182_208_234 (.cons row_39_182_208_260 (.cons row_39_182_209_234 (.cons row_39_182_210_234 (.cons row_39_182_211_234 (.cons row_39_182_212_234 (.cons row_39_182_213_234 (.cons row_39_182_214_234 (.cons row_39_182_215_234 (.cons row_39_182_216_234 (.cons row_39_182_217_234 (.cons row_39_182_218_234 (.cons row_39_182_219_234 (.cons row_39_182_220_234 (.cons row_39_182_221_234 (.cons row_39_182_221_260 (.cons row_39_182_222_234 (.cons row_39_182_223_234 (.cons row_39_182_224_234 (.cons row_39_182_225_234 (.cons row_39_182_226_234 (.cons row_39_182_227_234 (.cons row_39_182_228_234 (.cons row_39_182_229_234 (.cons row_39_182_230_234 (.cons row_39_182_231_234 (.cons row_39_182_232_234 (.cons row_39_182_233_234 (.cons row_39_182_234_235 (.cons row_39_182_234_236 (.cons row_39_182_234_237 (.cons row_39_182_234_238 (.cons row_39_182_234_239 (.cons row_39_182_234_240 (.cons row_39_182_234_241 (.cons row_39_182_234_242 (.cons row_39_182_234_243 (.cons row_39_182_234_244 (.cons row_39_182_234_245 (.cons row_39_182_234_246 (.cons row_39_182_234_247 (.cons row_39_182_234_248 (.cons row_39_182_234_249 (.cons row_39_182_234_250 (.cons row_39_182_234_251 (.cons row_39_182_234_252 (.cons row_39_182_234_253 (.cons row_39_182_234_254 (.cons row_39_182_234_255 (.cons row_39_182_234_256 (.cons row_39_182_234_257 (.cons row_39_182_234_258 (.cons row_39_182_234_259 (.cons row_39_182_234_260 (.cons row_39_182_234_261 (.cons row_39_182_234_262 (.cons row_39_182_234_263 (.cons row_39_182_234_264 (.cons row_39_182_234_265 (.cons row_39_182_234_266 (.cons row_39_182_234_267 (.cons row_39_182_234_268 (.cons row_39_182_234_269 (.cons row_39_182_234_270 (.cons row_39_182_234_271 (.cons row_39_182_234_272 Solved.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem done39 : Finished t39 := .cons (r:=r39) (t:=t40) rest39 done40
theorem rest38 : Solved r38.i r38.keep :=
  (.cons row_38_39_182_234 (.cons row_38_78_182_195 (.cons row_38_117_156_182 (.cons row_38_144_182_220 (.cons row_38_182_228_235 Solved.nil)))))
theorem done38 : Finished t38 := .cons (r:=r38) (t:=t39) rest38 done39
theorem rest37 : Solved r37.i r37.keep :=
  (.cons row_37_39_182_234 (.cons row_37_78_182_195 (.cons row_37_117_156_182 (.cons row_37_182_222_236 Solved.nil))))
theorem done37 : Finished t37 := .cons (r:=r37) (t:=t38) rest37 done38
theorem rest36 : Solved r36.i r36.keep :=
  (.cons row_36_39_182_234 (.cons row_36_78_182_195 (.cons row_36_85_182_188 (.cons row_36_91_182_237 (.cons row_36_97_176_182 (.cons row_36_117_156_182 (.cons row_36_146_182_218 (.cons row_36_182_201_237 (.cons row_36_182_216_237 Solved.nil)))))))))
theorem done36 : Finished t36 := .cons (r:=r36) (t:=t37) rest36 done37
theorem rest35 : Solved r35.i r35.keep :=
  (.cons row_35_39_182_234 (.cons row_35_78_182_195 (.cons row_35_84_182_238 (.cons row_35_105_182_238 (.cons row_35_112_147_182 (.cons row_35_117_156_182 (.cons row_35_126_182_238 (.cons row_35_182_189_238 (.cons row_35_182_210_238 (.cons row_35_182_217_252 (.cons row_35_182_231_238 Solved.nil)))))))))))
theorem done35 : Finished t35 := .cons (r:=r35) (t:=t36) rest35 done36
theorem rest34 : Solved r34.i r34.keep :=
  (.cons row_34_39_182_234 (.cons row_34_78_182_195 (.cons row_34_117_156_182 (.cons row_34_148_182_216 (.cons row_34_182_204_239 Solved.nil)))))
theorem done34 : Finished t34 := .cons (r:=r34) (t:=t35) rest34 done35
theorem rest33 : Solved r33.i r33.keep :=
  (.cons row_33_39_182_234 (.cons row_33_78_182_195 (.cons row_33_91_182_240 (.cons row_33_117_156_182 (.cons row_33_120_153_182 (.cons row_33_182_198_240 (.cons row_33_182_207_240 Solved.nil)))))))
theorem done33 : Finished t33 := .cons (r:=r33) (t:=t34) rest33 done34
theorem rest32 : Solved r32.i r32.keep :=
  (.cons row_32_39_182_234 (.cons row_32_78_182_195 (.cons row_32_117_156_182 (.cons row_32_150_182_214 (.cons row_32_182_192_241 Solved.nil)))))
theorem done32 : Finished t32 := .cons (r:=r32) (t:=t33) rest32 done33
theorem rest31 : Solved r31.i r31.keep :=
  (.cons row_31_39_182_234 (.cons row_31_78_182_195 (.cons row_31_117_156_182 (.cons row_31_182_186_242 Solved.nil))))
theorem done31 : Finished t31 := .cons (r:=r31) (t:=t32) rest31 done32
theorem rest30 : Solved r30.i r30.keep :=
  (.cons row_30_39_182_234 (.cons row_30_78_182_195 (.cons row_30_86_182_187 (.cons row_30_91_182_243 (.cons row_30_96_177_182 (.cons row_30_117_156_182 (.cons row_30_152_182_212 (.cons row_30_180_182_243 (.cons row_30_182_213_243 Solved.nil)))))))))
theorem done30 : Finished t30 := .cons (r:=r30) (t:=t31) rest30 done31
theorem rest29 : Solved r29.i r29.keep :=
  (.cons row_29_39_182_234 (.cons row_29_78_182_195 (.cons row_29_117_156_182 (.cons row_29_174_182_244 Solved.nil))))
theorem done29 : Finished t29 := .cons (r:=r29) (t:=t30) rest29 done30
theorem rest28 : Solved r28.i r28.keep :=
  (.cons row_28_39_182_234 (.cons row_28_42_182_245 (.cons row_28_77_105_182 (.cons row_28_78_182_195 (.cons row_28_117_156_182 (.cons row_28_147_182_231 (.cons row_28_147_182_245 (.cons row_28_154_182_189 (.cons row_28_154_182_210 (.cons row_28_154_182_231 (.cons row_28_168_182_245 (.cons row_28_182_189_245 (.cons row_28_182_203_231 (.cons row_28_182_210_245 (.cons row_28_182_231_245 Solved.nil)))))))))))))))
theorem done28 : Finished t28 := .cons (r:=r28) (t:=t29) rest28 done29
theorem rest27 : Solved r27.i r27.keep :=
  (.cons row_27_39_182_234 (.cons row_27_78_182_195 (.cons row_27_91_182_246 (.cons row_27_117_156_182 (.cons row_27_123_150_182 (.cons row_27_162_182_246 (.cons row_27_182_219_246 Solved.nil)))))))
theorem done27 : Finished t27 := .cons (r:=r27) (t:=t28) rest27 done28
theorem rest26 : Solved r26.i r26.keep :=
  (.cons row_26_39_91_182 (.cons row_26_39_104_182 (.cons row_26_39_182_195 (.cons row_26_39_182_208 (.cons row_26_39_182_234 (.cons row_26_39_182_247 (.cons row_26_78_104_182 (.cons row_26_78_156_182 (.cons row_26_78_182_195 (.cons row_26_91_156_182 (.cons row_26_117_156_182 (.cons row_26_130_156_182 (.cons row_26_130_182_195 (.cons row_26_156_182_208 (.cons row_26_156_182_221 (.cons row_26_156_182_247 (.cons row_26_169_182_195 (.cons row_26_182_195_208 (.cons row_26_182_195_247 (.cons row_26_182_208_234 (.cons row_26_182_234_247 Solved.nil)))))))))))))))))))))
theorem done26 : Finished t26 := .cons (r:=r26) (t:=t27) rest26 done27
theorem rest25 : Solved r25.i r25.keep :=
  (.cons row_25_39_182_234 (.cons row_25_78_182_195 (.cons row_25_117_156_182 (.cons row_25_150_182_248 Solved.nil))))
theorem done25 : Finished t25 := .cons (r:=r25) (t:=t26) rest25 done26
theorem rest24 : Solved r24.i r24.keep :=
  (.cons row_24_39_182_234 (.cons row_24_78_182_195 (.cons row_24_87_182_186 (.cons row_24_91_182_249 (.cons row_24_95_178_182 (.cons row_24_117_156_182 (.cons row_24_144_182_249 (.cons row_24_158_182_206 (.cons row_24_182_225_249 Solved.nil)))))))))
theorem done24 : Finished t24 := .cons (r:=r24) (t:=t25) rest24 done25
theorem rest23 : Solved r23.i r23.keep :=
  (.cons row_23_39_182_234 (.cons row_23_78_182_195 (.cons row_23_117_156_182 (.cons row_23_138_182_250 Solved.nil))))
theorem done23 : Finished t23 := .cons (r:=r23) (t:=t24) rest23 done24
theorem rest22 : Solved r22.i r22.keep :=
  (.cons row_22_39_182_234 (.cons row_22_78_182_195 (.cons row_22_117_156_182 (.cons row_22_132_182_251 (.cons row_22_160_182_204 Solved.nil)))))
theorem done22 : Finished t22 := .cons (r:=r22) (t:=t23) rest22 done23
theorem rest21 : Solved r21.i r21.keep :=
  (.cons row_21_28_154_182 (.cons row_21_28_182_245 (.cons row_21_35_182_238 (.cons row_21_39_182_234 (.cons row_21_56_182_189 (.cons row_21_56_182_217 (.cons row_21_63_182_196 (.cons row_21_63_182_210 (.cons row_21_77_182_196 (.cons row_21_78_182_195 (.cons row_21_91_182_252 (.cons row_21_98_175_182 (.cons row_21_98_182_266 (.cons row_21_105_168_182 (.cons row_21_105_182_252 (.cons row_21_117_156_182 (.cons row_21_119_154_182 (.cons row_21_126_147_182 (.cons row_21_126_182_252 (.cons row_21_140_161_182 (.cons row_21_182_189_238 (.cons row_21_182_189_252 (.cons row_21_182_196_217 (.cons row_21_182_203_224 (.cons row_21_182_231_252 Solved.nil)))))))))))))))))))))))))
theorem done21 : Finished t21 := .cons (r:=r21) (t:=t22) rest21 done22
theorem rest20 : Solved r20.i r20.keep :=
  (.cons row_20_39_182_234 (.cons row_20_78_182_195 (.cons row_20_117_156_182 (.cons row_20_120_182_253 (.cons row_20_162_182_202 Solved.nil)))))
theorem done20 : Finished t20 := .cons (r:=r20) (t:=t21) rest20 done21
theorem rest19 : Solved r19.i r19.keep :=
  (.cons row_19_39_182_234 (.cons row_19_78_182_195 (.cons row_19_114_182_254 (.cons row_19_117_156_182 Solved.nil))))
theorem done19 : Finished t19 := .cons (r:=r19) (t:=t20) rest19 done20
theorem rest18 : Solved r18.i r18.keep :=
  (.cons row_18_39_182_234 (.cons row_18_78_182_195 (.cons row_18_88_182_185 (.cons row_18_91_182_255 (.cons row_18_94_179_182 (.cons row_18_108_182_255 (.cons row_18_117_156_182 (.cons row_18_164_182_200 (.cons row_18_182_237_255 Solved.nil)))))))))
theorem done18 : Finished t18 := .cons (r:=r18) (t:=t19) rest18 done19
theorem rest17 : Solved r17.i r17.keep :=
  (.cons row_17_39_182_234 (.cons row_17_78_182_195 (.cons row_17_102_182_256 (.cons row_17_117_156_182 Solved.nil))))
theorem done17 : Finished t17 := .cons (r:=r17) (t:=t18) rest17 done18
theorem rest16 : Solved r16.i r16.keep :=
  (.cons row_16_39_182_234 (.cons row_16_78_182_195 (.cons row_16_96_182_257 (.cons row_16_117_156_182 (.cons row_16_166_182_198 Solved.nil)))))
theorem done16 : Finished t16 := .cons (r:=r16) (t:=t17) rest16 done17
theorem rest15 : Solved r15.i r15.keep :=
  (.cons row_15_39_182_234 (.cons row_15_78_182_195 (.cons row_15_90_182_258 (.cons row_15_91_182_258 (.cons row_15_117_156_182 (.cons row_15_129_144_182 (.cons row_15_182_243_258 Solved.nil)))))))
theorem done15 : Finished t15 := .cons (r:=r15) (t:=t16) rest15 done16
theorem rest14 : Solved r14.i r14.keep :=
  (.cons row_14_21_35_182 (.cons row_14_21_63_182 (.cons row_14_21_182_196 (.cons row_14_21_182_259 (.cons row_14_39_182_234 (.cons row_14_63_182_259 (.cons row_14_78_182_195 (.cons row_14_84_182_259 (.cons row_14_117_156_182 (.cons row_14_147_182_196 (.cons row_14_147_182_259 (.cons row_14_168_182_196 (.cons row_14_168_182_259 (.cons row_14_175_182_189 (.cons row_14_182_196_231 (.cons row_14_182_231_259 (.cons row_14_182_252_259 Solved.nil)))))))))))))))))
theorem done14 : Finished t14 := .cons (r:=r14) (t:=t15) rest14 done15
theorem rest13 : Solved r13.i r13.keep :=
  (.cons row_13_26_39_182 (.cons row_13_39_182_234 (.cons row_13_39_182_260 (.cons row_13_78_182_195 (.cons row_13_78_182_260 (.cons row_13_117_156_182 (.cons row_13_117_182_260 (.cons row_13_130_182_234 (.cons row_13_156_169_182 (.cons row_13_156_182_260 (.cons row_13_169_182_234 (.cons row_13_182_195_208 Solved.nil))))))))))))
theorem done13 : Finished t13 := .cons (r:=r13) (t:=t14) rest13 done14
theorem rest12 : Solved r12.i r12.keep :=
  (.cons row_12_39_182_234 (.cons row_12_72_182_261 (.cons row_12_78_182_195 (.cons row_12_89_182_184 (.cons row_12_91_182_261 (.cons row_12_93_180_182 (.cons row_12_117_156_182 (.cons row_12_170_182_194 (.cons row_12_182_249_261 Solved.nil)))))))))
theorem done12 : Finished t12 := .cons (r:=r12) (t:=t13) rest12 done13
theorem rest11 : Solved r11.i r11.keep :=
  (.cons row_11_39_182_234 (.cons row_11_66_182_262 (.cons row_11_78_182_195 (.cons row_11_117_156_182 Solved.nil))))
theorem done11 : Finished t11 := .cons (r:=r11) (t:=t12) rest11 done12
theorem rest10 : Solved r10.i r10.keep :=
  (.cons row_10_39_182_234 (.cons row_10_60_182_263 (.cons row_10_78_182_195 (.cons row_10_117_156_182 (.cons row_10_172_182_192 Solved.nil)))))
theorem done10 : Finished t10 := .cons (r:=r10) (t:=t11) rest10 done11
theorem rest9 : Solved r9.i r9.keep :=
  (.cons row_9_39_182_234 (.cons row_9_54_182_264 (.cons row_9_78_182_195 (.cons row_9_91_182_264 (.cons row_9_117_156_182 (.cons row_9_132_141_182 (.cons row_9_182_255_264 Solved.nil)))))))
theorem done9 : Finished t9 := .cons (r:=r9) (t:=t10) rest9 done10
theorem rest8 : Solved r8.i r8.keep :=
  (.cons row_8_39_182_234 (.cons row_8_48_182_265 (.cons row_8_78_182_195 (.cons row_8_117_156_182 (.cons row_8_174_182_190 Solved.nil)))))
theorem done8 : Finished t8 := .cons (r:=r8) (t:=t9) rest8 done9
theorem rest7 : Solved r7.i r7.keep :=
  (.cons row_7_21_182_266 (.cons row_7_39_182_234 (.cons row_7_42_182_266 (.cons row_7_63_182_266 (.cons row_7_78_182_195 (.cons row_7_84_182_266 (.cons row_7_105_112_182 (.cons row_7_105_182_266 (.cons row_7_117_156_182 (.cons row_7_126_182_266 (.cons row_7_147_182_266 (.cons row_7_168_175_182 (.cons row_7_182_189_196 Solved.nil)))))))))))))
theorem done7 : Finished t7 := .cons (r:=r7) (t:=t8) rest7 done8
theorem rest6 : Solved r6.i r6.keep :=
  (.cons row_6_36_182_267 (.cons row_6_39_182_234 (.cons row_6_78_182_195 (.cons row_6_90_182_183 (.cons row_6_91_182_267 (.cons row_6_92_181_182 (.cons row_6_117_156_182 (.cons row_6_176_182_188 (.cons row_6_182_261_267 Solved.nil)))))))))
theorem done6 : Finished t6 := .cons (r:=r6) (t:=t7) rest6 done7
theorem rest5 : Solved r5.i r5.keep :=
  (.cons row_5_30_182_268 (.cons row_5_39_182_234 (.cons row_5_78_182_195 (.cons row_5_117_156_182 Solved.nil))))
theorem done5 : Finished t5 := .cons (r:=r5) (t:=t6) rest5 done6
theorem rest4 : Solved r4.i r4.keep :=
  (.cons row_4_24_182_269 (.cons row_4_39_182_234 (.cons row_4_78_182_195 (.cons row_4_117_156_182 (.cons row_4_178_182_186 Solved.nil)))))
theorem done4 : Finished t4 := .cons (r:=r4) (t:=t5) rest4 done5
theorem rest3 : Solved r3.i r3.keep :=
  (.cons row_3_18_182_270 (.cons row_3_39_182_234 (.cons row_3_78_182_195 (.cons row_3_91_182_270 (.cons row_3_117_156_182 (.cons row_3_135_138_182 (.cons row_3_182_267_270 Solved.nil)))))))
theorem done3 : Finished t3 := .cons (r:=r3) (t:=t4) rest3 done4
theorem rest2 : Solved r2.i r2.keep :=
  (.cons row_2_12_182_271 (.cons row_2_39_182_234 (.cons row_2_78_182_195 (.cons row_2_117_156_182 (.cons row_2_180_182_184 Solved.nil)))))
theorem done2 : Finished t2 := .cons (r:=r2) (t:=t3) rest2 done3
theorem rest1 : Solved r1.i r1.keep :=
  (.cons row_1_6_182_272 (.cons row_1_39_182_234 (.cons row_1_78_182_195 (.cons row_1_117_156_182 Solved.nil))))
theorem done1 : Finished t1 := .cons (r:=r1) (t:=t2) rest1 done2
end CyclicSchur.Four.Table

/-! Verify the 3,280,455 unordered triples by bit arithmetic in the kernel. -/
namespace CyclicSchur.Four.Table
set_option maxRecDepth 4000
set_option maxHeartbeats 60000000

theorem v273 : Checked t273 := .nil

theorem v272 : Checked t272 :=
  .cons (x:=r272) (t:=t273) (by decide +kernel) v273
theorem v271 : Checked t271 :=
  .cons (x:=r271) (t:=t272) (by decide +kernel) v272
theorem v270 : Checked t270 :=
  .cons (x:=r270) (t:=t271) (by decide +kernel) v271
theorem v269 : Checked t269 :=
  .cons (x:=r269) (t:=t270) (by decide +kernel) v270
theorem v268 : Checked t268 :=
  .cons (x:=r268) (t:=t269) (by decide +kernel) v269
theorem v267 : Checked t267 :=
  .cons (x:=r267) (t:=t268) (by decide +kernel) v268
theorem v266 : Checked t266 :=
  .cons (x:=r266) (t:=t267) (by decide +kernel) v267
theorem v265 : Checked t265 :=
  .cons (x:=r265) (t:=t266) (by decide +kernel) v266
theorem v264 : Checked t264 :=
  .cons (x:=r264) (t:=t265) (by decide +kernel) v265
theorem v263 : Checked t263 :=
  .cons (x:=r263) (t:=t264) (by decide +kernel) v264
theorem v262 : Checked t262 :=
  .cons (x:=r262) (t:=t263) (by decide +kernel) v263
theorem v261 : Checked t261 :=
  .cons (x:=r261) (t:=t262) (by decide +kernel) v262
theorem v260 : Checked t260 :=
  .cons (x:=r260) (t:=t261) (by decide +kernel) v261
theorem v259 : Checked t259 :=
  .cons (x:=r259) (t:=t260) (by decide +kernel) v260
theorem v258 : Checked t258 :=
  .cons (x:=r258) (t:=t259) (by decide +kernel) v259
theorem v257 : Checked t257 :=
  .cons (x:=r257) (t:=t258) (by decide +kernel) v258
theorem v256 : Checked t256 :=
  .cons (x:=r256) (t:=t257) (by decide +kernel) v257
theorem v255 : Checked t255 :=
  .cons (x:=r255) (t:=t256) (by decide +kernel) v256
theorem v254 : Checked t254 :=
  .cons (x:=r254) (t:=t255) (by decide +kernel) v255
theorem v253 : Checked t253 :=
  .cons (x:=r253) (t:=t254) (by decide +kernel) v254
theorem v252 : Checked t252 :=
  .cons (x:=r252) (t:=t253) (by decide +kernel) v253
theorem v251 : Checked t251 :=
  .cons (x:=r251) (t:=t252) (by decide +kernel) v252
theorem v250 : Checked t250 :=
  .cons (x:=r250) (t:=t251) (by decide +kernel) v251
theorem v249 : Checked t249 :=
  .cons (x:=r249) (t:=t250) (by decide +kernel) v250
theorem v248 : Checked t248 :=
  .cons (x:=r248) (t:=t249) (by decide +kernel) v249
theorem v247 : Checked t247 :=
  .cons (x:=r247) (t:=t248) (by decide +kernel) v248
theorem v246 : Checked t246 :=
  .cons (x:=r246) (t:=t247) (by decide +kernel) v247
theorem v245 : Checked t245 :=
  .cons (x:=r245) (t:=t246) (by decide +kernel) v246
theorem v244 : Checked t244 :=
  .cons (x:=r244) (t:=t245) (by decide +kernel) v245
theorem v243 : Checked t243 :=
  .cons (x:=r243) (t:=t244) (by decide +kernel) v244
theorem v242 : Checked t242 :=
  .cons (x:=r242) (t:=t243) (by decide +kernel) v243
theorem v241 : Checked t241 :=
  .cons (x:=r241) (t:=t242) (by decide +kernel) v242
theorem v240 : Checked t240 :=
  .cons (x:=r240) (t:=t241) (by decide +kernel) v241
theorem v239 : Checked t239 :=
  .cons (x:=r239) (t:=t240) (by decide +kernel) v240
theorem v238 : Checked t238 :=
  .cons (x:=r238) (t:=t239) (by decide +kernel) v239
theorem v237 : Checked t237 :=
  .cons (x:=r237) (t:=t238) (by decide +kernel) v238
theorem v236 : Checked t236 :=
  .cons (x:=r236) (t:=t237) (by decide +kernel) v237
theorem v235 : Checked t235 :=
  .cons (x:=r235) (t:=t236) (by decide +kernel) v236
theorem v234 : Checked t234 :=
  .cons (x:=r234) (t:=t235) (by decide +kernel) v235
theorem v233 : Checked t233 :=
  .cons (x:=r233) (t:=t234) (by decide +kernel) v234
theorem v232 : Checked t232 :=
  .cons (x:=r232) (t:=t233) (by decide +kernel) v233
theorem v231 : Checked t231 :=
  .cons (x:=r231) (t:=t232) (by decide +kernel) v232
theorem v230 : Checked t230 :=
  .cons (x:=r230) (t:=t231) (by decide +kernel) v231
theorem v229 : Checked t229 :=
  .cons (x:=r229) (t:=t230) (by decide +kernel) v230
theorem v228 : Checked t228 :=
  .cons (x:=r228) (t:=t229) (by decide +kernel) v229
theorem v227 : Checked t227 :=
  .cons (x:=r227) (t:=t228) (by decide +kernel) v228
theorem v226 : Checked t226 :=
  .cons (x:=r226) (t:=t227) (by decide +kernel) v227
theorem v225 : Checked t225 :=
  .cons (x:=r225) (t:=t226) (by decide +kernel) v226
theorem v224 : Checked t224 :=
  .cons (x:=r224) (t:=t225) (by decide +kernel) v225
theorem v223 : Checked t223 :=
  .cons (x:=r223) (t:=t224) (by decide +kernel) v224
theorem v222 : Checked t222 :=
  .cons (x:=r222) (t:=t223) (by decide +kernel) v223
theorem v221 : Checked t221 :=
  .cons (x:=r221) (t:=t222) (by decide +kernel) v222
theorem v220 : Checked t220 :=
  .cons (x:=r220) (t:=t221) (by decide +kernel) v221
theorem v219 : Checked t219 :=
  .cons (x:=r219) (t:=t220) (by decide +kernel) v220
theorem v218 : Checked t218 :=
  .cons (x:=r218) (t:=t219) (by decide +kernel) v219
theorem v217 : Checked t217 :=
  .cons (x:=r217) (t:=t218) (by decide +kernel) v218
theorem v216 : Checked t216 :=
  .cons (x:=r216) (t:=t217) (by decide +kernel) v217
theorem v215 : Checked t215 :=
  .cons (x:=r215) (t:=t216) (by decide +kernel) v216
theorem v214 : Checked t214 :=
  .cons (x:=r214) (t:=t215) (by decide +kernel) v215
theorem v213 : Checked t213 :=
  .cons (x:=r213) (t:=t214) (by decide +kernel) v214
theorem v212 : Checked t212 :=
  .cons (x:=r212) (t:=t213) (by decide +kernel) v213
theorem v211 : Checked t211 :=
  .cons (x:=r211) (t:=t212) (by decide +kernel) v212
theorem v210 : Checked t210 :=
  .cons (x:=r210) (t:=t211) (by decide +kernel) v211
theorem v209 : Checked t209 :=
  .cons (x:=r209) (t:=t210) (by decide +kernel) v210
theorem v208 : Checked t208 :=
  .cons (x:=r208) (t:=t209) (by decide +kernel) v209
theorem v207 : Checked t207 :=
  .cons (x:=r207) (t:=t208) (by decide +kernel) v208
theorem v206 : Checked t206 :=
  .cons (x:=r206) (t:=t207) (by decide +kernel) v207
theorem v205 : Checked t205 :=
  .cons (x:=r205) (t:=t206) (by decide +kernel) v206
theorem v204 : Checked t204 :=
  .cons (x:=r204) (t:=t205) (by decide +kernel) v205
theorem v203 : Checked t203 :=
  .cons (x:=r203) (t:=t204) (by decide +kernel) v204
theorem v202 : Checked t202 :=
  .cons (x:=r202) (t:=t203) (by decide +kernel) v203
theorem v201 : Checked t201 :=
  .cons (x:=r201) (t:=t202) (by decide +kernel) v202
theorem v200 : Checked t200 :=
  .cons (x:=r200) (t:=t201) (by decide +kernel) v201
theorem v199 : Checked t199 :=
  .cons (x:=r199) (t:=t200) (by decide +kernel) v200
theorem v198 : Checked t198 :=
  .cons (x:=r198) (t:=t199) (by decide +kernel) v199
theorem v197 : Checked t197 :=
  .cons (x:=r197) (t:=t198) (by decide +kernel) v198
theorem v196 : Checked t196 :=
  .cons (x:=r196) (t:=t197) (by decide +kernel) v197
theorem v195 : Checked t195 :=
  .cons (x:=r195) (t:=t196) (by decide +kernel) v196
theorem v194 : Checked t194 :=
  .cons (x:=r194) (t:=t195) (by decide +kernel) v195
theorem v193 : Checked t193 :=
  .cons (x:=r193) (t:=t194) (by decide +kernel) v194
theorem v192 : Checked t192 :=
  .cons (x:=r192) (t:=t193) (by decide +kernel) v193
theorem v191 : Checked t191 :=
  .cons (x:=r191) (t:=t192) (by decide +kernel) v192
theorem v190 : Checked t190 :=
  .cons (x:=r190) (t:=t191) (by decide +kernel) v191
theorem v189 : Checked t189 :=
  .cons (x:=r189) (t:=t190) (by decide +kernel) v190
theorem v188 : Checked t188 :=
  .cons (x:=r188) (t:=t189) (by decide +kernel) v189
theorem v187 : Checked t187 :=
  .cons (x:=r187) (t:=t188) (by decide +kernel) v188
theorem v186 : Checked t186 :=
  .cons (x:=r186) (t:=t187) (by decide +kernel) v187
theorem v185 : Checked t185 :=
  .cons (x:=r185) (t:=t186) (by decide +kernel) v186
theorem v184 : Checked t184 :=
  .cons (x:=r184) (t:=t185) (by decide +kernel) v185
theorem v183 : Checked t183 :=
  .cons (x:=r183) (t:=t184) (by decide +kernel) v184
theorem v181 : Checked t181 :=
  .cons (x:=r181) (t:=t183) (by decide +kernel) v183
theorem v180 : Checked t180 :=
  .cons (x:=r180) (t:=t181) (by decide +kernel) v181
theorem v179 : Checked t179 :=
  .cons (x:=r179) (t:=t180) (by decide +kernel) v180
theorem v178 : Checked t178 :=
  .cons (x:=r178) (t:=t179) (by decide +kernel) v179
theorem v177 : Checked t177 :=
  .cons (x:=r177) (t:=t178) (by decide +kernel) v178
theorem v176 : Checked t176 :=
  .cons (x:=r176) (t:=t177) (by decide +kernel) v177
theorem v175 : Checked t175 :=
  .cons (x:=r175) (t:=t176) (by decide +kernel) v176
theorem v174 : Checked t174 :=
  .cons (x:=r174) (t:=t175) (by decide +kernel) v175
theorem v173 : Checked t173 :=
  .cons (x:=r173) (t:=t174) (by decide +kernel) v174
theorem v172 : Checked t172 :=
  .cons (x:=r172) (t:=t173) (by decide +kernel) v173
theorem v171 : Checked t171 :=
  .cons (x:=r171) (t:=t172) (by decide +kernel) v172
theorem v170 : Checked t170 :=
  .cons (x:=r170) (t:=t171) (by decide +kernel) v171
theorem v169 : Checked t169 :=
  .cons (x:=r169) (t:=t170) (by decide +kernel) v170
theorem v168 : Checked t168 :=
  .cons (x:=r168) (t:=t169) (by decide +kernel) v169
theorem v167 : Checked t167 :=
  .cons (x:=r167) (t:=t168) (by decide +kernel) v168
theorem v166 : Checked t166 :=
  .cons (x:=r166) (t:=t167) (by decide +kernel) v167
theorem v165 : Checked t165 :=
  .cons (x:=r165) (t:=t166) (by decide +kernel) v166
theorem v164 : Checked t164 :=
  .cons (x:=r164) (t:=t165) (by decide +kernel) v165
theorem v163 : Checked t163 :=
  .cons (x:=r163) (t:=t164) (by decide +kernel) v164
theorem v162 : Checked t162 :=
  .cons (x:=r162) (t:=t163) (by decide +kernel) v163
theorem v161 : Checked t161 :=
  .cons (x:=r161) (t:=t162) (by decide +kernel) v162
theorem v160 : Checked t160 :=
  .cons (x:=r160) (t:=t161) (by decide +kernel) v161
theorem v159 : Checked t159 :=
  .cons (x:=r159) (t:=t160) (by decide +kernel) v160
theorem v158 : Checked t158 :=
  .cons (x:=r158) (t:=t159) (by decide +kernel) v159
theorem v157 : Checked t157 :=
  .cons (x:=r157) (t:=t158) (by decide +kernel) v158
theorem v156 : Checked t156 :=
  .cons (x:=r156) (t:=t157) (by decide +kernel) v157
theorem v155 : Checked t155 :=
  .cons (x:=r155) (t:=t156) (by decide +kernel) v156
theorem v154 : Checked t154 :=
  .cons (x:=r154) (t:=t155) (by decide +kernel) v155
theorem v153 : Checked t153 :=
  .cons (x:=r153) (t:=t154) (by decide +kernel) v154
theorem v152 : Checked t152 :=
  .cons (x:=r152) (t:=t153) (by decide +kernel) v153
theorem v151 : Checked t151 :=
  .cons (x:=r151) (t:=t152) (by decide +kernel) v152
theorem v150 : Checked t150 :=
  .cons (x:=r150) (t:=t151) (by decide +kernel) v151
theorem v149 : Checked t149 :=
  .cons (x:=r149) (t:=t150) (by decide +kernel) v150
theorem v148 : Checked t148 :=
  .cons (x:=r148) (t:=t149) (by decide +kernel) v149
theorem v147 : Checked t147 :=
  .cons (x:=r147) (t:=t148) (by decide +kernel) v148
theorem v146 : Checked t146 :=
  .cons (x:=r146) (t:=t147) (by decide +kernel) v147
theorem v145 : Checked t145 :=
  .cons (x:=r145) (t:=t146) (by decide +kernel) v146
theorem v144 : Checked t144 :=
  .cons (x:=r144) (t:=t145) (by decide +kernel) v145
theorem v143 : Checked t143 :=
  .cons (x:=r143) (t:=t144) (by decide +kernel) v144
theorem v142 : Checked t142 :=
  .cons (x:=r142) (t:=t143) (by decide +kernel) v143
theorem v141 : Checked t141 :=
  .cons (x:=r141) (t:=t142) (by decide +kernel) v142
theorem v140 : Checked t140 :=
  .cons (x:=r140) (t:=t141) (by decide +kernel) v141
theorem v139 : Checked t139 :=
  .cons (x:=r139) (t:=t140) (by decide +kernel) v140
theorem v138 : Checked t138 :=
  .cons (x:=r138) (t:=t139) (by decide +kernel) v139
theorem v137 : Checked t137 :=
  .cons (x:=r137) (t:=t138) (by decide +kernel) v138
theorem v136 : Checked t136 :=
  .cons (x:=r136) (t:=t137) (by decide +kernel) v137
theorem v135 : Checked t135 :=
  .cons (x:=r135) (t:=t136) (by decide +kernel) v136
theorem v134 : Checked t134 :=
  .cons (x:=r134) (t:=t135) (by decide +kernel) v135
theorem v133 : Checked t133 :=
  .cons (x:=r133) (t:=t134) (by decide +kernel) v134
theorem v132 : Checked t132 :=
  .cons (x:=r132) (t:=t133) (by decide +kernel) v133
theorem v131 : Checked t131 :=
  .cons (x:=r131) (t:=t132) (by decide +kernel) v132
theorem v130 : Checked t130 :=
  .cons (x:=r130) (t:=t131) (by decide +kernel) v131
theorem v129 : Checked t129 :=
  .cons (x:=r129) (t:=t130) (by decide +kernel) v130
theorem v128 : Checked t128 :=
  .cons (x:=r128) (t:=t129) (by decide +kernel) v129
theorem v127 : Checked t127 :=
  .cons (x:=r127) (t:=t128) (by decide +kernel) v128
theorem v126 : Checked t126 :=
  .cons (x:=r126) (t:=t127) (by decide +kernel) v127
theorem v125 : Checked t125 :=
  .cons (x:=r125) (t:=t126) (by decide +kernel) v126
theorem v124 : Checked t124 :=
  .cons (x:=r124) (t:=t125) (by decide +kernel) v125
theorem v123 : Checked t123 :=
  .cons (x:=r123) (t:=t124) (by decide +kernel) v124
theorem v122 : Checked t122 :=
  .cons (x:=r122) (t:=t123) (by decide +kernel) v123
theorem v121 : Checked t121 :=
  .cons (x:=r121) (t:=t122) (by decide +kernel) v122
theorem v120 : Checked t120 :=
  .cons (x:=r120) (t:=t121) (by decide +kernel) v121
theorem v119 : Checked t119 :=
  .cons (x:=r119) (t:=t120) (by decide +kernel) v120
theorem v118 : Checked t118 :=
  .cons (x:=r118) (t:=t119) (by decide +kernel) v119
theorem v117 : Checked t117 :=
  .cons (x:=r117) (t:=t118) (by decide +kernel) v118
theorem v116 : Checked t116 :=
  .cons (x:=r116) (t:=t117) (by decide +kernel) v117
theorem v115 : Checked t115 :=
  .cons (x:=r115) (t:=t116) (by decide +kernel) v116
theorem v114 : Checked t114 :=
  .cons (x:=r114) (t:=t115) (by decide +kernel) v115
theorem v113 : Checked t113 :=
  .cons (x:=r113) (t:=t114) (by decide +kernel) v114
theorem v112 : Checked t112 :=
  .cons (x:=r112) (t:=t113) (by decide +kernel) v113
theorem v111 : Checked t111 :=
  .cons (x:=r111) (t:=t112) (by decide +kernel) v112
theorem v110 : Checked t110 :=
  .cons (x:=r110) (t:=t111) (by decide +kernel) v111
theorem v109 : Checked t109 :=
  .cons (x:=r109) (t:=t110) (by decide +kernel) v110
theorem v108 : Checked t108 :=
  .cons (x:=r108) (t:=t109) (by decide +kernel) v109
theorem v107 : Checked t107 :=
  .cons (x:=r107) (t:=t108) (by decide +kernel) v108
theorem v106 : Checked t106 :=
  .cons (x:=r106) (t:=t107) (by decide +kernel) v107
theorem v105 : Checked t105 :=
  .cons (x:=r105) (t:=t106) (by decide +kernel) v106
theorem v104 : Checked t104 :=
  .cons (x:=r104) (t:=t105) (by decide +kernel) v105
theorem v103 : Checked t103 :=
  .cons (x:=r103) (t:=t104) (by decide +kernel) v104
theorem v102 : Checked t102 :=
  .cons (x:=r102) (t:=t103) (by decide +kernel) v103
theorem v101 : Checked t101 :=
  .cons (x:=r101) (t:=t102) (by decide +kernel) v102
theorem v100 : Checked t100 :=
  .cons (x:=r100) (t:=t101) (by decide +kernel) v101
theorem v99 : Checked t99 :=
  .cons (x:=r99) (t:=t100) (by decide +kernel) v100
theorem v98 : Checked t98 :=
  .cons (x:=r98) (t:=t99) (by decide +kernel) v99
theorem v97 : Checked t97 :=
  .cons (x:=r97) (t:=t98) (by decide +kernel) v98
theorem v96 : Checked t96 :=
  .cons (x:=r96) (t:=t97) (by decide +kernel) v97
theorem v95 : Checked t95 :=
  .cons (x:=r95) (t:=t96) (by decide +kernel) v96
theorem v94 : Checked t94 :=
  .cons (x:=r94) (t:=t95) (by decide +kernel) v95
theorem v93 : Checked t93 :=
  .cons (x:=r93) (t:=t94) (by decide +kernel) v94
theorem v92 : Checked t92 :=
  .cons (x:=r92) (t:=t93) (by decide +kernel) v93
theorem v91 : Checked t91 :=
  .cons (x:=r91) (t:=t92) (by decide +kernel) v92
theorem v90 : Checked t90 :=
  .cons (x:=r90) (t:=t91) (by decide +kernel) v91
theorem v89 : Checked t89 :=
  .cons (x:=r89) (t:=t90) (by decide +kernel) v90
theorem v88 : Checked t88 :=
  .cons (x:=r88) (t:=t89) (by decide +kernel) v89
theorem v87 : Checked t87 :=
  .cons (x:=r87) (t:=t88) (by decide +kernel) v88
theorem v86 : Checked t86 :=
  .cons (x:=r86) (t:=t87) (by decide +kernel) v87
theorem v85 : Checked t85 :=
  .cons (x:=r85) (t:=t86) (by decide +kernel) v86
theorem v84 : Checked t84 :=
  .cons (x:=r84) (t:=t85) (by decide +kernel) v85
theorem v83 : Checked t83 :=
  .cons (x:=r83) (t:=t84) (by decide +kernel) v84
theorem v82 : Checked t82 :=
  .cons (x:=r82) (t:=t83) (by decide +kernel) v83
theorem v81 : Checked t81 :=
  .cons (x:=r81) (t:=t82) (by decide +kernel) v82
theorem v80 : Checked t80 :=
  .cons (x:=r80) (t:=t81) (by decide +kernel) v81
theorem v79 : Checked t79 :=
  .cons (x:=r79) (t:=t80) (by decide +kernel) v80
theorem v78 : Checked t78 :=
  .cons (x:=r78) (t:=t79) (by decide +kernel) v79
theorem v77 : Checked t77 :=
  .cons (x:=r77) (t:=t78) (by decide +kernel) v78
theorem v76 : Checked t76 :=
  .cons (x:=r76) (t:=t77) (by decide +kernel) v77
theorem v75 : Checked t75 :=
  .cons (x:=r75) (t:=t76) (by decide +kernel) v76
theorem v74 : Checked t74 :=
  .cons (x:=r74) (t:=t75) (by decide +kernel) v75
theorem v73 : Checked t73 :=
  .cons (x:=r73) (t:=t74) (by decide +kernel) v74
theorem v72 : Checked t72 :=
  .cons (x:=r72) (t:=t73) (by decide +kernel) v73
theorem v71 : Checked t71 :=
  .cons (x:=r71) (t:=t72) (by decide +kernel) v72
theorem v70 : Checked t70 :=
  .cons (x:=r70) (t:=t71) (by decide +kernel) v71
theorem v69 : Checked t69 :=
  .cons (x:=r69) (t:=t70) (by decide +kernel) v70
theorem v68 : Checked t68 :=
  .cons (x:=r68) (t:=t69) (by decide +kernel) v69
theorem v67 : Checked t67 :=
  .cons (x:=r67) (t:=t68) (by decide +kernel) v68
theorem v66 : Checked t66 :=
  .cons (x:=r66) (t:=t67) (by decide +kernel) v67
theorem v65 : Checked t65 :=
  .cons (x:=r65) (t:=t66) (by decide +kernel) v66
theorem v64 : Checked t64 :=
  .cons (x:=r64) (t:=t65) (by decide +kernel) v65
theorem v63 : Checked t63 :=
  .cons (x:=r63) (t:=t64) (by decide +kernel) v64
theorem v62 : Checked t62 :=
  .cons (x:=r62) (t:=t63) (by decide +kernel) v63
theorem v61 : Checked t61 :=
  .cons (x:=r61) (t:=t62) (by decide +kernel) v62
theorem v60 : Checked t60 :=
  .cons (x:=r60) (t:=t61) (by decide +kernel) v61
theorem v59 : Checked t59 :=
  .cons (x:=r59) (t:=t60) (by decide +kernel) v60
theorem v58 : Checked t58 :=
  .cons (x:=r58) (t:=t59) (by decide +kernel) v59
theorem v57 : Checked t57 :=
  .cons (x:=r57) (t:=t58) (by decide +kernel) v58
theorem v56 : Checked t56 :=
  .cons (x:=r56) (t:=t57) (by decide +kernel) v57
theorem v55 : Checked t55 :=
  .cons (x:=r55) (t:=t56) (by decide +kernel) v56
theorem v54 : Checked t54 :=
  .cons (x:=r54) (t:=t55) (by decide +kernel) v55
theorem v53 : Checked t53 :=
  .cons (x:=r53) (t:=t54) (by decide +kernel) v54
theorem v52 : Checked t52 :=
  .cons (x:=r52) (t:=t53) (by decide +kernel) v53
theorem v51 : Checked t51 :=
  .cons (x:=r51) (t:=t52) (by decide +kernel) v52
theorem v50 : Checked t50 :=
  .cons (x:=r50) (t:=t51) (by decide +kernel) v51
theorem v49 : Checked t49 :=
  .cons (x:=r49) (t:=t50) (by decide +kernel) v50
theorem v48 : Checked t48 :=
  .cons (x:=r48) (t:=t49) (by decide +kernel) v49
theorem v47 : Checked t47 :=
  .cons (x:=r47) (t:=t48) (by decide +kernel) v48
theorem v46 : Checked t46 :=
  .cons (x:=r46) (t:=t47) (by decide +kernel) v47
theorem v45 : Checked t45 :=
  .cons (x:=r45) (t:=t46) (by decide +kernel) v46
theorem v44 : Checked t44 :=
  .cons (x:=r44) (t:=t45) (by decide +kernel) v45
theorem v43 : Checked t43 :=
  .cons (x:=r43) (t:=t44) (by decide +kernel) v44
theorem v42 : Checked t42 :=
  .cons (x:=r42) (t:=t43) (by decide +kernel) v43
theorem v41 : Checked t41 :=
  .cons (x:=r41) (t:=t42) (by decide +kernel) v42
theorem v40 : Checked t40 :=
  .cons (x:=r40) (t:=t41) (by decide +kernel) v41
theorem v39 : Checked t39 :=
  .cons (x:=r39) (t:=t40) (by decide +kernel) v40
theorem v38 : Checked t38 :=
  .cons (x:=r38) (t:=t39) (by decide +kernel) v39
theorem v37 : Checked t37 :=
  .cons (x:=r37) (t:=t38) (by decide +kernel) v38
theorem v36 : Checked t36 :=
  .cons (x:=r36) (t:=t37) (by decide +kernel) v37
theorem v35 : Checked t35 :=
  .cons (x:=r35) (t:=t36) (by decide +kernel) v36
theorem v34 : Checked t34 :=
  .cons (x:=r34) (t:=t35) (by decide +kernel) v35
theorem v33 : Checked t33 :=
  .cons (x:=r33) (t:=t34) (by decide +kernel) v34
theorem v32 : Checked t32 :=
  .cons (x:=r32) (t:=t33) (by decide +kernel) v33
theorem v31 : Checked t31 :=
  .cons (x:=r31) (t:=t32) (by decide +kernel) v32
theorem v30 : Checked t30 :=
  .cons (x:=r30) (t:=t31) (by decide +kernel) v31
theorem v29 : Checked t29 :=
  .cons (x:=r29) (t:=t30) (by decide +kernel) v30
theorem v28 : Checked t28 :=
  .cons (x:=r28) (t:=t29) (by decide +kernel) v29
theorem v27 : Checked t27 :=
  .cons (x:=r27) (t:=t28) (by decide +kernel) v28
theorem v26 : Checked t26 :=
  .cons (x:=r26) (t:=t27) (by decide +kernel) v27
theorem v25 : Checked t25 :=
  .cons (x:=r25) (t:=t26) (by decide +kernel) v26
theorem v24 : Checked t24 :=
  .cons (x:=r24) (t:=t25) (by decide +kernel) v25
theorem v23 : Checked t23 :=
  .cons (x:=r23) (t:=t24) (by decide +kernel) v24
theorem v22 : Checked t22 :=
  .cons (x:=r22) (t:=t23) (by decide +kernel) v23
theorem v21 : Checked t21 :=
  .cons (x:=r21) (t:=t22) (by decide +kernel) v22
theorem v20 : Checked t20 :=
  .cons (x:=r20) (t:=t21) (by decide +kernel) v21
theorem v19 : Checked t19 :=
  .cons (x:=r19) (t:=t20) (by decide +kernel) v20
theorem v18 : Checked t18 :=
  .cons (x:=r18) (t:=t19) (by decide +kernel) v19
theorem v17 : Checked t17 :=
  .cons (x:=r17) (t:=t18) (by decide +kernel) v18
theorem v16 : Checked t16 :=
  .cons (x:=r16) (t:=t17) (by decide +kernel) v17
theorem v15 : Checked t15 :=
  .cons (x:=r15) (t:=t16) (by decide +kernel) v16
theorem v14 : Checked t14 :=
  .cons (x:=r14) (t:=t15) (by decide +kernel) v15
theorem v13 : Checked t13 :=
  .cons (x:=r13) (t:=t14) (by decide +kernel) v14
theorem v12 : Checked t12 :=
  .cons (x:=r12) (t:=t13) (by decide +kernel) v13
theorem v11 : Checked t11 :=
  .cons (x:=r11) (t:=t12) (by decide +kernel) v12
theorem v10 : Checked t10 :=
  .cons (x:=r10) (t:=t11) (by decide +kernel) v11
theorem v9 : Checked t9 :=
  .cons (x:=r9) (t:=t10) (by decide +kernel) v10
theorem v8 : Checked t8 :=
  .cons (x:=r8) (t:=t9) (by decide +kernel) v9
theorem v7 : Checked t7 :=
  .cons (x:=r7) (t:=t8) (by decide +kernel) v8
theorem v6 : Checked t6 :=
  .cons (x:=r6) (t:=t7) (by decide +kernel) v7
theorem v5 : Checked t5 :=
  .cons (x:=r5) (t:=t6) (by decide +kernel) v6
theorem v4 : Checked t4 :=
  .cons (x:=r4) (t:=t5) (by decide +kernel) v5
theorem v3 : Checked t3 :=
  .cons (x:=r3) (t:=t4) (by decide +kernel) v4
theorem v2 : Checked t2 :=
  .cons (x:=r2) (t:=t3) (by decide +kernel) v3
theorem v1 : Checked t1 :=
  .cons (x:=r1) (t:=t2) (by decide +kernel) v2
end CyclicSchur.Four.Table

/-! End-to-end reduction of the four-split row under the five-colour
Schur premise alone. No extra Ramsey bound or external table premise. -/
namespace CyclicSchur.Four
open Transfer Obstruction

theorem only18 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (n : (splits w).length = 4) : splits w ∈ listed :=
  conclusion Table.exactIndex Table.v1 Table.done1 five pr n

theorem sizeCheck : listed.length = 18 ∧ listed.Nodup := by decide +kernel

end CyclicSchur.Four

/-! Independent proof of the three forced low endpoints for each of
the 18 listed supports. Only the five-colour premise is used. -/
namespace CyclicSchur.Four.Low
open Obstruction Transfer
set_option maxHeartbeats 5000000

private theorem row_13_130_182_234 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [13,130,182,234]) : w 13 = w 546 ∧ w 130 = w 546 ∧ w 234 = w 546 := by
  have h0 := mustFail pr sd (S:=[13,130,312,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[130,182,234,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[13,182,312,416]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[234,364,416,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[13,234,364,416]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[130,312,364,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,312,416,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[13,312,364,416]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[13,130,182,312]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[13,182,234,416]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[312,364,416,533]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 13 533 (by decide)
  have f1 := forbidden pr 130 182 (by decide)
  have f2 := forbidden pr 130 234 (by decide)
  have f3 := forbidden pr 130 416 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 234 (by decide)
  have f6 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_14_182_196_231 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [14,182,196,231]) : w 14 = w 546 ∧ w 196 = w 546 ∧ w 231 = w 546 := by
  have h0 := mustFail pr sd (S:=[14,182,231,350]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[196,315,364,532]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[182,196,231,532]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[231,350,364,532]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[14,182,315,350]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[14,196,315,364]) (by decide +kernel)
    (absent five (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,196,315,532]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[315,350,364,532]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[196,231,364,532]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[14,231,350,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have f0 := forbidden pr 14 182 (by decide)
  have f1 := forbidden pr 14 350 (by decide)
  have f2 := forbidden pr 14 532 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 350 (by decide)
  have f5 := forbidden pr 196 350 (by decide)
  have f6 := forbidden pr 231 315 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_26_130_182_195 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [26,130,182,195]) : w 26 = w 546 ∧ w 130 = w 546 ∧ w 195 = w 546 := by
  have h0 := mustFail pr sd (S:=[26,130,182,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[195,364,416,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,182,195,416]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[130,351,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,351,364,416]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[130,182,195,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,351,416,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[26,130,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[26,195,364,416]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[130,195,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[26,182,351,416]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[130,182,351,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,195,416,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[351,364,416,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 520 (by decide)
  have f1 := forbidden pr 130 416 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 195 351 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_26_156_182_208 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [26,156,182,208]) : w 26 = w 546 ∧ w 156 = w 546 ∧ w 208 = w 546 := by
  have h0 := mustFail pr sd (S:=[26,182,338,390]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[156,182,208,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[208,364,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[26,156,338,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[338,364,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,208,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[156,182,338,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,208,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 156 (by decide)
  have f1 := forbidden pr 26 182 (by decide)
  have f2 := forbidden pr 26 364 (by decide)
  have f3 := forbidden pr 26 520 (by decide)
  have f4 := forbidden pr 156 208 (by decide)
  have f5 := forbidden pr 156 364 (by decide)
  have f6 := forbidden pr 156 390 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  have f8 := forbidden pr 182 338 (by decide)
  have f9 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_26_156_182_221 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [26,156,182,221]) : w 26 = w 546 ∧ w 156 = w 546 ∧ w 221 = w 546 := by
  have h0 := mustFail pr sd (S:=[26,156,325,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[182,221,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[26,182,325,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[156,182,325,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[221,364,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,182,221,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[156,182,221,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[325,364,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[26,221,364,390]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[156,221,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,325,390,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 156 (by decide)
  have f1 := forbidden pr 26 364 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 156 364 (by decide)
  have f4 := forbidden pr 156 390 (by decide)
  have f5 := forbidden pr 182 182 (by decide)
  have f6 := forbidden pr 221 325 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_26_182_195_208 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [26,182,195,208]) : w 26 = w 546 ∧ w 195 = w 546 ∧ w 208 = w 546 := by
  have h0 := mustFail pr sd (S:=[26,182,195,338]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[208,351,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[182,195,208,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[195,338,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[26,182,338,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[26,208,351,364]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,208,351,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[338,351,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[195,208,364,520]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[26,195,338,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have f0 := forbidden pr 26 182 (by decide)
  have f1 := forbidden pr 26 338 (by decide)
  have f2 := forbidden pr 26 520 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 338 (by decide)
  have f5 := forbidden pr 195 351 (by decide)
  have f6 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_39_104_182_260 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [39,104,182,260]) : w 39 = w 546 ∧ w 104 = w 546 ∧ w 260 = w 546 := by
  have h0 := mustFail pr sd (S:=[39,104,286,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[104,182,260,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,182,286,442]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[260,364,442,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[39,260,364,442]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[104,286,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,286,442,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[39,286,364,442]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[39,104,182,286]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,182,260,442]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[286,364,442,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 104 182 (by decide)
  have f2 := forbidden pr 104 260 (by decide)
  have f3 := forbidden pr 104 442 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 260 (by decide)
  have f6 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem impossible39_182_208_286 (five : FiveBound) : ¬graph [39,182,208,286] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(130,208,208)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(52,208,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (130,130,260) := forbiddenTriple p 130 130 286 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only
private theorem impossible39_208_286_364 (five : FiveBound) : ¬graph [39,208,286,364] := by
  rintro ⟨f,L,p⟩
  have e0 := demands p five 1 437 5 [(130,208,208)] (by decide) (by decide) (by decide +kernel)
  have e1 := demands p five 1 115 19 [(52,208,260)] (by decide) (by decide) (by decide +kernel)
  have n0 : ¬same f (130,130,260) := forbiddenTriple p 130 130 286 (by decide +kernel)
  simp [same] at e0 e1 n0
  grind only
private theorem row_39_182_208_260 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [39,182,208,260]) : w 39 = w 546 ∧ w 208 = w 546 ∧ w 260 = w 546 := by
  have h0 := mustFail pr sd (S:=[39,182,260,338]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[208,286,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[39,286,338,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[182,208,260,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[182,286,338,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[260,338,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[39,182,208,286]) (by decide +kernel)
    (impossible39_182_208_286 five)
  have h7 := mustFail pr sd (S:=[39,260,338,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[208,260,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[39,208,286,364]) (by decide +kernel)
    (impossible39_208_286_364 five)
  have h10 := mustFail pr sd (S:=[39,182,286,338]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,208,286,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,260,338,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[286,338,364,507]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 39 507 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f2 := forbidden pr 208 338 (by decide)
  have f3 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_52_117_130_182 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [52,117,130,182]) : w 52 = w 546 ∧ w 117 = w 546 ∧ w 130 = w 546 := by
  have h0 := mustFail pr sd (S:=[52,117,182,416]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[52,130,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[117,130,182,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[364,416,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[52,182,416,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[117,364,416,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[130,182,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[117,182,416,494]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[52,117,364,416]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,130,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,416,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 130 (by decide)
  have f1 := forbidden pr 52 364 (by decide)
  have f2 := forbidden pr 52 494 (by decide)
  have f3 := forbidden pr 117 429 (by decide)
  have f4 := forbidden pr 130 364 (by decide)
  have f5 := forbidden pr 130 416 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_52_117_182_260 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [52,117,182,260]) : w 52 = w 546 ∧ w 117 = w 546 ∧ w 260 = w 546 := by
  have h0 := mustFail pr sd (S:=[52,117,182,286]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[260,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,182,260,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[117,286,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[52,286,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[117,182,260,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,286,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[52,117,286,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[52,260,364,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[117,260,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[52,182,286,429]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[117,182,286,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,260,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[286,364,429,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 494 (by decide)
  have f1 := forbidden pr 117 429 (by decide)
  have f2 := forbidden pr 182 182 (by decide)
  have f3 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_52_130_182_234 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [52,130,182,234]) : w 52 = w 546 ∧ w 130 = w 546 ∧ w 234 = w 546 := by
  have h0 := mustFail pr sd (S:=[52,182,312,416]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[130,182,234,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[234,364,416,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[52,130,312,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[312,364,416,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[52,234,364,416]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[130,182,312,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,234,416,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 130 (by decide)
  have f1 := forbidden pr 52 182 (by decide)
  have f2 := forbidden pr 52 364 (by decide)
  have f3 := forbidden pr 52 494 (by decide)
  have f4 := forbidden pr 130 234 (by decide)
  have f5 := forbidden pr 130 364 (by decide)
  have f6 := forbidden pr 130 416 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  have f8 := forbidden pr 182 312 (by decide)
  have f9 := forbidden pr 234 312 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_52_182_195_208 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [52,182,195,208]) : w 52 = w 546 ∧ w 195 = w 546 ∧ w 208 = w 546 := by
  have h0 := mustFail pr sd (S:=[52,182,195,338]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[208,351,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[52,182,208,351]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[195,338,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[52,338,351,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[182,195,208,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,338,351,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[52,195,338,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[52,208,351,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[195,208,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[52,182,338,351]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h11 := mustFail pr sd (S:=[182,195,338,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h12 := mustFail pr sd (S:=[182,208,351,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h13 := mustFail pr sd (S:=[338,351,364,494]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 52 494 (by decide)
  have f1 := forbidden pr 182 182 (by decide)
  have f2 := forbidden pr 195 351 (by decide)
  have f3 := forbidden pr 208 338 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_56_105_182_238 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [56,105,182,238]) : w 56 = w 546 ∧ w 105 = w 546 ∧ w 238 = w 546 := by
  have h0 := mustFail pr sd (S:=[56,105,182,308]) (by decide +kernel)
    (absent five (u:=95) (v:=23) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[238,364,441,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[105,182,238,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[105,308,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[56,182,308,441]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[56,238,364,441]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,238,441,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[308,364,441,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[105,238,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[56,105,308,364]) (by decide +kernel)
    (absent five (u:=95) (v:=23) (by decide) (by decide +kernel))
  have f0 := forbidden pr 56 182 (by decide)
  have f1 := forbidden pr 56 308 (by decide)
  have f2 := forbidden pr 56 490 (by decide)
  have f3 := forbidden pr 105 441 (by decide)
  have f4 := forbidden pr 182 182 (by decide)
  have f5 := forbidden pr 182 308 (by decide)
  have f6 := forbidden pr 238 308 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_56_182_231_238 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [56,182,231,238]) : w 56 = w 546 ∧ w 231 = w 546 ∧ w 238 = w 546 := by
  have h0 := mustFail pr sd (S:=[56,182,231,308]) (by decide +kernel)
    (absent five (u:=415) (v:=25) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[238,315,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[182,231,238,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[231,308,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[56,182,308,315]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[56,238,315,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,238,315,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[308,315,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[231,238,364,490]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[56,231,308,364]) (by decide +kernel)
    (absent five (u:=415) (v:=25) (by decide) (by decide +kernel))
  have f0 := forbidden pr 56 182 (by decide)
  have f1 := forbidden pr 56 308 (by decide)
  have f2 := forbidden pr 56 490 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 308 (by decide)
  have f5 := forbidden pr 231 315 (by decide)
  have f6 := forbidden pr 238 308 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_65_78_104_182 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [65,78,104,182]) : w 65 = w 546 ∧ w 78 = w 546 ∧ w 104 = w 546 := by
  have h0 := mustFail pr sd (S:=[65,78,182,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[78,104,364,481]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[65,104,182,468]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[364,442,468,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[65,364,442,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,182,442,481]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[104,182,468,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[65,182,442,468]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[65,78,364,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[65,104,364,468]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h10 := mustFail pr sd (S:=[182,442,468,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 65 481 (by decide)
  have f1 := forbidden pr 78 104 (by decide)
  have f2 := forbidden pr 78 364 (by decide)
  have f3 := forbidden pr 78 468 (by decide)
  have f4 := forbidden pr 104 364 (by decide)
  have f5 := forbidden pr 104 442 (by decide)
  have f6 := forbidden pr 182 182 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_65_182_234_247 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [65,182,234,247]) : w 65 = w 546 ∧ w 234 = w 546 ∧ w 247 = w 546 := by
  have h0 := mustFail pr sd (S:=[65,182,299,312]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[234,299,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[182,247,312,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[65,247,312,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[65,182,234,299]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[299,312,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,234,247,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[234,247,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[65,234,299,364]) (by decide +kernel)
    (absent five (u:=113) (v:=29) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[247,312,364,481]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 65 182 (by decide)
  have f1 := forbidden pr 65 299 (by decide)
  have f2 := forbidden pr 65 481 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 299 (by decide)
  have f5 := forbidden pr 234 312 (by decide)
  have f6 := forbidden pr 247 299 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_78_104_182_260 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [78,104,182,260]) : w 78 = w 546 ∧ w 104 = w 546 ∧ w 260 = w 546 := by
  have h0 := mustFail pr sd (S:=[78,182,286,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[104,182,260,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[260,364,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[78,104,286,364]) (by decide +kernel)
    (absent five (u:=115) (v:=19) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[286,364,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,260,364,442]) (by decide +kernel)
    (absent five (u:=149) (v:=11) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[104,182,286,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[182,260,442,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 104 (by decide)
  have f1 := forbidden pr 78 182 (by decide)
  have f2 := forbidden pr 78 364 (by decide)
  have f3 := forbidden pr 78 468 (by decide)
  have f4 := forbidden pr 104 260 (by decide)
  have f5 := forbidden pr 104 364 (by decide)
  have f6 := forbidden pr 104 442 (by decide)
  have f7 := forbidden pr 182 182 (by decide)
  have f8 := forbidden pr 182 286 (by decide)
  have f9 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

private theorem row_78_182_247_260 (five : FiveBound) {w : Paint} (pr : Proper 546 w)
    (sd : splits w = [78,182,247,260]) : w 78 = w 546 ∧ w 247 = w 546 ∧ w 260 = w 546 := by
  have h0 := mustFail pr sd (S:=[78,182,247,286]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have h1 := mustFail pr sd (S:=[260,299,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h2 := mustFail pr sd (S:=[182,247,260,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h3 := mustFail pr sd (S:=[247,286,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h4 := mustFail pr sd (S:=[78,182,286,299]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h5 := mustFail pr sd (S:=[78,260,299,364]) (by decide +kernel)
    (absent five (u:=437) (v:=5) (by decide) (by decide +kernel))
  have h6 := mustFail pr sd (S:=[182,260,299,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h7 := mustFail pr sd (S:=[286,299,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h8 := mustFail pr sd (S:=[247,260,364,468]) (by decide +kernel)
    (absent five (u:=1) (v:=1) (by decide) (by decide +kernel))
  have h9 := mustFail pr sd (S:=[78,247,286,364]) (by decide +kernel)
    (absent five (u:=257) (v:=17) (by decide) (by decide +kernel))
  have f0 := forbidden pr 78 182 (by decide)
  have f1 := forbidden pr 78 286 (by decide)
  have f2 := forbidden pr 78 468 (by decide)
  have f3 := forbidden pr 182 182 (by decide)
  have f4 := forbidden pr 182 286 (by decide)
  have f5 := forbidden pr 247 299 (by decide)
  have f6 := forbidden pr 260 286 (by decide)
  simp only [fails,Nat.reduceSub,Nat.reduceAdd,or_false] at *
  grind only

theorem endpoints {w : Paint} (five : FiveBound) (pr : Proper 546 w)
    (h : splits w ∈ listed) : ∀ x ∈ splits w, x ≠ 182 → w x = w 546 := by
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · have v := row_13_130_182_234 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_14_182_196_231 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_26_130_182_195 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_26_156_182_208 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_26_156_182_221 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_26_182_195_208 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_39_104_182_260 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_39_182_208_260 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_52_117_130_182 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_52_117_182_260 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_52_130_182_234 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_52_182_195_208 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_56_105_182_238 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_56_182_231_238 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_65_78_104_182 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_65_182_234_247 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_78_104_182_260 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
  · have v := row_78_182_247_260 five pr h
    rw [h]
    simp only [List.mem_cons,List.not_mem_nil]
    grind only
end CyclicSchur.Four.Low

end Eser546
