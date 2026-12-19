/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitCases

/-!
# Counting by the colours of the three exceptional steps

A tag records which exceptional steps have a given colour. The degree
recurrence operates on the tags, so its numerical check has no vertex
or colour enumeration. One unit of slack is available whenever equality
would force an impossible translation.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

inductive Tag where
  | clean    -- no exceptional step
  | third    -- 182 alone
  | single   -- one other step
  | joined   -- 182 and one other step
  | double   -- the two other steps
  | triple   -- the whole support
  deriving DecidableEq, Repr

def Tag.loss : Tag → Nat
  | .clean => 0
  | .third => 1
  | .single => 2
  | .joined | .double => 4
  | .triple => 6

def Tag.mono : Tag → Nat
  | .clean => 2
  | .third | .single | .joined => 3
  | .double | .triple => 4

def Tag.fits (n : Nat) : Tag → Bool
  | .clean => true
  | .third | .joined | .triple => n * 182 % 546 == 0
  | .single => reps.any fun d => n * d % 546 == 0
  | .double => reps.any fun d => 6 * d % 546 != 0 && n * d % 546 == 0

structure Profile (c : Colouring) (i : Colour) (k : Tag) : Prop where
  cut : ∃ D, D.length = k.loss ∧ Cover c i D ∧
    ∀ n : Nat, (∀ d ∈ D, n*d % 546 = 0) → Tag.fits n k = true
  mono : Bound c [i] k.mono
  joined : k = .joined → ∀ j, Clean c j → Bound c [i,j] 8
  triple : k = .triple → ∀ j, Clean c j → Bound c [i,j] 10

variable {α β : Type}

/-- Remove each position in turn, retaining repetitions of a tag. -/
def picks : List α → List (α × List α)
  | [] => []
  | x :: xs => (x,xs) :: (picks xs).map fun p => (p.1,x :: p.2)

private theorem picks_map (f : α → β) (A : List α) :
    picks (A.map f) = (picks A).map (fun p => (f p.1,p.2.map f)) := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,picks,ih,List.map_map]
    rfl

private theorem pick {x : α} {A : List α} (h : x ∈ A) :
    ∃ B, (x,B) ∈ picks A := by
  induction A with
  | nil => simp at h
  | cons y A ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨A,by simp [picks]⟩
    obtain ⟨B,hb⟩ := ih h
    exact ⟨y :: B,List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,hb,rfl⟩))⟩

private theorem pick_spec {x : α} {A B : List α} (h : (x,B) ∈ picks A) :
    x ∈ A ∧ B ⊆ A ∧ A.length = B.length+1 ∧ ∀ y ∈ A, y ≠ x → y ∈ B := by
  induction A generalizing B with
  | nil => simp [picks] at h
  | cons a A ih =>
    rw [picks,List.mem_cons] at h
    rcases h with e | m
    · cases e
      exact ⟨by simp,fun {_} => List.mem_cons_of_mem _,rfl,
        fun _ hy ne => (List.mem_cons.mp hy).resolve_left ne⟩
    obtain ⟨⟨y,C⟩,hC,e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨hy,sub,len,rest⟩ := ih hC
    refine ⟨by simp [hy],?_,by simp [len],?_⟩
    · intro z hz
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right fun m => sub m)
    · intro z hz ne
      exact List.mem_cons.mpr ((List.mem_cons.mp hz).imp_right fun m => rest _ m ne)

def reduce (child : List Tag → Nat) (K : List Tag) :=
  let n := 1 + ((picks K).map fun p => p.1.loss + child p.2).sum
  if K.all (Tag.fits n) then n else n-1

def capacity : Nat → List Tag → Nat
  | 0, _ => 1
  | n+1, K =>
    match K with
    | [k] => k.mono
    | [.joined,.clean] => 8
    | [.triple,.clean] => 10
    | _ => reduce (capacity n) K

open Tag in
theorem capacities :
    capacity 5 [triple,clean,clean,clean,clean] = 531 ∧
    capacity 5 [double,third,clean,clean,clean] = 538 ∧
    capacity 5 [joined,single,clean,clean,clean] = 537 ∧
    capacity 5 [third,single,single,clean,clean] = 525 := by
  decide +kernel


abbrev Entry := Colour × Tag

def Profiles (c : Colouring) (A : List Entry) : Prop :=
  ∀ e ∈ A, Profile c e.1 e.2

variable {c : Colouring} {A : List Entry} {i : Colour}

theorem Profile.clean (p : Profile c i .clean) : Clean c i := by
  obtain ⟨D,hd,h,_⟩ := p.cut
  have : D = [] := List.eq_nil_of_length_eq_zero hd
  rwa [this] at h

private theorem recursion (pro : Profiles c A) {child : List Tag → Nat}
    (ih : ∀ p ∈ picks A, Bound c (p.2.map Prod.fst) (child (p.2.map Prod.snd))) :
    Bound c (A.map Prod.fst) (reduce child (A.map Prod.snd)) := by
  let cost := fun p : Entry × List Entry => p.1.2.loss + child (p.2.map Prod.snd)
  let n := 1 + ((picks A).map cost).sum
  have nr : reduce child (A.map Prod.snd) =
      if (A.map Prod.snd).all (Tag.fits n) then n else n-1 := by
    unfold reduce
    rw [picks_map,List.map_map]
    rfl
  rw [nr]
  intro X cl
  have at_h (h : Nat) (hh : h ∈ X) :
      X.length ≤ n ∧ (X.length = n → ∀ p ∈ picks A,
        cost p ≤ (nbr c X h p.1.1).length) := by
    have counts := count_cover (picks A) (X.erase h)
      (fun p x => decide (c (gap h x) = p.1.1)) cost (by
        intro x hx
        have ne : h ≠ x := fun e => cl.nd.not_mem_erase (a := h) (e ▸ hx)
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp (cl.edge h hh x (List.mem_of_mem_erase hx) ne)
        obtain ⟨B,hB⟩ := pick ha
        exact ⟨(a,B),hB,decide_eq_true eq.symm⟩) (by
        rintro ⟨e,B⟩ hp
        obtain ⟨he,_,_,rest⟩ := pick_spec hp
        obtain ⟨D,size,cov,_⟩ := (pro e he).cut
        have sub : ∀ j ∈ A.map Prod.fst, j ≠ e.1 → j ∈ B.map Prod.fst := by
          intro j hj ne
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
          exact List.mem_map.mpr ⟨a,rest a ha (fun eq => ne (eq ▸ rfl)),rfl⟩
        have limit := (covered_degree cl hh cov sub (ih _ hp)).1
        rw [size] at limit
        exact limit)
    rw [List.length_erase_of_mem hh] at counts
    unfold n
    exact ⟨by omega,fun he => counts.2 (by omega)⟩
  have limit : X.length ≤ n := by
    by_cases hz : X = []
    · simp [hz]
    obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ hz
    exact (at_h _ hh).1
  split
  · exact limit
  rename_i bad
  by_cases eq : X.length = n
  · exfalso
    apply bad
    apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    obtain ⟨B,hB⟩ := pick ha
    obtain ⟨D,size,cov,fit⟩ := (pro a ha).cut
    apply fit
    intro d hd
    rw [← eq]
    apply card_step cl.nd cl.small
    intro h hh
    have rest := (pick_spec hB).2.2.2
    have sub : ∀ j ∈ A.map Prod.fst, j ≠ a.1 → j ∈ B.map Prod.fst := by
      intro j hj ne
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      exact List.mem_map.mpr ⟨b,rest b hb (fun e => ne (e ▸ rfl)),rfl⟩
    apply (covered_degree cl hh cov sub (ih _ hB)).2 _ d hd
    rw [size]
    exact (at_h _ hh).2 eq _ hB
  · omega

theorem palette (pro : Profiles c A) (n : Nat) (len : A.length = n) :
    Bound c (A.map Prod.fst) (capacity n (A.map Prod.snd)) := by
  induction n generalizing A with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst A
    exact empty_bound c
  | succ n ih =>
    have step : Bound c (A.map Prod.fst) (reduce (capacity n) (A.map Prod.snd)) := by
      apply recursion pro
      rintro ⟨e,B⟩ hp
      obtain ⟨_,sub,size,_⟩ := pick_spec hp
      change A.length = B.length + 1 at size
      exact ih (A := B) (fun b hb => pro b (sub hb)) (by omega)
    unfold capacity
    split
    · rename_i k hk
      match A with
      | [e] =>
        simp at hk
        subst k
        exact (pro e (by simp)).mono
      | [] | _ :: _ :: _ => simp at hk
    · rename_i hk
      match A with
      | [e,f] =>
        obtain ⟨he,hf⟩ : e.2 = .joined ∧ f.2 = .clean := by simpa using hk
        exact (pro e (by simp)).joined he _ (Profile.clean (by rw [← hf]; exact pro f (by simp)))
      | [] | [_] | _ :: _ :: _ :: _ => simp at hk
    · rename_i hk
      match A with
      | [e,f] =>
        obtain ⟨he,hf⟩ : e.2 = .triple ∧ f.2 = .clean := by simpa using hk
        exact (pro e (by simp)).triple he _ (Profile.clean (by rw [← hf]; exact pro f (by simp)))
      | [] | [_] | _ :: _ :: _ :: _ => simp at hk
    · exact step

end ClassicalSchur.ThreeSplit.Cycle
