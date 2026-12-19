/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitRelations
import ClassicalSchur.ThreeSplitWalkCert

/-!
# Small link certificates for the seven relations

Each check tests a proposed cut against all the edges arising from a
directed pair. The one relation needing three parts additionally uses
the eleven-point walk. A block containing only the two variable steps
is checked separately, since its colour need not contain 182.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

variable {c : Colouring} {i j : Colour} {a b : Nat} {P : List Nat}

private def pairSide (a : Nat) :=
  if a == 91 then [91,364] else side [182,a]

private def findCut (P : List Nat) (a b : Nat) :=
  cutOK P a b || cutOK P b (opposite b) ||
    cutOK P 182 364 || cutOK P a (opposite a)

private def check (a b : Nat) : Bool :=
  let P := [182,a,b]
  !decide (extra b) || a == b || a == opposite b ||
    (findCut [a,b] a b &&
      (findCut P a b || ((182 + 2*a + b) % 546 == 0 && tripleOK P)))

private theorem pair_checked :
    reps.all (fun a => crosses [182,a] [] (pairSide a)) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem checked : reps.all (fun a => (variants a).all (check a)) = true := by
  simp only [reps,List.all_cons,List.all_nil,Bool.and_eq_true_iff,and_true]
  repeat' first | apply And.intro | decide +kernel

private theorem cases_of_relation (ha : a ∈ reps) (hb : extra b)
    (ne : a ≠ b) (no : a ≠ opposite b) (rel : b ∈ variants a) :
    findCut [a,b] a b = true ∧
      (findCut [182,a,b] a b = true ∨
        (182 + 2*a + b) % 546 = 0 ∧ tripleOK [182,a,b] = true) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked a ha) b rel
  simpa [check,hb,ne,no] using h

private theorem of_findCut (f : Frame c i P) (h : findCut P a b = true) : Cut c i := by
  simp only [findCut,Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> exact cutOK_sound f h

/-- The two estimates needed when two exceptional labels share the
colour of 182, or the two other labels form their own block. -/
structure Small (c : Colouring) (i : Colour) : Prop where
  mono : Bound c [i] 4
  pair : ∀ j, Clean c j → Bound c [i,j] 10

theorem Cut.small (h : Cut c i) : Small c i := ⟨h.mono,fun _ => h.pair⟩

private theorem small_of_scale {u v : Nat} (hu : Unit u) (hv : Unit v)
    (back : ∀ x, x < 546 → scale v (scale u x) = x)
    (h : Small (fun d => c (scale v d)) i) : Small c i :=
  ⟨scale_bound hu back h.mono,
    fun _ hc => scale_bound hu back (h.pair _ (scale_clean hv hc))⟩

private theorem resolve (f : Frame c i [182,a,b]) (ha : a ∈ reps) (hb : extra b)
    (rel : b ∈ variants a) : Small c i := by
  obtain ⟨ne,nd⟩ := (List.nodup_cons.mp (List.nodup_append.mp f.distinct).1)
  have ab : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
  have no : a ≠ opposite b :=
    (List.nodup_append.mp f.distinct).2.2 a (by simp) (opposite b) (by simp)
  rcases (cases_of_relation ha hb ab no rel).2 with h | ⟨e,h⟩
  · exact (of_findCut f h).small
  have parts := tripleOK_sound f h
  have hp : Triple [182,a,b] := ⟨rfl,fun _ hd => (f.signed_live _ hd).1,f.distinct⟩
  exact ⟨parts.mono,fun _ => parts.pair
    (fun _ => no_balance hp (walk_checked ha hb e))⟩

private theorem resolve_two (f : Frame c i [a,b]) (ha : a ∈ reps) (hb : extra b)
    (rel : b ∈ variants a) : Small c i := by
  have ab : a ≠ b := fun h =>
    (List.nodup_cons.mp (List.nodup_append.mp f.distinct).1).1 (by simp [h])
  have no : a ≠ opposite b :=
    (List.nodup_append.mp f.distinct).2.2 a (by simp) (opposite b) (by simp)
  exact (of_findCut f (cases_of_relation ha hb ab no rel).1).small

private theorem rel_three (f : Frame c i [182,a,b]) (ha : extra a) (hb : extra b)
    (rel : b ∈ variants a) : Small c i := by
  obtain ⟨u,hu,hm⟩ := normalize ha
  obtain ⟨v,hv,back⟩ := hu.back
  have fs := f.rescale hu hv back
  simp only [List.map_cons,List.map_nil,hu.third] at fs
  exact small_of_scale hu hv back (resolve fs hm (hu.extra hb) (scale_variants hu ha rel))

private theorem rel_two (f : Frame c i [a,b]) (ha : extra a) (hb : extra b)
    (rel : b ∈ variants a) : Small c i := by
  obtain ⟨u,hu,hm⟩ := normalize ha
  obtain ⟨v,hv,back⟩ := hu.back
  exact small_of_scale hu hv back
    (resolve_two (f.rescale hu hv back) hm (hu.extra hb) (scale_variants hu ha rel))

private theorem regular (f : Frame c i P) (s : Separate P) : Small c i :=
  Cut.small ⟨[],by simp,by simp,f.bipartite s⟩

theorem three_block (f : Frame c i [182,a,b]) (ha : extra a) (hb : extra b) :
    Small c i := by
  by_cases h : b ∈ variants a
  · exact rel_three f ha hb h
  by_cases r : a ∈ variants b
  · have nd := f.distinct
    have sw : Frame c i [182,b,a] := f.swap
      (by intro d hd; simp at *; grind) (by intro d hd; simp at *; grind) (by
        simp [signed,List.nodup_cons] at nd ⊢
        grind)
    exact rel_three sw hb ha r
  have no := (List.nodup_append.mp f.distinct).2.2 a (by simp) (opposite b) (by simp)
  exact regular f (separated ha hb no h r)

theorem two_block (f : Frame c i [a,b]) (ha : extra a) (hb : extra b) : Small c i := by
  by_cases h : b ∈ variants a
  · exact rel_two f ha hb h
  by_cases r : a ∈ variants b
  · have nd := f.distinct
    have sw : Frame c i [b,a] := f.swap
      (by intro d hd; simp at *; grind) (by intro d hd; simp at *; grind) (by
        simp [signed,List.nodup_cons] at nd ⊢
        grind)
    exact rel_two sw hb ha r
  have no := (List.nodup_append.mp f.distinct).2.2 a (by simp) (opposite b) (by simp)
  have s := separated ha hb no h r
  apply regular f
  intro x hx y hy
  have sub : [a,b] ⊆ [182,a,b] := fun {_} => List.mem_cons_of_mem _
  have t := s x (sub hx) y (sub hy)
  exact ⟨fun he => t.1 (sub he),fun u hu v hv => t.2 u (sub hu) v (sub hv)⟩

theorem third_block (f : Frame c i [182,a]) (ha : extra a) :
    Bound c [i] 3 ∧ ∀ j, Clean c j → Bound c [i,j] 8 := by
  obtain ⟨u,hu,hm⟩ := normalize ha
  obtain ⟨v,hv,back⟩ := hu.back
  have fs := f.rescale hu hv back
  simp only [List.map_cons,List.map_nil,hu.third] at fs
  have pt := crosses_sound fs (List.all_eq_true.mp pair_checked _ hm)
  exact ⟨scale_bound hu back pt.mono,
    fun _ hc => scale_bound hu back (pt.pair (scale_clean hv hc))⟩

theorem single_block (f : Frame c i [a]) (ha : extra a) : Bound c [i] 3 := by
  apply TwoParts.mono (f.bipartite _)
  simp [Separate,shift,opposite]
  unfold extra pos at ha
  omega

theorem third_cover (f : Frame c i [182]) : Cover c i [182] := by
  intro x y l
  obtain ⟨a,ha,b,hb,_,_,he⟩ := f.arcs _ _ l
  obtain rfl := List.mem_singleton.mp ha
  obtain rfl := List.mem_singleton.mp hb
  simp [Arc,shift,opposite] at he ⊢
  grind

end ClassicalSchur.ThreeSplit.Cycle
