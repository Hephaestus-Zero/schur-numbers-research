/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitDegree

/-!
# Two or three independent parts of a link

In a clique on red and a triangle-free second colour, each independent
part of the red link contributes at most two red neighbours. For a red
clique the corresponding number is one. The same counting argument works
in both situations.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

variable {c : Colouring} {i j : Colour} {B : List Colour} {k h : Nat}
  {X D P : List Nat}

def TwoParts (c : Colouring) (i : Colour) (D : List Nat) : Prop :=
  ∃ side : Nat → Bool, ∀ x y, Link c i x y → x ∈ D ∨ y ∈ D ∨ side x ≠ side y

/-- A bipartite link after deleting at most two nonzero offsets. -/
def Cut (c : Colouring) (i : Colour) : Prop :=
  ∃ D, D.length ≤ 2 ∧ (∀ d ∈ D, pos d) ∧ TwoParts c i D

private theorem free_part (cl : Clique c (i :: B) X) (hh : h ∈ X)
    (b : Bound c B k) (p : Nat → Bool)
    (free : ∀ x y, Link c i x y → p x = true → p y = true → False) :
    ((nbr c X h i).filter (fun x => p (gap h x))).length ≤ k := by
  apply b
  refine omit_colour cl hh (List.filter_sublist.nodup (nbr_nd cl.nd))
    List.filter_sublist.subset ?_ ?_
  · intro j hj ne
    exact (List.mem_cons.mp hj).resolve_left ne
  · intro x hx y hy e
    exact free _ _ e (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).2

private theorem two_degree (parts : TwoParts c i D)
    (cl : Clique c (i :: B) X) (hh : h ∈ X) (b : Bound c B k) :
    (nbr c X h i).length ≤ D.length + 2*k ∧
    (D.length + 2*k ≤ (nbr c X h i).length → ∀ d ∈ D, shift h d ∈ X) := by
  obtain ⟨side,hs⟩ := parts
  let N := nbr c X h i
  let hit := fun x => decide (gap h x ∈ D)
  let part := fun t x => decide (x ∉ D ∧ side x = t)
  have small (t : Bool) := free_part cl hh b (part t) (by
    intro x y e hx hy
    obtain ⟨nx,ex⟩ := of_decide_eq_true hx
    obtain ⟨ny,ey⟩ := of_decide_eq_true hy
    exact ((hs x y e).resolve_left nx |>.resolve_left ny) (ex.trans ey.symm))
  have left := quota (D := D) cl hh ((List.filter_sublist (p := hit)).nodup
      (nbr_nd (c := c) (h := h) (i := i) cl.nd))
    (fun {_} hx => ((mem_nbr cl.nd).mp (List.mem_filter.mp hx).1).1)
    (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  have right := (count_cover [true,false] (N.filter fun x => !(hit x))
    (fun t x => decide (side (gap h x) = t)) (fun _ => k) (by
      intro x _
      exact ⟨side (gap h x),by cases side (gap h x) <;> simp,by simp⟩) (by
      intro t _
      rw [List.filter_filter]
      simpa [N,hit,part,Bool.and_comm] using small t)).1
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at right
  have := splitLength N hit
  unfold N at *
  exact ⟨by omega, fun _ => left.2 (by omega)⟩

theorem TwoParts.degree (parts : TwoParts c i []) (cl : Clique c (i :: B) X)
    (hh : h ∈ X) (b : Bound c B k) : (nbr c X h i).length ≤ 2*k := by
  simpa only [List.length_nil,Nat.zero_add] using (two_degree parts cl hh b).1

private theorem other_degree (cl : Clique c [i,j] X) (hh : h ∈ X)
    (clean : Clean c j) {m : Nat} (mono : Bound c [i] m) :
    ∀ a ∈ [j], (nbr c X h a).length ≤ m := by
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  have r := (covered_degree cl hh clean (B := [i]) (by simp) mono).1
  simpa using r

/-- A two-offset deletion would give equality at 5 or 11. Both numbers
are coprime to 546, so either translation would have to be zero. -/
private theorem cut_bound (cut : Cut c i) (cl : Clique c (i :: B) X)
    (b : Bound c B k) {m n : Nat}
    (other : ∀ h ∈ X, ∀ j ∈ B, (nbr c X h j).length ≤ m)
    (size : n = 1 + (2 + 2*k) + B.length * m) (target : n = 5 ∨ n = 11) :
    X.length < n := by
  obtain ⟨D,hd,hp,parts⟩ := cut
  by_cases lt : X.length < n
  · exact lt
  have sat (h : Nat) (hh : h ∈ X) :
      X.length = n ∧ D.length = 2 ∧ ∀ d ∈ D, shift h d ∈ X := by
    have := at_vertex cl hh m (other h hh)
    obtain ⟨le,eq⟩ := two_degree parts cl hh b
    exact ⟨by omega, by omega, eq (by omega)⟩
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ (show X ≠ [] by intro e; simp [e] at lt; omega)
  obtain ⟨hn,ht,_⟩ := sat h hh
  obtain ⟨d,dd⟩ := List.exists_mem_of_ne_nil _ (show D ≠ [] by intro e; simp [e] at ht)
  have eq := card_step (d := d) cl.nd cl.small (fun v hv => (sat v hv).2.2 d dd)
  obtain ⟨_,_⟩ := hp d dd
  rw [hn] at eq
  rcases target with rfl | rfl <;> omega

theorem Cut.mono (cut : Cut c i) : Bound c [i] 4 := by
  intro X cl
  exact Nat.le_of_lt_succ (cut_bound cut cl (empty_bound c) (m := 0) (by simp) rfl (.inl rfl))

theorem Cut.pair (cut : Cut c i) (clean : Clean c j) : Bound c [i,j] 10 := by
  intro X cl
  exact Nat.le_of_lt_succ (cut_bound cut cl (one_bound clean)
    (fun _ hh => other_degree cl hh clean cut.mono) rfl (.inr rfl))

theorem TwoParts.mono (parts : TwoParts c i []) : Bound c [i] 3 := by
  intro X cl
  by_cases e : X = []
  · simp [e]
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ e
  have := at_vertex cl hh 0 (by simp)
  have := (two_degree parts cl hh (empty_bound c)).1
  simp at *
  omega

theorem TwoParts.pair (parts : TwoParts c i []) (clean : Clean c j) : Bound c [i,j] 8 := by
  intro X cl
  by_cases e : X = []
  · simp [e]
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ e
  have := at_vertex cl hh 3 (other_degree cl hh clean parts.mono)
  have := (two_degree parts cl hh (one_bound clean)).1
  simp at *
  omega


def opposite (d : Nat) := 546 - d
def signed (P : List Nat) := P ++ P.map opposite

/-- The positive and negative steps form two independent parts.
Everything off the signed support forms the third. -/
structure ThreeParts (c : Colouring) (i : Colour) (P : List Nat) : Prop where
  live : ∀ d ∈ signed P, pos d ∧ c d = i
  free : ∀ D ∈ [P, P.map opposite], ∀ x y, Link c i x y → x ∈ D → y ∈ D → False
  cover : Cover c i (signed P)

def Balanced (P X : List Nat) : Prop :=
  ∀ h ∈ X, ∀ D ∈ [P, P.map opposite], (X.filter fun x => decide (gap h x ∈ D)).length = 2

private theorem three_degree (parts : ThreeParts c i P) (cl : Clique c (i :: B) X)
    (hh : h ∈ X) (b : Bound c B k) :
    (nbr c X h i).length ≤ 3*k ∧
    (3*k ≤ (nbr c X h i).length → ∀ D ∈ [P,P.map opposite],
      (X.filter fun x => decide (gap h x ∈ D)).length = k) := by
  let tag : Option (List Nat) → Nat → Bool
    | some D, d => decide (d ∈ D)
    | none, d => decide (d ∉ signed P)
  let L := [some P, some (P.map opposite), none]
  have low (t : Option (List Nat)) (ht : t ∈ L) :
      ((nbr c X h i).filter (fun x => tag t (gap h x))).length ≤ k := by
    apply free_part cl hh b
    intro x y e hx hy
    cases t with
    | some D =>
      exact parts.free D (by simpa [L] using ht) x y e (of_decide_eq_true hx)
        (of_decide_eq_true hy)
    | none =>
      simp [tag] at hx hy
      exact (parts.cover x y e).elim hx hy
  have count := count_cover L (nbr c X h i) (fun t x => tag t (gap h x)) (fun _ => k) (by
    intro x _
    by_cases hx : gap h x ∈ signed P
    · rcases List.mem_append.mp hx with p | p
      · exact ⟨some P,by simp [L],decide_eq_true p⟩
      · exact ⟨some (P.map opposite),by simp [L],decide_eq_true p⟩
    · exact ⟨none,by simp [L],decide_eq_true hx⟩) low
  have size : (L.map (fun _ => k)).sum = 3*k := by simp [L]; omega
  rw [size] at count
  refine ⟨count.1, ?_⟩
  intro hn D hd
  have m : some D ∈ L := by simpa [L] using hd
  have eq : ((nbr c X h i).filter (fun x => tag (some D) (gap h x))).length = k :=
    Nat.le_antisymm (low _ m) (count.2 hn _ m)
  have sub (d : Nat) (hm : d ∈ D) : d ∈ signed P := by
    simp at hd
    rcases hd with rfl | rfl <;> simp [signed,hm]
  have ds := (List.filter_sublist (p := fun x => decide (gap h x ∈ D))).nodup cl.nd
  have dt := (List.filter_sublist (p := fun x => tag (some D) (gap h x))).nodup
    (nbr_nd (c := c) (h := h) (i := i) cl.nd)
  rw [← eq]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup ds dt).mpr
  intro x
  rw [List.mem_filter, List.mem_filter, mem_nbr cl.nd]
  refine ⟨fun ⟨hx,he⟩ => ?_, fun h => ⟨h.1.1,h.2⟩⟩
  obtain ⟨hd',hc⟩ := parts.live _ (sub _ (of_decide_eq_true he))
  have ne : h ≠ x := by
    intro z
    have := cl.small x hx
    unfold pos gap at hd'
    omega
  exact ⟨⟨hx,ne,hc⟩,he⟩

theorem ThreeParts.mono (parts : ThreeParts c i P) : Bound c [i] 4 := by
  intro X cl
  by_cases e : X = []
  · simp [e]
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ e
  have := at_vertex cl hh 0 (by simp)
  have := (three_degree parts cl hh (empty_bound c)).1
  simp at *
  omega

theorem ThreeParts.pair (parts : ThreeParts c i P)
    (exclude : ∀ X : List Nat, X.Nodup → (∀ x ∈ X, x < 546) → X.length = 11 →
      Balanced P X → False) (clean : Clean c j) : Bound c [i,j] 10 := by
  intro X cl
  by_cases small : X.length ≤ 10
  · exact small
  have sat (h : Nat) (hh : h ∈ X) :
      X.length = 11 ∧ ∀ D ∈ [P,P.map opposite],
        (X.filter fun x => decide (gap h x ∈ D)).length = 2 := by
    have := at_vertex cl hh 4 (other_degree cl hh clean parts.mono)
    obtain ⟨le,eq⟩ := three_degree parts cl hh (one_bound clean)
    simp at *
    exact ⟨by omega, eq (by omega)⟩
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ (show X ≠ [] by intro e; simp [e] at small)
  exact False.elim (exclude X cl.nd cl.small (sat _ hh).1 (fun v hv => (sat _ hv).2))

end ClassicalSchur.ThreeSplit.Cycle
