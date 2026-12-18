/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitFrame

/-!
# Checking a partition from directed steps

At most six unordered pairs, including repetitions, generate all the
triangles of a block. Each pair gives at most three undirected link edges.
Two necessary tests can discard a putative third label: its double cannot
be in the block if it is ordinary, and the 182-colour cannot contain an
entire nonzero coset of the order-three subgroup.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

variable {c : Colouring} {i : Colour} {P D : List Nat} {x y t : Nat}

theorem opp_mem (f : Frame c i P) (h : x ∈ signed P) : opposite x ∈ signed P := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,h,rfl⟩))
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  rw [opp_opp (f.live a ha).1]
  exact List.mem_append.mpr (.inl ha)

def allowed (P : List Nat) (t : Nat) : Bool :=
  let S := signed P
  S.contains t ||
    (!S.contains (shift t t) &&
      !(S.contains 182 && S.contains (shift t 182) && S.contains (shift t 364)))

theorem Frame.allowed (f : Frame c i P) (pt : pos t) (ht : c t = i) :
    allowed P t = true := by
  by_cases m : t ∈ signed P
  · simp [Cycle.allowed,m]
  have dbl : shift t t ∉ signed P := by
    intro hm
    obtain ⟨ps,he⟩ := f.signed_live _ hm
    have ne : t ≠ opposite t := by
      unfold pos opposite shift at *
      omega
    have gap_eq : gap t (opposite t) = opposite (shift t t) := by
      unfold pos opposite gap shift at *
      omega
    have l : Link c i t (opposite t) :=
      ⟨pt,pt.opp,ne,ht,(f.symm _ pt).trans ht,by rw [gap_eq,f.symm _ ps,he]⟩
    rcases f.cover _ _ l with h | h
    · exact m h
    · exact m (by simpa only [opp_opp pt] using opp_mem f h)
  have no : 182 ∈ signed P → shift t 182 ∈ signed P → shift t 364 ∉ signed P := by
    intro hq h1 h2
    have cq := (f.signed_live _ hq).2
    exact f.orbit t pt (fun e => m (e ▸ hq)) (fun e => m (e ▸ opp_mem f hq))
      (ht.trans cq.symm) ((f.signed_live _ h1).2.trans cq.symm)
      ((f.signed_live _ h2).2.trans cq.symm)
  simp [Cycle.allowed,m,dbl]
  grind

def audit (P : List Nat) (ok : Nat → Nat → Bool) : Bool :=
  P.all fun a => P.all fun b =>
    let t := shift a b
    !allowed P t ||
      (ok a (opposite b) && ok a t && ok (opposite a) (opposite t))

private theorem checked (f : Frame c i P) {ok : Nat → Nat → Bool}
    (sym : ∀ x y, ok x y = true → ok y x = true)
    (h : audit P ok = true) (l : Link c i x y) : ok x y = true := by
  obtain ⟨a,ha,b,hb,pt,ct,e⟩ := f.arcs _ _ l
  have r := List.all_eq_true.mp (List.all_eq_true.mp h _ ha) _ hb
  simp only [f.allowed pt ct,Bool.not_true,Bool.false_or,Bool.and_eq_true_iff] at r
  have go {x y} (he : Arc x y a b) : ok x y = true := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact r.1.1
    · exact r.1.2
    · exact r.2
  exact e.elim go (fun he => sym _ _ (go he))

/-- The natural first part consists of the steps and the negatives of their
possible pair sums. The second part is the complement. -/
def side (P : List Nat) : List Nat :=
  P ++ P.flatMap fun a =>
    P.filterMap fun b =>
      let t := shift a b
      if allowed P t then some (opposite t) else none

def crosses (P D L : List Nat) : Bool :=
  audit P fun x y => D.contains x || D.contains y || (L.contains x != L.contains y)

theorem crosses_sound (f : Frame c i P) {L : List Nat} (h : crosses P D L = true) :
    TwoParts c i D := by
  refine ⟨L.contains,?_⟩
  intro x y l
  unfold crosses at h
  have e := checked f (by intro a b; simp; grind) h l
  simp at e ⊢
  grind

def cutOK (P : List Nat) (d e : Nat) : Bool :=
  decide (0 < d ∧ d < 546 ∧ 0 < e ∧ e < 546) && crosses P [d,e] (side P)

theorem cutOK_sound (f : Frame c i P) (h : cutOK P x y = true) : Cut c i := by
  obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨[x,y],by simp,?_,crosses_sound f e⟩
  have := of_decide_eq_true p
  simp [pos]
  omega

def tripleOK (P : List Nat) : Bool :=
  let N := P.map opposite
  audit P fun x y => !(P.contains x && P.contains y) && !(N.contains x && N.contains y)

theorem tripleOK_sound (f : Frame c i P) (h : tripleOK P = true) :
    ThreeParts c i P := by
  refine ⟨f.signed_live,?_,f.cover⟩
  intro D hd x y l hx hy
  unfold tripleOK at h
  have e := checked f (by intro a b; simp; grind) h l
  simp at hd e
  rcases hd with rfl | rfl <;> grind

/-- With no signed step equal to a pair sum and no two pair sums
opposite, the entire link is bipartite. -/
def Separate (P : List Nat) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, shift a b ∉ P ∧
    ∀ d ∈ P, ∀ e ∈ P, shift a b ≠ opposite (shift d e)

theorem Frame.bipartite (f : Frame c i P) (s : Separate P) : TwoParts c i [] := by
  let L := P ++ P.flatMap fun a => P.map fun b => opposite (shift a b)
  have inside {a : Nat} (ha : a ∈ P) : L.contains a = true :=
    List.contains_iff_mem.mpr (List.mem_append.mpr (.inl ha))
  have outside {a : Nat} (ha : a ∈ P) : L.contains (opposite a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases List.mem_append.mp (List.contains_iff_mem.mp h) with hm | hm
    · exact (List.nodup_append.mp f.distinct).2.2 _ hm _
        (List.mem_map.mpr ⟨a,ha,rfl⟩) rfl
    obtain ⟨d,hd,ht⟩ := List.mem_flatMap.mp hm
    obtain ⟨e,he,hde⟩ := List.mem_map.mp ht
    have lt : shift d e < 546 := Nat.mod_lt _ (by decide)
    have := (f.live a ha).1.2
    exact (s d hd e he).1 (by rwa [show shift d e = a by unfold opposite at hde; omega])
  refine ⟨L.contains,?_⟩
  intro x y l
  obtain ⟨a,ha,b,hb,_,_,r⟩ := f.arcs x y l
  have sum_in : L.contains (opposite (shift a b)) = true :=
    List.contains_iff_mem.mpr (List.mem_append.mpr (.inr
      (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)))
  have sum_out : L.contains (shift a b) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases List.mem_append.mp (List.contains_iff_mem.mp h) with m | m
    · exact (s a ha b hb).1 m
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp m
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    exact (s a ha b hb).2 d hd e he eq.symm
  have diff {u v : Nat} (e : Arc u v a b) : L.contains u ≠ L.contains v := by
    rcases e with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
    · rw [e₁,e₂,inside ha,outside hb]; decide
    · rw [e₁,e₂,inside ha,sum_out]; decide
    · rw [e₁,e₂,outside ha,sum_in]; decide
  exact .inr (.inr (r.elim diff (fun h => Ne.symm (diff h))))

end ClassicalSchur.ThreeSplit.Cycle
