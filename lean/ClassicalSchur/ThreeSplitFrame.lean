/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.ThreeSplitUnits

/-!
# The directed steps of one colour

For each exceptional label retain the direction of the selected endpoint.
If a triangle uses just two exceptional occurrences, their signs around the
triangle have to agree. Thus the gaps around the triangle, up to reversal
and permutation, have the form `a, b, -(a+b)`. This gives three sorts of
edges in its link. Throughout, the two directions of a label have the same
colour.
-/

namespace ClassicalSchur.ThreeSplit.Cycle

variable {c : Colouring} {i j : Colour} {P Q : List Nat} {x y a b u v : Nat}

def Symmetric (c : Colouring) : Prop := ∀ d, pos d → c (opposite d) = c d

def NoOrbit (c : Colouring) : Prop :=
  ∀ d, pos d → d ≠ 182 → d ≠ 364 → c d = c 182 →
    c (shift d 182) = c 182 → c (shift d 364) = c 182 → False

def Arc (x y a b : Nat) : Prop :=
  (x = a ∧ y = opposite b) ∨
  (x = a ∧ y = shift a b) ∨
  (x = opposite a ∧ y = opposite (shift a b))

structure Frame (c : Colouring) (i : Colour) (P : List Nat) : Prop where
  symm : Symmetric c
  orbit : NoOrbit c
  live : ∀ a ∈ P, pos a ∧ c a = i
  distinct : (signed P).Nodup
  arcs : ∀ x y, Link c i x y → ∃ a ∈ P, ∃ b ∈ P,
    pos (shift a b) ∧ c (shift a b) = i ∧ (Arc x y a b ∨ Arc y x a b)

theorem pos.opp (h : pos x) : pos (opposite x) := by unfold pos opposite at *; omega

theorem opp_opp (h : pos x) : opposite (opposite x) = x := by
  unfold pos opposite at *
  omega

theorem Frame.signed_live (f : Frame c i P) : ∀ d ∈ signed P, pos d ∧ c d = i := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · exact f.live _ h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨pa,ca⟩ := f.live _ ha
  exact ⟨pa.opp,(f.symm _ pa).trans ca⟩

theorem Frame.cover (f : Frame c i P) : Cover c i (signed P) := by
  intro x y e
  obtain ⟨a,ha,b,_,_,_,h⟩ := f.arcs x y e
  have hp : a ∈ signed P := List.mem_append.mpr (.inl ha)
  have hm : opposite a ∈ signed P := List.mem_append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩))
  unfold Arc at h
  grind

theorem Frame.swap (f : Frame c i P) (incl : P ⊆ Q) (rev : Q ⊆ P)
    (nd : (signed Q).Nodup) : Frame c i Q := by
  refine ⟨f.symm,f.orbit,fun _ ha => f.live _ (rev ha),nd,?_⟩
  intro x y e
  obtain ⟨a,ha,b,hb,h⟩ := f.arcs _ _ e
  exact ⟨a,incl ha,b,incl hb,h⟩

theorem Frame.mirror (f : Frame c i P) : Frame c i (P.map opposite) := by
  refine ⟨f.symm,f.orbit,?_,?_,?_⟩
  · intro a ha
    exact f.signed_live a (List.mem_append.mpr (.inr ha))
  · have e : (P.map opposite).map opposite = P := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) (fun a ha => opp_opp (f.live _ ha).1)).trans
        (List.map_id _)
    rw [signed,e]
    obtain ⟨dp,dn,dis⟩ := List.nodup_append.mp f.distinct
    exact List.nodup_append.mpr ⟨dn,dp,fun _ ha _ hb => Ne.symm (dis _ hb _ ha)⟩
  intro x y l
  obtain ⟨px,py,ne,ex,ey,ez⟩ := l
  have rev : Link c i (opposite x) (opposite y) := by
    have eq : gap (opposite x) (opposite y) = opposite (gap x y) := by
      unfold gap opposite pos at *
      omega
    exact ⟨px.opp,py.opp,fun e => ne (by rw [← opp_opp px,e,opp_opp py]),
      (f.symm _ px).trans ex,(f.symm _ py).trans ey,
      by rwa [eq,f.symm _ (gap_pos px.2 py.2 ne)]⟩
  obtain ⟨a,ha,b,hb,pp,hc,he⟩ := f.arcs _ _ rev
  have pa := (f.live _ ha).1
  have pb := (f.live _ hb).1
  have e : shift (opposite a) (opposite b) = opposite (shift a b) := by
    unfold shift opposite pos at *
    omega
  refine ⟨opposite a,List.mem_map.mpr ⟨a,ha,rfl⟩,opposite b,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
  rw [e,f.symm _ pp]
  refine ⟨pp.opp,hc,?_⟩
  have flip {m n} (pm : pos m) (pn : pos n) (h : Arc (opposite m) (opposite n) a b) :
      Arc m n (opposite a) (opposite b) := by
    unfold Arc at *
    rw [e]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl ⟨by rw [← h₁,opp_opp pm],by rw [← h₂,opp_opp pn]⟩
    · exact .inr (.inl ⟨by rw [← h₁,opp_opp pm],by rw [← h₂,opp_opp pn]⟩)
    · exact .inr (.inr ⟨by rw [← h₁,opp_opp pm],by rw [← h₂,opp_opp pn]⟩)
  exact he.imp (flip px py) (flip py px)

theorem Unit.back (hu : Unit u) : ∃ v, Unit v ∧ ∀ x, x < 546 → scale v (scale u x) = x := by
  obtain ⟨v,hv⟩ := hu.inverse
  have e (z : Nat) (hz : z < 546) : scale v (scale u z) = z := by
    unfold scale at *
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_mod, hv, Nat.one_mul,
      Nat.mod_mod, Nat.mod_eq_of_lt hz]
  have third := e 182 (by decide)
  rw [hu.third] at third
  exact ⟨v,⟨⟨u,by unfold scale at hv ⊢; rwa [Nat.mul_comm]⟩,third⟩, e⟩

theorem scale_link (hu : Unit u) (l : Link (fun d => c (scale u d)) i x y) :
    Link c i (scale u x) (scale u y) := by
  obtain ⟨px,py,ne,hx,hy,he⟩ := l
  exact ⟨hu.positive px,hu.positive py,fun e => ne (hu.inj px.2 py.2 e),hx,hy,
    by rwa [← scale_gap u px.2 py.2]⟩

theorem scale_clean (hu : Unit u) (h : Clean c i) :
    Clean (fun d => c (scale u d)) i := by
  intro x y l
  simpa using h _ _ (scale_link hu l)

theorem scale_bound (hu : Unit u) (back : ∀ x, x < 546 → scale v (scale u x) = x)
    {A : List Colour} {n : Nat} (h : Bound (fun d => c (scale v d)) A n) : Bound c A n := by
  intro X cl
  suffices (X.map (scale u)).length ≤ n by simpa using this
  apply h
  refine ⟨mapND cl.nd _ (fun a ha b hb => hu.inj (cl.small _ ha) (cl.small _ hb)),?_,?_⟩
  · intro a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    exact scale_lt _ _
  intro a ha b hb ne
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  rw [← scale_gap u (cl.small _ hx) (cl.small _ hy),back (gap x y) (Nat.mod_lt _ (by decide))]
  exact cl.edge x hx y hy (fun e => ne (e ▸ rfl))

private theorem scale_arc (hu : Unit u) (pa : pos a) (pb : pos b)
    (ps : pos (shift a b)) (e : Arc x y a b) :
    Arc (scale u x) (scale u y) (scale u a) (scale u b) := by
  unfold Arc
  rw [← scale_shift, ← hu.opp pa, ← hu.opp pb, ← hu.opp ps]
  unfold Arc at e
  grind

theorem Frame.rescale (f : Frame c i P) (hu : Unit u) (hv : Unit v)
    (back : ∀ x, x < 546 → scale v (scale u x) = x) :
    Frame (fun d => c (scale v d)) i (P.map (scale u)) := by
  have forth {z : Nat} (hz : z < 546) : scale u (scale v z) = z :=
    hv.inj (scale_lt _ _) hz (back _ (scale_lt _ _))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro d hd
    simp only [hv.opp hd,f.symm _ (hv.positive hd)]
  · intro d hd n₁ n₂ he h₁ h₂
    apply f.orbit _ (hv.positive hd)
      (fun e => n₁ (hv.inj hd.2 (by decide) (e.trans hv.third.symm)))
      (fun e => n₂ (hv.inj hd.2 (by decide) (e.trans hv.fixed.1.symm)))
    · simpa only [hv.third] using he
    · simpa only [scale_shift,hv.third] using h₁
    · simpa only [scale_shift,hv.third,hv.fixed.1] using h₂
  · intro a ha
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,e⟩ := f.live _ hz
    exact ⟨hu.positive p,by rwa [back z p.2]⟩
  · have e : signed (P.map (scale u)) = (signed P).map (scale u) := by
      simp only [signed,List.map_append,List.map_map]
      congr 1
      exact List.map_congr_left fun _ h => (hu.opp (f.live _ h).1).symm
    rw [e]
    exact mapND f.distinct _ fun a ha b hb =>
      hu.inj (f.signed_live a ha).1.2 (f.signed_live b hb).1.2
  · intro x y l
    obtain ⟨a,ha,b,hb,pp,he,e⟩ := f.arcs _ _ (scale_link hv l)
    refine ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,_,List.mem_map.mpr ⟨b,hb,rfl⟩,
      by rw [← scale_shift]; exact hu.positive pp,
      by rw [← scale_shift,back _ pp.2]; exact he,?_⟩
    rcases e with h | h
    · left
      simpa only [forth l.1.2,forth l.2.1.2] using
        scale_arc hu (f.live _ ha).1 (f.live _ hb).1 pp h
    · right
      simpa only [forth l.1.2,forth l.2.1.2] using
        scale_arc hu (f.live _ ha).1 (f.live _ hb).1 pp h

end ClassicalSchur.ThreeSplit.Cycle
