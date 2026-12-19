/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import ClassicalSchur.Reflection546Fifth
import ClassicalSchur.Reflection546Degree

/-!
# Six remaining orientations at 546

Reflect each selected site onto its opposite, called a hole. A monochromatic
triangle has three positive circular gaps summing to 546. At least two gaps
are holes, or the complements of all three are holes. This reduces the
triangle checks to pairs of holes, counting repeated gaps.

One multiplier forces two selected sites to have a common colour, called red.
Every permitted triangle meets a red distance or has gaps 182,182,182.
The residue lists below supply 21 translates free of monochromatic triangles.
-/
namespace ClassicalSchur.Reflection546.Degree
open MixedPairCore

private abbrev Ink := Fin 6
private abbrev Paint := Nat → Ink
private def internal (x : Nat) := 0 < x ∧ x < 546

private def allowed (S : List Nat) (a b c : Nat) : Prop :=
  (a ∈ S ∧ b ∈ S) ∨ (b ∈ S ∧ c ∈ S) ∨ (c ∈ S ∧ a ∈ S) ∨
  (546-a ∈ S ∧ 546-b ∈ S ∧ 546-c ∈ S)

private def rule (S : List Nat) (f : Paint) : Prop :=
  ∀ a b c, 0 < a → 0 < b → 0 < c → a+b+c = 546 →
    f a = f b → f a = f c → allowed S a b c

private structure Projection (S : List Nat) (f : Paint) (L : Ink) : Prop where
  avoids : ∀ x, internal x → f x ≠ L
  mirror : ∀ x, internal x → f x = f (546-x)
  triangles : rule S f

private theorem opp {x : Nat} (h : internal x) : internal (546-x) := by
  unfold internal at *
  omega

private theorem add_rule {w f : Paint} {S : List Nat} (pr : MixedPairCore.Proper 546 w)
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
  apply pr a b ha hb (by omega)
  refine ⟨by rw [← agree a p u, ← agree b q v, ab], ?_⟩
  rw [show a+b = 546-c by omega, ← s, ← m, ← agree b q v, ← ab, ac]

private theorem projection_of_agreement {w f : Paint} {L : Ink} {S : List Nat}
    (pr : MixedPairCore.Proper 546 w) (av : ∀ x, internal x → f x ≠ L)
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

private abbrev Scan := Nat → Nat → Nat → Bool

private def rotations (w : Scan) (a b c : Nat) :=
  w a b c && w b c a && w c a b

/-- Two holes determine the third gap. For three complementary holes,
the two chosen holes have sum greater than 546. Check all cyclic orders. -/
private def scan (S : List Nat) (w : Scan) : Bool :=
  S.all fun a => S.all fun b =>
    if a+b < 546 then rotations w a b (546-(a+b))
    else if 1092-(a+b) ∈ S then rotations w (546-a) (546-b) (a+b-546)
    else true

private theorem every {a b c : Nat} {S : List Nat} {w : Scan} (ck : scan S w = true)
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

private abbrev Vertex := Fin 546

private def gap (x y : Vertex) : Nat := (y.val + 546 - x.val) % 546
private def atGap (x : Vertex) (d : Nat) : Vertex := ⟨(x.val+d)%546, by omega⟩
private def edge (f : Paint) (x y : Vertex) := f (gap x y)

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

private def mark (P : List Nat) (i x : Nat) : Bool := decide ((i+x)%21 ∈ P)

private def enough (P : List Nat) : Prop :=
  ∀ x : Fin 21, 12 ≤ ((List.range 21).filter (fun i => mark P i x.val)).length
private instance (P : List Nat) : Decidable (enough P) := by unfold enough; infer_instance

private def block (P : List Nat) (a b : Nat) :=
  ∀ i ∈ P, (i+a)%21 ∉ P ∨ (i+a+b)%21 ∉ P
private instance (P : List Nat) (a b : Nat) : Decidable (block P a b) := by unfold block; infer_instance

/-- Test all orders of each permitted triple. K consists of directed offsets
and P of marked residues. -/
private def geometry (K P : List Nat) (a b : Nat) :=
  (a ∈ K ∨ a+b ∈ K) ∧ block P a b
private instance (K P : List Nat) (a b : Nat) : Decidable (geometry K P a b) := by
  unfold geometry; infer_instance

private def Good (f : Paint) (r : Ink) (K P : List Nat) :=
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
  have ya : y = atGap h (a+b) := by
    apply Fin.ext
    unfold atGap b a gap
    simp only
    unfold gap at lt
    omega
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

/-- Both directed distances for each listed label. -/
private def both (T : List Nat) := T ++ T.map (546-·)

private def triangleTest (R K P : List Nat) : Scan :=
  fun a b c => decide ((a ∈ R ∨ b ∈ R ∨ c ∈ R ∨ a = 182) ∧ geometry K P a b)

/-- The two sites, multiplier and marked residues for each orientation.
All entries are checked against the selected endpoints and actual support. -/
private def witness : List Nat → Nat × Nat × Nat × List Nat
  | [182,507,78,234]  => (507,234,5, [0,1,2,3,4,5,10,11,12,13,14,15])
  | [364,507,78,234]  => (507,234,5, [0,1,2,4,6,8,9,10,13,14,17,18])
  | [182,468,156,195] => (468,195,11,[0,1,3,4,5,8,9,12,13,14,16,17])
  | [364,468,156,195] => (468,195,11,[0,1,2,3,4,5,6,7,8,9,10,11])
  | [182,429,156,234] => (429,234,11,[0,1,2,5,6,7,10,11,12,15,16,17])
  | [364,429,156,234] => (429,234,11,[0,2,4,6,8,9,10,11,13,15,17,19])
  | _ => (0,0,0,[])

/-- D lists split labels, S selected sites, H holes and P marked residues.
The multiplier u forces the colours of x and y to agree. -/
private def valid (D S H : List Nat) (x y u : Nat) (P : List Nat) : Prop :=
  (∀ i ∈ List.range' 1 161, 0 < u*i%546) ∧ targetsCover D S u [[x,y]] = true ∧
  (∀ z ∈ [x,y], 0 < z ∧ z < 546 ∧ z ∈ S ∧ z ∉ H) ∧
  (∀ z ∈ H, 546-z ∉ H ∧ 546-z ∈ S) ∧ (∀ z ∈ D, z ∈ H ∨ 546-z ∈ H) ∧
  (both D).length ≤ 8 ∧ enough P ∧
  scan H (triangleTest (both [x,y]) (both D) P) = true

private instance (D S H : List Nat) (x y u : Nat) (P : List Nat) :
    Decidable (valid D S H x y u P) := by unfold valid; infer_instance

private def checked (D S : List Nat) : Bool :=
  let (x,y,u,P) := witness S
  decide (valid D S (S.map (546-·)) x y u P)

private theorem exclude {c : Paint} (hc : Proper 546 c) (hfive : NoFive)
    {D S H : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {x y u : Nat} {P : List Nat} (ck : valid D S H x y u P) : False := by
  obtain ⟨positive,targets,chosen,holes,covered,eight,many,test⟩ := ck
  obtain ⟨T,hT,⟨r,mono⟩,_⟩ := exists_mono_target hc hfive hD hE hcover
    (u:=u) (fun i hi h => positive i (List.mem_range'.mpr ⟨i-1,by omega,by omega⟩)) targets
  rw [List.mem_singleton] at hT
  subst T
  let f := fun a => if a ∈ H then c (546-a) else c a
  have intact (a : Nat) (ha : internal a) (p : a ∉ H) (q : 546-a ∉ H) : c a = c (546-a) := by
    apply Classical.byContradiction
    intro ne
    unfold internal at ha
    have h := hD _ (mem_labels.mpr ⟨(rep_bounds ha.1 ha.2).1,by unfold rep; omega⟩)
      ((mixed_rep ha.2).mpr ne)
    have he := covered _ h
    unfold rep at he
    by_cases e : a ≤ 546-a
    · rw [Nat.min_eq_left e] at he
      exact he.elim p q
    · rw [Nat.min_eq_right (by omega),show 546-(546-a)=a by omega] at he
      exact he.elim q p
  have proj : Projection H f (c 546) := by
    apply projection_of_agreement hc _ _ (fun a _ n => by simp [f,n]) (fun a _ h => (holes a h).1)
    · intro a ha
      have rev : 546-(546-a)=a := by unfold internal at ha; omega
      by_cases p : a ∈ H
      · simpa only [f,p,↓reduceIte] using hE _ (holes a p).2
      simp only [f,p,↓reduceIte]
      by_cases q : 546-a ∈ H
      · exact hE a (rev ▸ (holes _ q).2)
      intro he
      have eq := intact a ha p q
      unfold internal at ha
      exact hc a (546-a) ha.1 (by omega) (by omega)
        ⟨eq,by rw [show a+(546-a)=546 by omega,← eq,he]⟩
    · intro a ha
      have rev : 546-(546-a)=a := by unfold internal at ha; omega
      by_cases p : a ∈ H
      · simp [f,p,(holes a p).1]
      by_cases q : 546-a ∈ H
      · simp [f,p,q,rev]
      simp [f,p,q,intact a ha p q]
  have reds (a : Nat) (ha : a ∈ [x,y]) : f a = r := by
    simpa only [f,(chosen a ha).2.2.2,↓reduceIte] using mono a ha
  have red (a : Nat) (ha : a ∈ both [x,y]) : f a = r := by
    rcases List.mem_append.mp ha with h|h
    · exact reds a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact (proj.mirror b ⟨(chosen b hb).1,(chosen b hb).2.1⟩).symm.trans (reds b hb)
  have good : Good f r (both D) P := by
    intro a b d ha hb hd eq ab ad
    have z := every test ha hb hd eq (proj.triangles _ _ _ ha hb hd eq ab ad)
    obtain ⟨hr,geo⟩ := of_decide_eq_true z
    refine ⟨?_,geo⟩
    rcases hr with h|h|h|h
    · exact .inl (red _ h)
    · exact .inl (ab.trans (red _ h))
    · exact .inl (ad.trans (red _ h))
    · exact .inr h
  have nr : r ≠ c 546 := (mono x (by simp)) ▸ hE x (chosen x (by simp)).2.2.1
  exact impossible (c:=edge f) (List.nodup_finRange 546) List.length_finRange nr
    (fun a _ b _ ne => (List.mem_erase_of_ne (proj.avoids _ (inside ne))).mpr (List.mem_finRange _))
    (fun v => (both D).map (atGap v)) (fun v => atGap v 182) (marked P)
    (fun v => by simpa using eight)
    (fun a => by
      have h := many ⟨a.val%21,by omega⟩
      simpa [marked,mark,Nat.add_mod_mod] using h)
    (b:=f 182) (information proj good)

private theorem forbidden {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    (ck : checked D S = true) : False := by
  unfold checked at ck
  generalize witness S = w at ck
  obtain ⟨x,y,u,P⟩ := w
  exact exclude hc hfive hD hE hcover (H:=S.map (546-·)) (x:=x) (y:=y) (u:=u) (P:=P)
    (of_decide_eq_true ck)

end ClassicalSchur.Reflection546.Degree

namespace ClassicalSchur.Reflection546
open MixedPairCore

/-- Reuse the 21 supports and the orientation witnesses. The original
307-vertex marks play no role in this check. -/
private def degreeCertified (a b d : Nat) : Bool :=
  possible18.contains (a,b,d) ||
    match lookupRamsey a b d with
    | none => false
    | some e => checkedOrientations [182,a,b,d] e.good e.witnesses &&
        e.good.all (Degree.checked [182,a,b,d])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem verified_degree :
    possible21.all (fun (a,b,d) => degreeCertified a b d) = true := by decide +kernel

/-- Exactly four mixed pairs have one of the 18 listed placements,
assuming only the five-colour Schur bound. -/
theorem four_pair_support18_of_noFive {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    (hsize : (MixedPair546.mixedLabels c).length = 4) :
    ∃ a b d, 1 ≤ a ∧ a < b ∧ b < d ∧ d ≤ 272 ∧ d ≠ 182 ∧
      (a,b,d) ∈ possible18 ∧
      ∀ x, x ∈ MixedPair546.mixedLabels c ↔ x ∈ [182,a,b,d] := by
  obtain ⟨a,b,d,ha,hab,hbd,hd,hne,hposs,hform⟩ := four_pair_support21 hc hfive hsize
  refine ⟨a,b,d,ha,hab,hbd,hd,hne,?_,hform⟩
  have hcert := List.all_eq_true.mp verified_degree (a,b,d) hposs
  simp only [degreeCertified,Bool.or_eq_true] at hcert
  rcases hcert with h | h
  · exact List.contains_iff_mem.mp h
  exfalso
  have support (x : Nat) (hx : x ∈ labels) (hm : Mixed 546 c x) : x ∈ [182,a,b,d] := by
    have hb := mem_labels.mp hx
    have hn : x ≠ 273 := by rintro rfl; exact hm rfl
    exact (hform x).mp (List.mem_filter.mpr
      ⟨List.mem_range'.mpr ⟨x-1,by omega,by omega⟩,decide_eq_true hm⟩)
  have hD : [182,a,b,d] ⊆ labels := by
    intro x hx
    apply mem_labels.mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨S,hS,hE,hcover⟩ := nonendpoint_selection hc _ hD
  cases he : lookupRamsey a b d with
  | none => simp [he] at h
  | some e =>
    simp only [he,Bool.and_eq_true] at h
    have hs := List.all_eq_true.mp h.1 S hS
    simp only [Bool.or_eq_true] at hs
    rcases hs with good | bad
    · exact Degree.forbidden hc hfive support hE hcover
        (List.all_eq_true.mp h.2 S (List.contains_iff_mem.mp good))
    · exact forbidden_by_witness hc hfive support hE hcover bad

end ClassicalSchur.Reflection546
