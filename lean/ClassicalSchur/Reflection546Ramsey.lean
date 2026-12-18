/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Fourth
import ClassicalSchur.IntervalExtension

/-! Five-colour Ramsey certificates for mixed-pair supports on multiples of 13. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore ColourPresence IntervalExtension

def markAt (marks : List Nat) (i : Fin 307) : Nat :=
  (marks[i.val/13]?).getD 0

def vertex (marks : List Nat) (i : Fin 307) : Nat :=
  13*markAt marks i + i.val%13

def vertexCheck (marks : List Nat) : Bool :=
  (List.finRange 307).all fun x => (List.finRange 307).all fun y =>
    decide (vertex marks x ≤ 545 ∧ (x.val < y.val → vertex marks x < vertex marks y))

def marksCheck (marks S : List Nat) : Bool :=
  marks.all fun x => marks.all fun y => marks.all fun z =>
    if x<y ∧ y<z then
      containsSum (sites S (p 13 (y-x)) ++ sites S (p 13 (z-y)) ++ sites S (p 13 (z-x)))
    else true

def chosenSite (S : List Nat) (a : Nat) : Nat :=
  if a∈S then a else if 546-a∈S then 546-a else a

private theorem chosen_information {c : Nat → Fin 6} (hc : Proper 546 c)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s∈S, c s ≠ c 546) (hcover : ∀ a∈D, a∈S ∨ 546-a∈S)
    {a : Nat} (ha : a∈labels) :
    Available 546 c a (c (chosenSite S a)) ∧
      ∀ z∈sites S a, c z = c (chosenSite S a) := by
  classical
  by_cases h : a∈S
  · simp [h,sites,chosenSite,Available,hE]
  by_cases h' : 546-a∈S
  · simp [h,h',sites,chosenSite,Available,hE]
  have hclean : c a = c (546-a) := by
    apply Classical.byContradiction
    intro hmix
    exact (hcover a (hD a ha hmix)).elim h h'
  have hne : c a ≠ c 546 := by
    intro he
    have hh := mem_labels.mp ha
    have hsum : a+(546-a)=546 := by omega
    exact hc a (546-a) (by omega) (by omega) (by omega)
      ⟨hclean,by rw [hsum,← hclean,he]⟩
  simp [sites,chosenSite,h,h',Available,hne,hclean.symm]

private theorem sites_bounded {a : Nat} (ha : a∈labels) (S : List Nat) :
    ∀ s∈sites S a, 0<s ∧ s<546 := by
  have he := mem_labels.mp ha
  intro s hs
  have hs' : s=a ∨ s=546-a := by
    unfold sites at hs
    by_cases h : a∈S
    · simp [h] at hs
      exact Or.inl hs
    · by_cases h' : 546-a∈S
      · exact Or.inr (by simpa [h,h'] using hs)
      · simpa [h,h'] using hs
  omega

private theorem mark_member {marks : List Nat} (hlen : marks.length=24) (i : Fin 307) :
    markAt marks i ∈ marks := by
  have hi := i.isLt
  have hh : i.val/13 < marks.length := by rw [hlen]; omega
  unfold markAt
  rw [List.getElem?_eq_getElem hh,Option.getD_some]
  exact List.getElem_mem hh

private theorem checked_vertex {marks : List Nat} (h : vertexCheck marks = true) (x y : Fin 307) :
    vertex marks x ≤ 545 ∧ (x.val < y.val → vertex marks x < vertex marks y) :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x (by simp)) y (by simp))

/-- A checked 307-vertex difference graph excludes the selected orientation. -/
theorem forbidden_by_marks {c : Nat → Fin 6} (hc : Proper 546 c)
    {D S marks : List Nat} (hsupport : ∀ a∈labels, Mixed 546 c a → a∈D)
    (hgrid : ∀ a∈D, a%13=0)
    (hE : ∀ s∈S, c s ≠ c 546) (hcover : ∀ a∈D, a∈S ∨ 546-a∈S)
    (hlen : marks.length=24) (hv : vertexCheck marks=true) (hm : marksCheck marks S=true)
    (hr : RamseyFive307) : False := by
  classical
  have info (r : Nat) (hpos : 0<r) (hlt : r<546) :
      Available 546 c (rep 546 r) (c (chosenSite S (rep 546 r))) ∧
        ∀ t∈sites S (rep 546 r), c t=c (chosenSite S (rep 546 r)) := by
    have hrep := rep_bounds hpos hlt
    exact chosen_information hc hsupport hE hcover
      (mem_labels.mpr ⟨hrep.1,by unfold rep; omega⟩)
  let E : Fin 307 → Fin 307 → Fin 5 := fun x y =>
    encode (c 546) (c (chosenSite S (rep 546 (vertex marks y - vertex marks x))))
  obtain ⟨x,y,z,hxy,hyz,h1,h2⟩ := hr E
  have hxyz : x.val < z.val := by omega
  have vx := checked_vertex hv x y
  have vy := checked_vertex hv y z
  have vz := checked_vertex hv z x
  have hxy' := vx.2 hxy
  have hyz' := vy.2 hyz
  let a := vertex marks y - vertex marks x
  let b := vertex marks z - vertex marks y
  let d := vertex marks z - vertex marks x
  have ha : 0<a ∧ a<546 := by dsimp [a]; omega
  have hb : 0<b ∧ b<546 := by dsimp [b]; omega
  have hd : 0<d ∧ d<546 := by dsimp [d]; omega
  have hsum : a+b=d := by dsimp [a,b,d]; omega
  have ia := info a ha.1 ha.2
  have ib := info b hb.1 hb.2
  have id := info d hd.1 hd.2
  have ea := available_unfold ha.2 ia.1
  have eb := available_unfold hb.2 ib.1
  have ed := available_unfold hd.2 id.1
  have e1 := encode_injective ia.1.1 ib.1.1 h1
  have e2 := encode_injective ib.1.1 id.1.1 h2
  rw [← e1] at eb
  rw [← e2,← e1] at ed
  have hmod : (a+b)%546=d := by rw [hsum,Nat.mod_eq_of_lt hd.2]
  have mixed_div {r : Nat} (hr : 0<r ∧ r<546) (h : Mixed 546 c (rep 546 r)) :
      r%13=0 := by
    have hrb := rep_bounds hr.1 hr.2
    have hh := hgrid (rep 546 r) (hsupport _ (mem_labels.mpr ⟨hrb.1,by unfold rep; omega⟩) h)
    unfold rep at hh
    by_cases he : r ≤ 546-r
    · rw [Nat.min_eq_left he] at hh
      exact hh
    · rw [Nat.min_eq_right (by omega : 546-r ≤ r)] at hh
      omega
  have rem_vertex (t : Fin 307) : vertex marks t % 13 = t.val%13 := by
    simp [vertex,Nat.add_mod]
  have hard (hda : a%13=0) (hdb : b%13=0) : False := by
    have heq1 : vertex marks y = vertex marks x + a := by dsimp [a]; omega
    have heq2 : vertex marks z = vertex marks y + b := by dsimp [b]; omega
    have hm1 := congrArg (fun t : Nat => t%13) heq1
    have hm2 := congrArg (fun t : Nat => t%13) heq2
    have hxrem : x.val%13 = y.val%13 := by
      simpa [Nat.add_mod,hda,rem_vertex] using hm1.symm
    have hyrem : y.val%13 = z.val%13 := by
      simpa [Nat.add_mod,hdb,rem_vertex] using hm2.symm
    have hmx : markAt marks x ∈ marks := mark_member hlen x
    have hmy : markAt marks y ∈ marks := mark_member hlen y
    have hmz : markAt marks z ∈ marks := mark_member hlen z
    have hmxy : markAt marks x < markAt marks y := by dsimp [vertex] at hxy'; omega
    have hmyz : markAt marks y < markAt marks z := by dsimp [vertex] at hyz'; omega
    have hA : a = 13*(markAt marks y-markAt marks x) := by dsimp [a,vertex]; omega
    have hB : b = 13*(markAt marks z-markAt marks y) := by dsimp [b,vertex]; omega
    have hD : d = 13*(markAt marks z-markAt marks x) := by dsimp [d,vertex]; omega
    have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hm
      (markAt marks x) hmx) (markAt marks y) hmy) (markAt marks z) hmz
    have hh : containsSum (sites S (rep 546 a) ++ sites S (rep 546 b) ++ sites S (rep 546 d))=true := by
      simp only [hmxy,hmyz,and_self,↓reduceIte] at check
      have eqA : p 13 (markAt marks y-markAt marks x) = rep 546 a := by
        unfold p pull
        rw [← hA,Nat.mod_eq_of_lt ha.2]
      have eqB : p 13 (markAt marks z-markAt marks y) = rep 546 b := by
        unfold p pull
        rw [← hB,Nat.mod_eq_of_lt hb.2]
      have eqD : p 13 (markAt marks z-markAt marks x) = rep 546 d := by
        unfold p pull
        rw [← hD,Nat.mod_eq_of_lt hd.2]
      simpa only [eqA,eqB,eqD] using check
    simp only [containsSum,List.any_eq_true,List.contains_iff_mem] at hh
    obtain ⟨r,hr,s,hs,hrs⟩ := hh
    let W := sites S (rep 546 a) ++ sites S (rep 546 b) ++ sites S (rep 546 d)
    have allW (t : Nat) (ht : t∈W) : 0<t ∧ t<546 ∧ c t = c (chosenSite S (rep 546 a)) := by
      simp only [W,List.mem_append] at ht
      rcases ht with (h | h) | h
      · exact ⟨(sites_bounded (mem_labels.mpr ⟨(rep_bounds ha.1 ha.2).1,by unfold rep; omega⟩) S t h).1,
          (sites_bounded (mem_labels.mpr ⟨(rep_bounds ha.1 ha.2).1,by unfold rep; omega⟩) S t h).2,ia.2 t h⟩
      · exact ⟨(sites_bounded (mem_labels.mpr ⟨(rep_bounds hb.1 hb.2).1,by unfold rep; omega⟩) S t h).1,
          (sites_bounded (mem_labels.mpr ⟨(rep_bounds hb.1 hb.2).1,by unfold rep; omega⟩) S t h).2,(ib.2 t h).trans e1.symm⟩
      · exact ⟨(sites_bounded (mem_labels.mpr ⟨(rep_bounds hd.1 hd.2).1,by unfold rep; omega⟩) S t h).1,
          (sites_bounded (mem_labels.mpr ⟨(rep_bounds hd.1 hd.2).1,by unfold rep; omega⟩) S t h).2,(id.2 t h).trans (e1.trans e2).symm⟩
    have hr' := allW r hr
    have hs' := allW s hs
    have hsum' := allW (r+s) hrs
    exact hc r s hr'.1 hs'.1 (by omega)
      ⟨hr'.2.2.trans hs'.2.2.symm,hs'.2.2.trans hsum'.2.2.symm⟩
  have intact {r : Nat} (hr : r<546) (h : ¬Mixed 546 c (rep 546 r)) :
      c r=c (546-r) := by
    apply Classical.byContradiction
    intro hn
    exact h ((mixed_rep hr).mpr hn)
  by_cases ma : Mixed 546 c (rep 546 a)
  · by_cases mb : Mixed 546 c (rep 546 b)
    · exact hard (mixed_div ha ma) (mixed_div hb mb)
    · by_cases md : Mixed 546 c (rep 546 d)
      · have h1 := mixed_div ha ma
        have h2 := mixed_div hd md
        exact hard h1 (by omega)
      · apply no_lifted hc ha hb hd hmod ea eb ed
        exact Or.inr (Or.inr ⟨intact hb.2 mb, intact hd.2 md⟩)
  · by_cases mb : Mixed 546 c (rep 546 b)
    · by_cases md : Mixed 546 c (rep 546 d)
      · have h1 := mixed_div hb mb
        have h2 := mixed_div hd md
        exact hard (by omega) h1
      · apply no_lifted hc ha hb hd hmod ea eb ed
        exact Or.inr (Or.inl ⟨intact ha.2 ma, intact hd.2 md⟩)
    · apply no_lifted hc ha hb hd hmod ea eb ed
      exact Or.inl ⟨intact ha.2 ma,intact hb.2 mb⟩

end ClassicalSchur.Reflection546
