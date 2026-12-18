/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.MixedPair546Data

/-!
# At least four mixed pairs at sum 546

The two non-compulsory labels are covered by clean pullbacks except for
three explicit cases. The arithmetic cover is checked in the kernel.
-/
namespace ClassicalSchur.MixedPair546
open MixedPairCore

private def support (c : Nat → Fin 6) (a b : Nat) : Prop :=
  ∀ s, 1 ≤ s → s ≤ 272 → Mixed 546 c s → s = 182 ∨ s = a ∨ s = b

private theorem lift_good {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {a b u v : Nat} (hs : support c a b) (huv : (v,u) ∈ multipliers)
    (hg : clean v a b = true) : False := by
  have gg : 80 < pull 546 v a ∧ 80 < pull 546 v b ∧
    (a = b ∨ 161 < pull 546 v a ∨ 161 < pull 546 v b) := of_decide_eq_true hg
  apply no_clean_pull hc hfive (by decide) (fun i hi hi' => (reciprocal huv hi hi').1)
  intro x y hx hy hxy
  have late {i : Nat} (hi : 0 < i) (hi' : i ≤ 161) (hm : Mixed 546 c (pull 546 u i)) :
      80 < i ∧ (i = pull 546 v a ∨ i = pull 546 v b) := by
    obtain ⟨hpos,hinv,h182⟩ := reciprocal huv hi hi'
    have hrep := rep_bounds hpos (Nat.mod_lt _ (by decide : 0 < 546))
    have hh : pull 546 u i ≤ 273 := by unfold pull rep; omega
    have hn273 : pull 546 u i ≠ 273 := by
      intro he
      apply hm
      rw [he]
    rcases hs (pull 546 u i) hrep.1 (by omega) hm with h | h | h
    · exact (h182 h).elim
    · rw [h] at hinv
      omega
    · rw [h] at hinv
      omega
  classical
  by_cases ax : Mixed 546 c (pull 546 u x)
  · by_cases ay : Mixed 546 c (pull 546 u y)
    · have h1 := (late hx (by omega) ax).1
      have h2 := (late hy (by omega) ay).1
      omega
    · by_cases az : Mixed 546 c (pull 546 u (x+y))
      · have h1 := late hx (by omega) ax
        have h2 := late (by omega) hxy az
        rcases gg.2.2 with e | e | e
        · subst b
          omega
        · omega
        · omega
      · exact Or.inr (Or.inr ⟨Classical.byContradiction ay, Classical.byContradiction az⟩)
  · by_cases ay : Mixed 546 c (pull 546 u y)
    · by_cases az : Mixed 546 c (pull 546 u (x+y))
      · have h1 := late hy (by omega) ay
        have h2 := late (by omega) hxy az
        rcases gg.2.2 with e | e | e
        · subst b
          omega
        · omega
        · omega
      · exact Or.inr (Or.inl ⟨Classical.byContradiction ax, Classical.byContradiction az⟩)
    · exact Or.inl ⟨Classical.byContradiction ax, Classical.byContradiction ay⟩

private theorem pull_mixed_exception {c : Nat → Fin 6} {a b u i : Nat}
    (hs : support c a b)
    (hpos : 0 < u*i%546) (h182 : pull 546 u i ≠ 182)
    (h : Mixed 546 c (pull 546 u i)) : pull 546 u i = a ∨ pull 546 u i=b := by
  have hp := rep_bounds hpos (Nat.mod_lt _ (by decide : 0 < 546))
  have hh : pull 546 u i ≤ 273 := by unfold pull rep; omega
  have hn273 : pull 546 u i ≠ 273 := by
    intro he
    apply h
    rw [he]
  exact (hs (pull 546 u i) hp.1 (by omega) h).resolve_left h182

private def positions := List.range' 1 161

private theorem mem_positions {i : Nat} (hi : 0 < i) (hi' : i ≤ 161) : i ∈ positions :=
  List.mem_range'.mpr ⟨i-1,by omega,by omega⟩

private def checkSingle (a b u t : Nat) : Bool :=
  positions.all (fun i => decide (0 < u*i%546 ∧ pull 546 u i ≠ 182 ∧
    ((pull 546 u i=a ∨ pull 546 u i=b) → i=t)))

/-- A multiplier presenting the low representative as the only possibly
mixed site forces that representative to have the endpoint colour. -/
private theorem double_forces {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {a b u t s : Nat} (hs : support c a b)
    (hCheck : checkSingle a b u t = true)
    (ht : 0 < t) (h2t : 2*t ≤ 161) (hunit : u*t%546=s)
    (hfold : pull 546 u t=s) (hs2 : s+s < 546) :
    c s = c 546 := by
  classical
  by_cases he : c s = c 546
  · exact he
  · exfalso
    have check {i : Nat} (hi : 0 < i) (hi' : i ≤ 161) :
        0 < u*i%546 ∧ pull 546 u i ≠ 182 ∧
          ((pull 546 u i=a ∨ pull 546 u i=b) → i=t) :=
      of_decide_eq_true (List.all_eq_true.mp hCheck i (mem_positions hi hi'))
    let d := fun i => c (selected (n := 546) c (pull 546 u i))
    have hd : ∀ i, 0 < i → i ≤ 161 → Available 546 c (pull 546 u i) (d i) := by
      intro i hi hi'
      obtain ⟨h1,h2⟩ := rep_bounds (check hi hi').1 (Nat.mod_lt _ (by decide : 0 < 546))
      exact selected_available hc h1 h2
    obtain ⟨x,y,hx,hy,hxy,e1,e2⟩ := pull_mono hfive hd
    have intact {i : Nat} (hi : 0 < i) (hi' : i ≤ 161) (hnot : i ≠ t) :
        c (u*i%546)=c (546-u*i%546) := by
      apply Classical.byContradiction
      intro h
      apply hnot
      have hh := check hi hi'
      exact hh.2.2 (pull_mixed_exception hs hh.1 hh.2.1
        ((mixed_rep (Nat.mod_lt _ (by decide : 0 < 546))).mpr h))
    have ha : 0 < u*x%546 ∧ u*x%546 < 546 := ⟨(check hx (by omega)).1,Nat.mod_lt _ (by decide)⟩
    have hb : 0 < u*y%546 ∧ u*y%546 < 546 := ⟨(check hy (by omega)).1,Nat.mod_lt _ (by decide)⟩
    have hz : 0 < u*(x+y)%546 ∧ u*(x+y)%546 < 546 :=
      ⟨(check (by omega) hxy).1,Nat.mod_lt _ (by decide)⟩
    have px := available_unfold ha.2 (hd x hx (by omega))
    have py := available_unfold hb.2 (hd y hy (by omega))
    have pz := available_unfold hz.2 (hd (x+y) (by omega) hxy)
    rw [← e1] at py
    rw [← e2, ← e1] at pz
    by_cases hxt : x=t
    · by_cases hyt : y=t
      · subst x
        subst y
        have hd' : d t=c s := by
          change c (selected (n := 546) c (pull 546 u t))=c s
          simp [selected,hfold,he]
        have hs' : u*(t+t)%546=s+s := by
          rw [← pull_triple_residue,hunit,Nat.mod_eq_of_lt hs2]
        have hread := intact (i := t+t) (by omega) (by omega) (by omega)
        have hzcol : c (s+s)=c s := by
          rcases pz.2 with e | e
          · exact hs' ▸ e.trans hd'
          · exact hs' ▸ hread.trans (e.trans hd')
        exact hc s s (by omega) (by omega) (by omega) ⟨rfl,hzcol.symm⟩
      · exact no_lifted hc ha hb hz pull_triple_residue px py pz
          (Or.inr (Or.inr ⟨intact hy (by omega) hyt,intact (by omega) hxy (by omega)⟩))
    · by_cases hyt : y=t
      · exact no_lifted hc ha hb hz pull_triple_residue px py pz
          (Or.inr (Or.inl ⟨intact hx (by omega) hxt,intact (by omega) hxy (by omega)⟩))
      · exact no_lifted hc ha hb hz pull_triple_residue px py pz
          (Or.inl ⟨intact hx (by omega) hxt,intact hy (by omega) hyt⟩)

private def checkHigh (a b u : Nat) : Bool :=
  positions.all (fun i => decide (0 < u*i%546 ∧ pull 546 u i ≠ 182 ∧
    ((pull 546 u i=a ∨ pull 546 u i=b) → 80 < i ∧ 273 < u*i%546)))

private theorem high_impossible {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {a b u : Nat} (hs : support c a b) (hcheck : checkHigh a b u = true)
    (ha : c a = c 546) (hb : c b = c 546) : False := by
  classical
  have check {i : Nat} (hi : 0 < i) (hi' : i ≤ 161) :
      0 < u*i%546 ∧ pull 546 u i ≠ 182 ∧
        ((pull 546 u i=a ∨ pull 546 u i=b) → 80 < i ∧ 273 < u*i%546) :=
    of_decide_eq_true (List.all_eq_true.mp hcheck i (mem_positions hi hi'))
  have late {i : Nat} (hi : 0 < i) (hi' : i ≤ 161) (hm : Mixed 546 c (pull 546 u i)) :
      80 < i ∧ 273 < u*i%546 := by
    have h := check hi hi'
    exact h.2.2 (pull_mixed_exception hs h.1 h.2.1 hm)
  let d := fun i => c (selected (n := 546) c (pull 546 u i))
  have hd : ∀ i, 0 < i → i ≤ 161 → Available 546 c (pull 546 u i) (d i) := by
    intro i hi hi'
    obtain ⟨h1,h2⟩ := rep_bounds (check hi hi').1 (Nat.mod_lt _ (by decide : 0 < 546))
    exact selected_available hc h1 h2
  have oriented (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : c (u*i%546)=d i := by
    have h := check hi hi'
    have hn := Nat.mod_lt (u*i) (by decide : 0 < 546)
    by_cases hm : Mixed 546 c (pull 546 u i)
    · have hhigh := (late hi hi' hm).2
      have he : c (pull 546 u i)=c 546 := by
        rcases pull_mixed_exception hs h.1 h.2.1 hm with e | e
        · rw [e,ha]
        · rw [e,hb]
      have hfold : pull 546 u i=546-u*i%546 := by
        unfold pull rep
        omega
      change c (u*i%546)=c (selected (n := 546) c (pull 546 u i))
      unfold selected
      simp only [he, ↓reduceIte]
      rw [hfold, show 546-(546-u*i%546)=u*i%546 by omega]
    · have he : c (u*i%546)=c (546-u*i%546) :=
        Classical.byContradiction fun hbad => hm ((mixed_rep hn).mpr hbad)
      rcases (available_unfold hn (hd i hi hi')).2 with e | e
      · exact e
      · exact he.trans e
  obtain ⟨x,y,hx,hy,hxy,e1,e2⟩ := pull_mono hfive hd
  have ha' : 0 < u*x%546 ∧ u*x%546<546 :=
    ⟨(check hx (by omega)).1,Nat.mod_lt _ (by decide)⟩
  have hb' : 0 < u*y%546 ∧ u*y%546<546 :=
    ⟨(check hy (by omega)).1,Nat.mod_lt _ (by decide)⟩
  have hz' : 0 < u*(x+y)%546 ∧ u*(x+y)%546<546 :=
    ⟨(check (by omega) hxy).1,Nat.mod_lt _ (by decide)⟩
  apply no_oriented hc ha' hb' hz' pull_triple_residue
    ((oriented x hx (by omega)).trans (e1.trans (oriented y hy (by omega)).symm))
    ((oriented y hy (by omega)).trans (e2.trans (oriented (x+y) (by omega) hxy).symm))
  by_cases hm : Mixed 546 c (pull 546 u x)
  · right
    apply Classical.byContradiction
    intro hn
    have h1 := (late hx (by omega) hm).1
    have h2 := (late hy (by omega) ((mixed_rep hb'.2).mpr hn)).1
    omega
  · exact Or.inl (Classical.byContradiction (fun h => hm ((mixed_rep ha'.2).mpr h)))

private theorem other_impossible {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {a b : Nat} (hs : support c a b) (hh : (a,b) ∈ otherCases) : False := by
  simp only [otherCases,List.mem_cons,List.mem_nil_iff,or_false] at hh
  rcases hh with hh | hh | hh <;> cases hh
  · have ha := double_forces hc hfive hs (u := 1) (t := 39) (s := 39)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hb := double_forces hc hfive hs (u := 17) (t := 78) (s := 234)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact high_impossible hc hfive hs (u := 23) (by decide +kernel) ha hb
  · have ha := double_forces hc hfive hs (u := 1) (t := 78) (s := 78)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hb := double_forces hc hfive hs (u := 5) (t := 39) (s := 195)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact high_impossible hc hfive hs (u := 17) (by decide +kernel) ha hb
  · have ha := double_forces hc hfive hs (u := 17) (t := 39) (s := 117)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hb := double_forces hc hfive hs (u := 23) (t := 78) (s := 156)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact high_impossible hc hfive hs (u := 41) (by decide +kernel) ha hb

/-- No two additional labels can cover all mixed pairs beside the mandatory
pair with smaller endpoint 182. Repeating either label is allowed. -/
theorem mixed_outside_any_two {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {a b : Nat} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 272) :
    ∃ s, 1 ≤ s ∧ s ≤ 272 ∧ Mixed 546 c s ∧ s ≠ 182 ∧ s ≠ a ∧ s ≠ b := by
  classical
  by_cases h : ∃ s, 1 ≤ s ∧ s ≤ 272 ∧ Mixed 546 c s ∧ s ≠ 182 ∧ s ≠ a ∧ s ≠ b
  · exact h
  · exfalso
    have hs : support c a b := by
      intro s hs hs' hm
      by_cases h1 : s=182
      · exact Or.inl h1
      · by_cases h2 : s=a
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : s=b
          · exact Or.inr (Or.inr h3)
          · exact (h ⟨s,hs,hs',hm,h1,h2,h3⟩).elim
    have ht := verified_cover ha hab hb
    simp only [covers, hab, ↓reduceIte, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    · exact other_impossible hc hfive hs (List.contains_iff_mem.mp ht)
    · obtain ⟨⟨v,u⟩,hu,hg⟩ := List.any_eq_true.mp ht
      exact lift_good hc hfive hs hu hg

/-- The compulsory mixed pair follows directly from the doubling equation. -/
theorem mixed182 {c : Nat → Fin 6} (hc : Proper 546 c) : Mixed 546 c 182 := by
  intro h
  exact hc 182 182 (by decide) (by decide) (by decide) ⟨rfl,h⟩

/-- Smaller endpoints of mixed pairs. The centre 273 is a singleton. -/
def mixedLabels (c : Nat → Fin 6) : List Nat :=
  (List.range' 1 272).filter fun s => decide (c s ≠ c (546-s))

private theorem label_mem {c : Nat → Fin 6} {s : Nat}
    (lo : 1 ≤ s) (hi : s ≤ 272) (hm : Mixed 546 c s) : s ∈ mixedLabels c :=
  List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨s-1,by omega,by omega⟩,decide_eq_true hm⟩

/-- Any proper six-colouring through 546 has at least four unequal pairs
summing to 546, conditional on the five-colour upper bound at 161. -/
theorem four_le_mixedLabels {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive) :
    4 ≤ (mixedLabels c).length := by
  obtain ⟨x,hx,hx',hxm,hx0,_,_⟩ := mixed_outside_any_two hc hfive
    (a := 182) (b := 182) (by decide) (by decide) (by decide)
  obtain ⟨y,hy,hy',hym,hy0,hyx,_⟩ := mixed_outside_any_two hc hfive
    (a := x) (b := x) hx (by omega) hx'
  obtain ⟨z,hz,hz',hzm,hz0,hza,hzb⟩ := mixed_outside_any_two hc hfive
    (a := min x y) (b := max x y) (by omega) (by omega) (by omega)
  have hzx : z ≠ x := by omega
  have hzy : z ≠ y := by omega
  have nd : ([z,y,x,182] : List Nat).Nodup := by
    simp [List.nodup_cons,hzy,hzx,hz0,hyx,hy0,hx0]
  have incl : ([z,y,x,182] : List Nat) ⊆ mixedLabels c := by
    intro s hs
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact label_mem hz hz' hzm
    · exact label_mem hy hy' hym
    · exact label_mem hx hx' hxm
    · exact label_mem (by decide) (by decide) (mixed182 hc)
  exact nd.length_le_of_subset incl

end ClassicalSchur.MixedPair546
