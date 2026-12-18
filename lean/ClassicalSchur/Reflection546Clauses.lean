/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546OrientAny

/-! Necessary monochromatic site sets for multiplier pullbacks. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

def siteTriple (S : List Nat) (u x y z : Nat) : List Nat :=
  sites S (p u x) ++ sites S (p u y) ++ sites S (p u z)

def candidateTriples (D : List Nat) (u : Nat) : List (Nat × Nat × Nat) :=
  let I := sourceIndices D u
  I.flatMap fun i => I.flatMap fun j => [(i,j,i+j),(j-i,i,j)]

def badSets (D S : List Nat) (u : Nat) : List (List Nat) :=
  (candidateTriples D u).filterMap fun (x,y,z) =>
    if 0<x ∧ 0<y ∧ x+y=z ∧ z≤161 ∧ containsSum (siteTriple S u x y z)=false
    then some (siteTriple S u x y z) else none

def Mono {α : Type} (c : Nat → α) (W : List Nat) : Prop :=
  ∃ v, ∀ x ∈ W, c x = v

private theorem sites_bounds_clause {a : Nat} (ha : a ∈ labels) (S : List Nat) :
    ∀ s ∈ sites S a, 0 < s ∧ s < 546 := by
  have he := mem_labels.mp ha
  intro s hs
  have hs' : s=a ∨ s=546-a := by
    unfold sites at hs
    by_cases h : a ∈ S
    · simp [h] at hs
      exact Or.inl hs
    · by_cases h' : 546-a ∈ S
      · exact Or.inr (by simpa [h,h'] using hs)
      · simpa [h,h'] using hs
  omega

/-- Each valid multiplier supplies a monochromatic sum-free site set from
its finite candidate list. -/
theorem exists_mono_badSet {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {u : Nat} (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546) :
    ∃ W ∈ badSets D S u, Mono c W := by
  classical
  have hl (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : p u i ∈ labels := by
    have h := rep_bounds (hpos i hi hi') (Nat.mod_lt _ (by decide : 0 < 546))
    exact mem_labels.mpr ⟨h.1,p_le u i⟩
  let I := sourceIndices D u
  let s (a : Nat) := if a ∈ S then a else if 546-a ∈ S then 546-a else a
  let d (i : Nat) := c (s (p u i))
  have information (a : Nat) (ha : a ∈ labels) :
      Available 546 c a (c (s a)) ∧ ∀ z ∈ sites S a, c z = c (s a) := by
    by_cases h : a ∈ S
    · simp [h,sites,s,Available,hE]
    by_cases h' : 546-a ∈ S
    · simp [h,h',sites,s,Available,hE]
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
    simp [sites,s,h,h',Available,hne,hclean.symm]
  have hd (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) : Available 546 c (p u i) (d i) :=
    (information _ (hl i hi hi')).1
  obtain ⟨x,y,hx,hy,hxy,exy,eyz⟩ := pull_mono hfive hd
  have hz : 0 < x+y := by omega
  have hxi : x ≤ 161 := by omega
  have hyi : y ≤ 161 := by omega
  have lowInfo (i : Nat) (hi : 0 < i) (hi' : i ≤ 161) (hm : i ∉ I) :
      c (u*i%546) = c (546-u*i%546) := by
    have hh : u*i%546 < 546 := Nat.mod_lt _ (by decide)
    apply Classical.byContradiction
    intro he
    have hD' := hD (p u i) (hl i hi hi') ((mixed_rep hh).mpr he)
    have hm' : i ∈ I := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_range'.mpr ⟨i-1,by omega,by omega⟩,decide_eq_true hD'⟩
    exact hm hm'
  have twoIntact (h :
      (x ∉ I ∧ y ∉ I) ∨ (x ∉ I ∧ x+y ∉ I) ∨ (y ∉ I ∧ x+y ∉ I)) : False := by
    have xa : 0 < u*x%546 ∧ u*x%546 < 546 := ⟨hpos x hx hxi,Nat.mod_lt _ (by decide)⟩
    have ya : 0 < u*y%546 ∧ u*y%546 < 546 := ⟨hpos y hy hyi,Nat.mod_lt _ (by decide)⟩
    have za : 0 < u*(x+y)%546 ∧ u*(x+y)%546 < 546 := ⟨hpos _ hz hxy,Nat.mod_lt _ (by decide)⟩
    have px := available_unfold xa.2 (hd x hx hxi)
    have py := available_unfold ya.2 (hd y hy hyi)
    have pz := available_unfold za.2 (hd _ hz hxy)
    rw [← exy] at py
    rw [← eyz,← exy] at pz
    apply no_lifted hc xa ya za pull_triple_residue px py pz
    rcases h with h | h | h
    · exact Or.inl ⟨lowInfo x hx hxi h.1,lowInfo y hy hyi h.2⟩
    · exact Or.inr (Or.inl ⟨lowInfo x hx hxi h.1,lowInfo _ hz hxy h.2⟩)
    · exact Or.inr (Or.inr ⟨lowInfo y hy hyi h.1,lowInfo _ hz hxy h.2⟩)
  have choose :
      (x ∈ I ∧ y ∈ I) ∨ (x ∈ I ∧ x+y ∈ I) ∨ (y ∈ I ∧ x+y ∈ I) := by
    by_cases h1 : x ∈ I <;> by_cases h2 : y ∈ I <;> by_cases h3 : x+y ∈ I <;>
      simp_all
  have candidate1 (h1 : x ∈ I) (h2 : y ∈ I) : (x,y,x+y) ∈ candidateTriples D u := by
    apply List.mem_flatMap.mpr
    refine ⟨x,h1,?_⟩
    apply List.mem_flatMap.mpr
    exact ⟨y,h2,by simp⟩
  have candidate2 (h1 : x ∈ I) (h2 : x+y ∈ I) : (y,x,x+y) ∈ candidateTriples D u := by
    apply List.mem_flatMap.mpr
    refine ⟨x,h1,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨x+y,h2,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    right
    congr 2 <;> omega
  have candidate3 (h1 : y ∈ I) (h2 : x+y ∈ I) : (x,y,x+y) ∈ candidateTriples D u := by
    apply List.mem_flatMap.mpr
    refine ⟨y,h1,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨x+y,h2,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    right
    congr 2 <;> omega
  have pack (a b : Nat) (ha : 0 < a) (hb : 0 < b) (hs : a+b=x+y)
      (hca : d a=d x) (hcb : d b=d x) (hcan : (a,b,x+y) ∈ candidateTriples D u) :
      ∃ W ∈ badSets D S u, Mono c W := by
    let W := siteTriple S u a b (x+y)
    have ha' : a ≤ 161 := by omega
    have hb' : b ≤ 161 := by omega
    have hW (t : Nat) (ht : t∈W) : 0<t ∧ t<546 ∧ c t=d x := by
      simp only [W,siteTriple,List.mem_append] at ht
      rcases ht with (h | h) | h
      · exact ⟨(sites_bounds_clause (hl a ha ha') S t h).1,
          (sites_bounds_clause (hl a ha ha') S t h).2,
          ((information _ (hl a ha ha')).2 t h).trans hca⟩
      · exact ⟨(sites_bounds_clause (hl b hb hb') S t h).1,
          (sites_bounds_clause (hl b hb hb') S t h).2,
          ((information _ (hl b hb hb')).2 t h).trans hcb⟩
      · exact ⟨(sites_bounds_clause (hl _ hz hxy) S t h).1,
          (sites_bounds_clause (hl _ hz hxy) S t h).2,
          ((information _ (hl _ hz hxy)).2 t h).trans (exy.trans eyz).symm⟩
    have hNo : containsSum W=false := by
      cases hsum : containsSum W with
      | false => rfl
      | true =>
        simp only [containsSum,List.any_eq_true,List.contains_iff_mem] at hsum
        obtain ⟨r,hr,t,ht,hrt⟩ := hsum
        have hr' := hW r hr
        have ht' := hW t ht
        have hrt' := hW (r+t) hrt
        exact (hc r t hr'.1 ht'.1 (by omega)
          ⟨hr'.2.2.trans ht'.2.2.symm,ht'.2.2.trans hrt'.2.2.symm⟩).elim
    refine ⟨W,?_,⟨d x,fun t ht => (hW t ht).2.2⟩⟩
    apply List.mem_filterMap.mpr
    refine ⟨(a,b,x+y),hcan,?_⟩
    change containsSum (siteTriple S u a b (x+y)) = false at hNo
    simp [ha,hb,hs,hxy,hNo,W]
  rcases choose with h | h | h
  · exact pack x y hx hy rfl rfl exy.symm (candidate1 h.1 h.2)
  · exact pack y x hy hx (Nat.add_comm y x) exy.symm rfl (candidate2 h.1 h.2)
  · exact pack x y hx hy rfl rfl exy.symm (candidate3 h.1 h.2)

/-- Every site in a candidate set is a positive position below 546. -/
theorem badSet_bounds {D S : List Nat} {u : Nat}
    (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    {W : List Nat} (hW : W ∈ badSets D S u) :
    ∀ t ∈ W, 0 < t ∧ t < 546 := by
  obtain ⟨⟨x,y,z⟩,_,hresult⟩ := List.mem_filterMap.mp hW
  change (if 0<x ∧ 0<y ∧ x+y=z ∧ z≤161 ∧ containsSum (siteTriple S u x y z)=false
    then some (siteTriple S u x y z) else none) = some W at hresult
  split at hresult
  next hv =>
    simp only [Option.some.injEq] at hresult
    subst W
    have hxl : p u x ∈ labels := by
      have h := rep_bounds (hpos x hv.1 (by omega)) (Nat.mod_lt _ (by decide : 0<546))
      exact mem_labels.mpr ⟨h.1,p_le u x⟩
    have hyl : p u y ∈ labels := by
      have h := rep_bounds (hpos y hv.2.1 (by omega)) (Nat.mod_lt _ (by decide : 0<546))
      exact mem_labels.mpr ⟨h.1,p_le u y⟩
    have hzl : p u z ∈ labels := by
      have h := rep_bounds (hpos z (by omega) (by omega)) (Nat.mod_lt _ (by decide : 0<546))
      exact mem_labels.mpr ⟨h.1,p_le u z⟩
    intro t ht
    simp only [siteTriple,List.mem_append] at ht
    rcases ht with (h | h) | h
    · exact sites_bounds_clause hxl S t h
    · exact sites_bounds_clause hyl S t h
    · exact sites_bounds_clause hzl S t h
  next _ => simp at hresult

def targetsCover (D S : List Nat) (u : Nat) (targets : List (List Nat)) : Bool :=
  (badSets D S u).all fun W =>
    targets.any fun T => T.all fun x => W.contains x

/-- A checked target list contains a monochromatic bounded set. -/
theorem exists_mono_target {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D S : List Nat} (hD : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    (hE : ∀ s ∈ S, c s ≠ c 546) (hcover : ∀ a ∈ D, a ∈ S ∨ 546-a ∈ S)
    {u : Nat} (hpos : ∀ i, 0 < i → i ≤ 161 → 0 < u*i%546)
    {targets : List (List Nat)} (hchecked : targetsCover D S u targets = true) :
    ∃ T ∈ targets, Mono c T ∧ ∀ t ∈ T, 0 < t ∧ t < 546 := by
  obtain ⟨W,hW,⟨q,hq⟩⟩ := exists_mono_badSet hc hfive hD hE hcover hpos
  obtain ⟨T,hT,hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchecked W hW)
  have hsub' : ∀ t∈T, t∈W := by
    intro t ht
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hsub t ht)
  exact ⟨T,hT,⟨q,fun t ht => hq t (hsub' t ht)⟩,
    fun t ht => badSet_bounds hpos hW t (hsub' t ht)⟩

end ClassicalSchur.Reflection546
