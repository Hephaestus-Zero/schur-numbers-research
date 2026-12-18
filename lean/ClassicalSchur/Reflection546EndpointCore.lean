/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546Joint

/-! Endpoint-colour domains for mixed complementary pairs. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

def endpointPositions (D : List Nat) : List Nat :=
  D.flatMap fun a => [a,546-a]

def bitPatterns : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitPatterns n).map (false::·) ++ (bitPatterns n).map (true::·)

def bitSites : List Nat → List Bool → List Nat
  | x::xs, b::bs => (if b then [x] else []) ++ bitSites xs bs
  | _, _ => []

def domainValid (D E : List Nat) (good : List (List Nat)) : Bool :=
  !(containsSum E) &&
    (options D).any (fun S => S.all fun s => !(E.contains s)) &&
    (options D).all (fun S => !(S.all fun s => !(E.contains s)) || good.contains S)

def endpointImpossible (D : List Nat) (good : List (List Nat)) : Bool :=
  (bitPatterns (endpointPositions D).length).all fun bits =>
    !(domainValid D (bitSites (endpointPositions D) bits) good)

private theorem bitPatterns_complete (bits : List Bool) : bits ∈ bitPatterns bits.length := by
  induction bits with
  | nil => simp [bitPatterns]
  | cons b bs ih =>
    cases b <;> simp [bitPatterns,ih]

private theorem bitSites_map (P : List Nat) (f : Nat → Bool) :
    bitSites P (P.map f) = P.filter f := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp [bitSites,h,ih]

theorem options_properties {D S : List Nat} (hS : S ∈ options D) :
    S ⊆ endpointPositions D ∧ ∀ a∈D, a∈S ∨ 546-a∈S := by
  induction D generalizing S with
  | nil =>
    simp [options] at hS
    subst S
    simp [endpointPositions]
  | cons a D ih =>
    simp only [options,List.mem_append,List.mem_map] at hS
    rcases hS with ⟨T,hT,rfl⟩ | ⟨T,hT,rfl⟩
    · obtain ⟨hs,hcover⟩ := ih hT
      constructor
      · intro x hx
        simp only [List.mem_cons] at hx
        simp only [endpointPositions,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
        rcases hx with rfl | hx
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (hs hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl List.mem_cons_self
        · exact (hcover x hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    · obtain ⟨hs,hcover⟩ := ih hT
      constructor
      · intro x hx
        simp only [List.mem_cons] at hx
        simp only [endpointPositions,List.flatMap_cons,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
        rcases hx with rfl | hx
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (hs hx)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr List.mem_cons_self
        · exact (hcover x hx).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

/-- Any proper colouring with the given support has a valid endpoint domain. -/
theorem endpointImpossible_false {c : Nat → Fin 6} (hc : Proper 546 c)
    {D : List Nat} (hD : ∀ a∈D, 1≤a ∧ a≤272)
    {good : List (List Nat)}
    (hall : ∀ S∈options D, (∀ s∈S, c s ≠ c 546) → S∈good) :
    endpointImpossible D good = false := by
  let P := endpointPositions D
  let bits := P.map fun x => decide (c x = c 546)
  let E := P.filter fun x => decide (c x = c 546)
  have hbits : bits ∈ bitPatterns P.length := by
    have h := bitPatterns_complete bits
    simpa [bits] using h
  have hE : bitSites P bits = E := bitSites_map P _
  have hbound (x : Nat) (hx : x∈E) : 0<x ∧ x<546 := by
    have hx' := (List.mem_filter.mp hx).1
    obtain ⟨a,ha,hx'⟩ := List.mem_flatMap.mp hx'
    have ha' := hD a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx'
    rcases hx' with rfl | rfl <;> omega
  have hcolour (x : Nat) (hx : x∈E) : c x=c 546 :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hnosum : containsSum E = false := by
    cases h : containsSum E with
    | false => rfl
    | true =>
      simp only [containsSum,List.any_eq_true,List.contains_iff_mem] at h
      obtain ⟨x,hx,y,hy,hxy⟩ := h
      have hx' := hbound x hx
      have hy' := hbound y hy
      have hz' := hbound (x+y) hxy
      exact (hc x y hx'.1 hy'.1 (by omega)
        ⟨(hcolour x hx).trans (hcolour y hy).symm,
          (hcolour y hy).trans (hcolour (x+y) hxy).symm⟩).elim
  have hDlabels : D ⊆ labels := by
    intro a ha
    exact mem_labels.mpr ⟨(hD a ha).1,by have := (hD a ha).2; omega⟩
  obtain ⟨S,hS,hScol,_⟩ := nonendpoint_selection hc D hDlabels
  have avoid (T : List Nat) (hT : T∈options D) (hcol : ∀ x∈T, c x ≠ c 546) :
      (T.all fun x => !(E.contains x)) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have hn : x ∉ E := by
      intro he
      exact hcol x hx (hcolour x he)
    simp [hn]
  have nonendpoint (T : List Nat) (hT : T∈options D)
      (havoid : (T.all fun x => !(E.contains x)) = true) :
      ∀ x∈T, c x ≠ c 546 := by
    intro x hx he
    have hP := (options_properties hT).1 hx
    have hxE : x ∈ E := List.mem_filter.mpr ⟨hP,decide_eq_true he⟩
    have h := List.all_eq_true.mp havoid x hx
    simp [hxE] at h
  have hex : (options D).any (fun T => T.all fun x => !(E.contains x)) = true :=
    List.any_eq_true.mpr ⟨S,hS,avoid S hS hScol⟩
  have hall' : (options D).all (fun T => !(T.all fun x => !(E.contains x)) || good.contains T) = true := by
    apply List.all_eq_true.mpr
    intro T hT
    by_cases havoid : (T.all fun x => !(E.contains x)) = true
    · have hm := hall T hT (nonendpoint T hT havoid)
      rw [Bool.or_eq_true]
      exact Or.inr (List.contains_iff_mem.mpr hm)
    · have hf : (T.all fun x => !(E.contains x)) = false := by
        cases h : (T.all fun x => !(E.contains x)) with
        | false => rfl
        | true => exact (havoid h).elim
      rw [Bool.or_eq_true]
      exact Or.inl (by simp only [hf,Bool.not_false])
  have hv : domainValid D E good = true := by
    unfold domainValid
    simp only [hnosum,hex,hall',Bool.not_false,Bool.true_and]
  cases h : endpointImpossible D good with
  | false => rfl
  | true =>
    have hh := List.all_eq_true.mp h bits hbits
    change (!(domainValid D (bitSites P bits) good)) = true at hh
    rw [hE,hv] at hh
    contradiction

end ClassicalSchur.Reflection546
