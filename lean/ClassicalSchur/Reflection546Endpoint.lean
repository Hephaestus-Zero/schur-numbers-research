/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.Reflection546EndpointCore

/-! Joint orientation witnesses constrain endpoint-colour domains. -/
namespace ClassicalSchur.Reflection546
open MixedPairCore

def lookupOrientation (ws : List (List Nat × JointWitness)) (S : List Nat) : JointWitness :=
  ((ws.find? fun w => w.1 == S).map Prod.snd).getD (.direct 0)

def checkedOrientations (D : List Nat) (good : List (List Nat))
    (ws : List (List Nat × JointWitness)) : Bool :=
  (options D).all fun S => good.contains S || validWitness D S (lookupOrientation ws S)

/-- The endpoint-domain test excludes a given support. -/
theorem forbidden_by_endpoint {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D : List Nat} (hD : ∀ a ∈ D, 1≤a ∧ a≤272)
    (hsupport : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    {good : List (List Nat)} {ws : List (List Nat × JointWitness)}
    (horient : checkedOrientations D good ws = true)
    (hendpoint : endpointImpossible D good = true) : False := by
  have hall (S : List Nat) (hS : S ∈ options D)
      (hE : ∀ s∈S, c s ≠ c 546) : S ∈ good := by
    have hh := List.all_eq_true.mp horient S hS
    simp only [Bool.or_eq_true] at hh
    rcases hh with hg | hw
    · exact List.contains_iff_mem.mp hg
    · exact (forbidden_by_witness hc hfive hsupport hE (options_properties hS).2 hw).elim
  have hn := endpointImpossible_false hc hD hall
  rw [hendpoint] at hn
  contradiction

/-- A selected non-endpoint representative can be included in a selection
of non-endpoint representatives for all labels. -/
theorem nonendpoint_selection_with {c : Nat → Fin 6} (hc : Proper 546 c)
    {D : List Nat} (hD : ∀ a∈D, 1≤a ∧ a≤272)
    {a r : Nat} (ha : a∈D) (hr : r=a ∨ r=546-a) (hne : c r ≠ c 546) :
    ∃ S∈options D, r∈S ∧ (∀ s∈S, c s ≠ c 546) ∧
      (∀ x∈D, x∈S ∨ 546-x∈S) := by
  let f (x : Nat) := if x=a then r else selected (n := 546) c x
  have fgood (x : Nat) (hx : x∈D) : (f x=x ∨ f x=546-x) ∧ c (f x) ≠ c 546 := by
    by_cases he : x=a
    · subst x
      simp only [f, ↓reduceIte]
      exact ⟨hr,hne⟩
    · have hx' := hD x hx
      have hav := selected_available hc (c := c) (r := x) (by omega) (by omega)
      have hsel : selected (n := 546) c x = x ∨ selected (n := 546) c x = 546-x := by
        unfold selected
        split <;> simp
      simpa only [f,he,↓reduceIte] using And.intro hsel hav.1
  have options_map (L : List Nat) (h : ∀ x∈L, f x=x ∨ f x=546-x) :
      L.map f ∈ options L := by
    induction L with
    | nil => simp [options]
    | cons x xs ih =>
      have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rcases h x List.mem_cons_self with hx | hx
      · simp only [List.map_cons,options,List.mem_append,List.mem_map]
        exact Or.inl ⟨xs.map f,ht,by simp [hx]⟩
      · simp only [List.map_cons,options,List.mem_append,List.mem_map]
        exact Or.inr ⟨xs.map f,ht,by simp [hx]⟩
  refine ⟨D.map f,options_map D (fun x hx => (fgood x hx).1),?_,?_,?_⟩
  · apply List.mem_map.mpr
    exact ⟨a,ha,by simp [f]⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (fgood y hy).2
  · intro x hx
    have hm : f x ∈ D.map f := List.mem_map.mpr ⟨x,hx,rfl⟩
    rcases (fgood x hx).1 with h | h
    · exact Or.inl (h ▸ hm)
    · exact Or.inr (h ▸ hm)

/-- If no viable selection contains a site, that site has endpoint colour. -/
theorem endpoint_colour_of_absent {c : Nat → Fin 6} (hc : Proper 546 c) (hfive : NoFive)
    {D : List Nat} (hD : ∀ a ∈ D, 1≤a ∧ a≤272)
    (hsupport : ∀ a ∈ labels, Mixed 546 c a → a ∈ D)
    {good : List (List Nat)} {ws : List (List Nat × JointWitness)}
    (horient : checkedOrientations D good ws = true)
    {a r : Nat} (ha : a∈D) (hr : r=a ∨ r=546-a)
    (habsent : ∀ S∈good, r∉S) : c r=c 546 := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨S,hS,hrS,hE,hcover⟩ := nonendpoint_selection_with hc hD ha hr hn
  have hh := List.all_eq_true.mp horient S hS
  simp only [Bool.or_eq_true] at hh
  rcases hh with hg | hw
  · exact habsent S (List.contains_iff_mem.mp hg) hrS
  · exact forbidden_by_witness hc hfive hsupport hE hcover hw

end ClassicalSchur.Reflection546
