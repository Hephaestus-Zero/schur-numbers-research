/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import ClassicalSchur.CapInteraction
import ClassicalSchur.ColourPresence

/-!
# Interval cap shapes and a five-colour Ramsey obstruction

A distance graph on 307 explicit vertices excludes extensions of the interval
cap shapes to the stated endpoints, assuming the five-colour triangle Ramsey
bound. The class-size classifications are not hypotheses of this file.
-/
namespace ClassicalSchur.IntervalExtension
open CapInteraction ColourPresence

/-- A five-colour edge Ramsey statement on 307 vertices. -/
def RamseyFive307 : Prop := ∀ E : Fin 307 → Fin 307 → Fin 5,
  ∃ x y z, x.val < y.val ∧ y.val < z.val ∧ E x y = E y z ∧ E y z = E x z

def v546 (x : Fin 307) : Nat :=
  if x.val < 109 then x.val else if x.val < 219 then x.val+218 else x.val+436

def v548 (x : Fin 307) : Nat :=
  if x.val < 110 then x.val else if x.val < 220 then x.val+219 else x.val+438

theorem v546_lt {x y : Fin 307} (h : x.val < y.val) : v546 x < v546 y := by
  simp only [v546]
  repeat (first | split | omega)

theorem v548_lt {x y : Fin 307} (h : x.val < y.val) : v548 x < v548 y := by
  simp only [v548]
  repeat (first | split | omega)

theorem v546_le (x : Fin 307) : v546 x ≤ 742 := by
  have h := x.isLt
  simp only [v546]
  repeat (first | split | omega)

theorem v548_le (x : Fin 307) : v548 x ≤ 744 := by
  have h := x.isLt
  simp only [v548]
  repeat (first | split | omega)

theorem v546_gap {x y : Fin 307} (h : x.val < y.val) :
    1 ≤ v546 y-v546 x ∧
      (v546 y-v546 x ≤ 109 ∨ (219 ≤ v546 y-v546 x ∧ v546 y-v546 x ≤ 436) ∨
        (547 ≤ v546 y-v546 x ∧ v546 y-v546 x ≤ 742)) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [v546]
  repeat (first | split | omega)

theorem v548_gap {x y : Fin 307} (h : x.val < y.val) :
    1 ≤ v548 y-v548 x ∧
      (v548 y-v548 x ≤ 109 ∨ (220 ≤ v548 y-v548 x ∧ v548 y-v548 x ≤ 438) ∨
        (549 ≤ v548 y-v548 x ∧ v548 y-v548 x ≤ 744)) := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [v548]
  repeat (first | split | omega)

/-- All differences appearing in the graph avoid the saturated 546 colour. -/
theorem avoided546 {c : Nat → Fin 6} {q : Fin 6}
    (hs : HasShape c 546 q I546)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 742 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    {x y : Fin 307} (hxy : x.val < y.val) : c (v546 y-v546 x) ≠ q := by
  obtain ⟨hp,hgap⟩ := v546_gap hxy
  let d := v546 y-v546 x
  intro he
  rcases hgap with hlow | hmid | hhigh
  · have ha := (hs d hp (by omega)).mp he
    simp only [I546] at ha
    omega
  · have ha := (hs d hp (by omega)).mp he
    simp only [I546] at ha
    omega
  · have rep : ∃ a b, 110 ≤ a ∧ a ≤ 218 ∧ 437 ≤ b ∧ b ≤ 546 ∧ a+b=d := by
      by_cases h : d ≤ 656
      · exact ⟨110,d-110,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨d-546,546,by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨a,b,ha,ha',hb,hb',hab⟩ := rep
    have ca := (hs a (by omega) (by omega)).mpr (by simp [I546,ha,ha'])
    have cb := (hs b (by omega) (by omega)).mpr (by simp [I546,hb,hb'])
    apply proper a b (by omega) (by omega) (by omega)
    exact ⟨ca.trans cb.symm, by simpa [hab] using cb.trans he.symm⟩

/-- The 546 interval cap cannot occur in a proper word reaching 742. -/
theorem not_extend_742 {c : Nat → Fin 6} {q : Fin 6}
    (hs : HasShape c 546 q I546)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 742 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (hr : RamseyFive307) : False := by
  let E : Fin 307 → Fin 307 → Fin 5 := fun x y => encode q (c (v546 y-v546 x))
  obtain ⟨x,y,z,hxy,hyz,h1,h2⟩ := hr E
  have ax := avoided546 hs proper hxy
  have ay := avoided546 hs proper hyz
  have az := avoided546 hs proper (by omega : x.val < z.val)
  have e1 : c (v546 y-v546 x) = c (v546 z-v546 y) := encode_injective ax ay h1
  have e2 : c (v546 z-v546 y) = c (v546 z-v546 x) := encode_injective ay az h2
  have a := v546_lt hxy
  have b := v546_lt hyz
  have cmax := v546_le z
  have sum : v546 y-v546 x+(v546 z-v546 y)=v546 z-v546 x := by omega
  apply proper (v546 y-v546 x) (v546 z-v546 y) (by omega) (by omega) (by omega)
  exact ⟨e1,by simpa [sum] using e2⟩

/-- All differences appearing in the graph avoid the saturated 548 colour. -/
theorem avoided548 {c : Nat → Fin 6} {q : Fin 6}
    (hs : HasShape c 548 q I548)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 744 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    {x y : Fin 307} (hxy : x.val < y.val) : c (v548 y-v548 x) ≠ q := by
  obtain ⟨hp,hgap⟩ := v548_gap hxy
  let d := v548 y-v548 x
  intro he
  rcases hgap with hlow | hmid | hhigh
  · have ha := (hs d hp (by omega)).mp he
    simp only [I548] at ha
    omega
  · have ha := (hs d hp (by omega)).mp he
    simp only [I548] at ha
    omega
  · have rep : ∃ a b, 110 ≤ a ∧ a ≤ 219 ∧ 439 ≤ b ∧ b ≤ 548 ∧ a+b=d := by
      by_cases h : d ≤ 658
      · exact ⟨110,d-110,by omega,by omega,by omega,by omega,by omega⟩
      · exact ⟨d-548,548,by omega,by omega,by omega,by omega,by omega⟩
    obtain ⟨a,b,ha,ha',hb,hb',hab⟩ := rep
    have ca := (hs a (by omega) (by omega)).mpr (by simp [I548,ha,ha'])
    have cb := (hs b (by omega) (by omega)).mpr (by simp [I548,hb,hb'])
    apply proper a b (by omega) (by omega) (by omega)
    exact ⟨ca.trans cb.symm, by simpa [hab] using cb.trans he.symm⟩

/-- The 548 interval cap cannot occur in a proper word reaching 744. -/
theorem not_extend_744 {c : Nat → Fin 6} {q : Fin 6}
    (hs : HasShape c 548 q I548)
    (proper : ∀ x y, 1 ≤ x → 1 ≤ y → x+y ≤ 744 →
      ¬ (c x = c y ∧ c y = c (x+y)))
    (hr : RamseyFive307) : False := by
  let E : Fin 307 → Fin 307 → Fin 5 := fun x y => encode q (c (v548 y-v548 x))
  obtain ⟨x,y,z,hxy,hyz,h1,h2⟩ := hr E
  have ax := avoided548 hs proper hxy
  have ay := avoided548 hs proper hyz
  have az := avoided548 hs proper (by omega : x.val < z.val)
  have e1 : c (v548 y-v548 x) = c (v548 z-v548 y) := encode_injective ax ay h1
  have e2 : c (v548 z-v548 y) = c (v548 z-v548 x) := encode_injective ay az h2
  have a := v548_lt hxy
  have b := v548_lt hyz
  have cmax := v548_le z
  have sum : v548 y-v548 x+(v548 z-v548 y)=v548 z-v548 x := by omega
  apply proper (v548 y-v548 x) (v548 z-v548 y) (by omega) (by omega) (by omega)
  exact ⟨e1,by simpa [sum] using e2⟩

end ClassicalSchur.IntervalExtension
