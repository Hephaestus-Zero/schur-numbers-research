import ClassicalSchur.ChargePeriodStrict

/-! Three-colour arithmetic connected to the checked mask-one and periodic
row lemmas. The actual colouring must still supply every row assumption. -/
namespace ClassicalSchur.ChargeColourLoss

open ClassicalSchur.TranslationChargeMasks

/-- An exterior-row set with the hypotheses needed by the charge argument.
The step-33 clean cap is required only in the period-three case. -/
structure Row where
  sites : Finset ℕ
  cap : ℕ
  subset : sites ⊆ Finset.range 78
  size : sites.card ≤ 39
  clean : ∀ t ∈ Finset.range 78,
    (sites ∩ shifted mask1 t).card ≤ cap +
      ((fullColumns sites).filter fun i => fullShift mask1 i t).card
  step_cap : (∀ n : ℕ, (n + 3) % 78 ∈ sites ↔ n % 78 ∈ sites) →
    ∀ w ⊆ sites, ClassicalSchur.ChargePeriodThree.StepClean w → w.card ≤ cap

/-- A three-row colour with a cap on its total clean budget. -/
structure Colour where
  first : Row
  second : Row
  third : Row
  budget : ℕ
  lower : 22 ≤ budget
  upper : budget ≤ 27
  caps : first.cap + second.cap + third.cap ≤ budget

def count (c : Colour) : ℕ := c.first.sites.card + c.second.sites.card + c.third.sites.card

def full (c : Colour) : ℕ := (fullColumns c.first.sites).card +
  (fullColumns c.second.sites).card + (fullColumns c.third.sites).card

def Avoids (r : Row) (d : ℕ) : Prop := ∀ n ∈ r.sites, (n+d)%78 ∉ r.sites

def AvoidsAll (c : Colour) (d : ℕ) : Prop :=
  Avoids c.first d ∧ Avoids c.second d ∧ Avoids c.third d

theorem row_bound (r : Row) :
    7*r.sites.card ≤ 13*r.cap + 5*(fullColumns r.sites).card :=
  mask1_charge78 r.sites r.cap r.subset r.clean

theorem row_tight_budget (r : Row) (hn : 0 < r.sites.card)
    (ht : 7*r.sites.card = 13*r.cap + 5*(fullColumns r.sites).card) :
    16 ≤ r.cap := by
  have heq := ClassicalSchur.ChargePeriodStrict.tight_row_budget_sixteen r.sites r.cap
    r.subset (Finset.card_pos.mp hn) r.size r.clean r.step_cap ht
  omega

theorem row_strict (r : Row) (d : ℕ) (hn : 0 < r.sites.card)
    (heven : d%2 = 0) (havoid : Avoids r d) :
    7*r.sites.card + 1 ≤ 13*r.cap + 5*(fullColumns r.sites).card :=
  ClassicalSchur.ChargePeriodStrict.strict_of_even_shift r.sites r.cap d r.subset
    (Finset.card_pos.mp hn) r.size r.clean r.step_cap heven havoid

/-- Any admissible colour loses one unit. -/
theorem colour_loss (c : Colour) : 7*count c + 1 ≤ 13*c.budget + 5*full c := by
  exact ClassicalSchur.ChargeCostFive.colour_loss
    _ _ _ _ _ _ _ _ _ _ c.first.size c.second.size c.third.size
    c.lower c.upper c.caps (row_bound c.first) (row_bound c.second) (row_bound c.third)
    (row_tight_budget c.first) (row_tight_budget c.second) (row_tight_budget c.third)

/-- A colour that avoids one even distance in all three rows loses two. -/
theorem even_colour_loss (c : Colour) (d : ℕ)
    (heven : d%2 = 0) (havoid : AvoidsAll c d) :
    7*count c + 2 ≤ 13*c.budget + 5*full c := by
  exact ClassicalSchur.ChargeCostFive.even_colour_loss
    _ _ _ _ _ _ _ _ _ _ c.first.size c.second.size c.third.size
    c.lower c.caps (row_bound c.first) (row_bound c.second) (row_bound c.third)
    (fun hn => row_strict c.first d hn heven havoid.1)
    (fun hn => row_strict c.second d hn heven havoid.2.1)
    (fun hn => row_strict c.third d hn heven havoid.2.2)

/-- Two even-distance colours and any third colour lose at least five units. -/
theorem three_colour_loss (a b c : Colour) (d e : ℕ)
    (hd : d%2 = 0) (he : e%2 = 0) (ha : AvoidsAll a d) (hb : AvoidsAll b e) :
    7*(count a + count b + count c) + 5 ≤
      13*(a.budget + b.budget + c.budget) + 5*(full a + full b + full c) :=
  ClassicalSchur.ChargeCostFive.three_colour_loss _ _ _ _ _ _ _ _ _
    (even_colour_loss a d hd ha) (even_colour_loss b e he hb) (colour_loss c)

end ClassicalSchur.ChargeColourLoss
