/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import ClassicalSchur.ColouringRules

/-! A checker for finite traces of ordinary Schur singleton propagation. -/
namespace ClassicalSchur.PropagationCertificate

abbrev Pins := List (Nat × Fin 6)
abbrev Event := Nat × Nat × List (Nat × Nat)
abbrev Trace := List Event
abbrev Conflict := Nat × List (Nat × Nat)
abbrev WitnessLeaf := Nat × Nat × List (Nat × Nat)

def Agrees (w : Nat → Fin 6) (ps : Pins) : Prop :=
  ∀ x d, (x,d) ∈ ps → w x = d

def GoodPair (N : Nat) (ps : Pins) (x : Nat) (d : Fin 6) (p : Nat × Nat) : Prop :=
  0 < x ∧ x ≤ N ∧ 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ N ∧ p.2 ≤ N ∧
  ((p.1,d) ∈ ps ∨ p.1 = x) ∧ ((p.2,d) ∈ ps ∨ p.2 = x) ∧
  (p.1 + p.2 = x ∨ p.1 + x = p.2 ∨ p.2 + x = p.1)

instance (N : Nat) (ps : Pins) (x : Nat) (d : Fin 6) (p : Nat × Nat) :
    Decidable (GoodPair N ps x d p) := inferInstanceAs (Decidable (_ ∧ _))

theorem goodPair_excludes {N : Nat} {ps : Pins} {x : Nat} {d : Fin 6}
    {p : Nat × Nat} {w : Nat → Fin 6} (hc : SchurColoring N w)
    (ha : Agrees w ps) (h : GoodPair N ps x d p) : w x ≠ d := by
  obtain ⟨hx, hxN, hu, hv, huN, hvN, hpu, hpv, hsum⟩ := h
  intro hcx
  have hcu : w p.1 = d := hpu.elim (ha _ _) (fun h => h ▸ hcx)
  have hcv : w p.2 = d := hpv.elim (ha _ _) (fun h => h ▸ hcx)
  rcases hsum with hs | hs | hs
  · apply hc p.1 p.2 hu hv (by omega) (hcu.trans hcv.symm)
    rw [hs, hcx, hcu]
  · apply hc p.1 x hu hx (by omega) (hcu.trans hcx.symm)
    rw [hs, hcv, hcu]
  · apply hc p.2 x hv hx (by omega) (hcv.trans hcx.symm)
    rw [hs, hcu, hcv]

def ValidEvent (N : Nat) (ps : Pins) (e : Event) : Prop :=
  e.2.1 < 6 ∧ ∀ d : Fin 6, d.val ≠ e.2.1 →
    GoodPair N ps e.1 d (e.2.2[d.val]!)

instance (N : Nat) (ps : Pins) (e : Event) : Decidable (ValidEvent N ps e) :=
  inferInstanceAs (Decidable (_ ∧ _))

def applyEvent (ps : Pins) (e : Event) : Pins :=
  (e.1, ⟨e.2.1 % 6, Nat.mod_lt _ (by decide)⟩) :: ps

theorem event_preserves {N : Nat} {ps : Pins} {e : Event} {w : Nat → Fin 6}
    (hc : SchurColoring N w) (ha : Agrees w ps) (he : ValidEvent N ps e) :
    Agrees w (applyEvent ps e) := by
  have hw : (w e.1).val = e.2.1 := by
    by_contra hne
    exact goodPair_excludes hc ha (he.2 (w e.1) hne) rfl
  intro x d hm
  simp only [applyEvent, List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | hm
  · apply Fin.ext
    simp [Nat.mod_eq_of_lt he.1, hw]
  · exact ha x d hm

def run (N : Nat) : Pins → Trace → Option Pins
  | ps, [] => some ps
  | ps, e :: es => if ValidEvent N ps e then run N (applyEvent ps e) es else none

theorem run_preserves {N : Nat} {ps out : Pins} {es : Trace} {w : Nat → Fin 6}
    (hc : SchurColoring N w) (ha : Agrees w ps) (hr : run N ps es = some out) :
    Agrees w out := by
  induction es generalizing ps with
  | nil =>
    simp only [run, Option.some.injEq] at hr
    simpa [hr] using ha
  | cons e es ih =>
    simp only [run] at hr
    split at hr
    next hv => exact ih (event_preserves hc ha hv) hr
    next => contradiction

def ValidConflict (N : Nat) (ps : Pins) (q : Conflict) : Prop :=
  ∀ d : Fin 6, GoodPair N ps q.1 d (q.2[d.val]!)

instance (N : Nat) (ps : Pins) (q : Conflict) : Decidable (ValidConflict N ps q) :=
  inferInstanceAs (Decidable (∀ _ : Fin 6, _))

theorem conflict_sound {N : Nat} {ps : Pins} {q : Conflict} {w : Nat → Fin 6}
    (hc : SchurColoring N w) (ha : Agrees w ps) (hq : ValidConflict N ps q) : False :=
  goodPair_excludes hc ha (hq (w q.1)) rfl

/-- A previously assigned value is contradicted by one pair. -/
def ValidPinConflict (N : Nat) (ps : Pins) (x c : Nat) (p : Nat × Nat) : Prop :=
  ∃ d : Fin 6, d.val = c ∧ (x,d) ∈ ps ∧ GoodPair N ps x d p

instance (N : Nat) (ps : Pins) (x c : Nat) (p : Nat × Nat) :
    Decidable (ValidPinConflict N ps x c p) :=
  inferInstanceAs (Decidable (∃ _ : Fin 6, _))

theorem pinConflict_sound {N : Nat} {ps : Pins} {x c : Nat} {p : Nat × Nat}
    {w : Nat → Fin 6} (hc : SchurColoring N w) (ha : Agrees w ps)
    (h : ValidPinConflict N ps x c p) : False := by
  obtain ⟨d, _, hx, hp⟩ := h
  exact goodPair_excludes hc ha hp (ha x d hx)

/-- Every witness uses three sites at most 291, all outside 13ℕ. -/
def ValidWitness (ps : Pins) (q : WitnessLeaf) : Prop :=
  0 < q.1 ∧ q.1 < 546 ∧ q.2.1 < 6 ∧ ∀ d : Fin 6, d.val ≠ q.2.1 →
    let p := q.2.2[d.val]!
    0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 546 ∧
    p.1 ≤ 291 ∧ 546 - p.1 ≤ 291 ∧ p.2 ≤ 291 ∧
    p.1 % 13 ≠ 0 ∧ (546 - p.1) % 13 ≠ 0 ∧ p.2 % 13 ≠ 0 ∧
    (p.1 - p.2 = q.1 ∨ p.1 - p.2 = 546 - q.1) ∧
    (p.1,d) ∈ ps ∧ (546 - p.1,d) ∈ ps ∧ (p.2,d) ∈ ps

instance (ps : Pins) (q : WitnessLeaf) : Decidable (ValidWitness ps q) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem witness_sound {ps : Pins} {q : WitnessLeaf} {w : Nat → Fin 6}
    (ha : Agrees w ps) (h : ValidWitness ps q) :
    ∃ c : Fin 6, ∀ d : Fin 6, d ≠ c →
      ∃ x y, 0 < y ∧ y < x ∧ x < 546 ∧
        x ≤ 291 ∧ 546 - x ≤ 291 ∧ y ≤ 291 ∧
        x % 13 ≠ 0 ∧ (546 - x) % 13 ≠ 0 ∧ y % 13 ≠ 0 ∧
        (x - y = q.1 ∨ x - y = 546 - q.1) ∧
        w x = d ∧ w (546 - x) = d ∧ w y = d := by
  let c : Fin 6 := ⟨q.2.1, h.2.2.1⟩
  refine ⟨c, ?_⟩
  intro d hd
  have hv := h.2.2.2 d (fun he => hd (Fin.ext he))
  obtain ⟨hy, hyx, hx, hx291, hmx291, hy291, hnx, hnm, hny, hgap, hp, hm, hy'⟩ := hv
  exact ⟨_, _, hy, hyx, hx, hx291, hmx291, hy291, hnx, hnm, hny,
    hgap, ha _ _ hp, ha _ _ hm, ha _ _ hy'⟩

end ClassicalSchur.PropagationCertificate

namespace ClassicalSchur.PropagationCertificate

inductive Leaf where
  | conflict (q : Conflict)
  | pinConflict (x c : Nat) (p : Nat × Nat)
  | witness (q : WitnessLeaf)
  deriving Repr

def ValidLeaf (N : Nat) (ps : Pins) : Leaf → Prop
  | .conflict q => ValidConflict N ps q
  | .pinConflict x c p => ValidPinConflict N ps x c p
  | .witness q => ValidWitness ps q

instance (N : Nat) (ps : Pins) (l : Leaf) : Decidable (ValidLeaf N ps l) := by
  cases l <;> dsimp [ValidLeaf] <;> infer_instance

def Branch := Trace × Leaf

def ValidBranch (N : Nat) (ps : Pins) (b : Branch) : Prop :=
  match run N ps b.1 with
  | none => False
  | some out => ValidLeaf N out b.2

instance (N : Nat) (ps : Pins) (b : Branch) : Decidable (ValidBranch N ps b) := by
  unfold ValidBranch
  split <;> infer_instance

def WitnessResult (w : Nat → Fin 6) : Prop :=
  ∃ t c : Nat, 0 < t ∧ t < 546 ∧ c < 6 ∧ ∀ d : Fin 6, d.val ≠ c →
    ∃ x y, 0 < y ∧ y < x ∧ x < 546 ∧
      x ≤ 291 ∧ 546 - x ≤ 291 ∧ y ≤ 291 ∧
      x % 13 ≠ 0 ∧ (546 - x) % 13 ≠ 0 ∧ y % 13 ≠ 0 ∧
      (x - y = t ∨ x - y = 546 - t) ∧
      w x = d ∧ w (546 - x) = d ∧ w y = d

theorem branch_sound {N : Nat} {ps : Pins} {b : Branch} {w : Nat → Fin 6}
    (hc : SchurColoring N w) (ha : Agrees w ps) (hb : ValidBranch N ps b) :
    WitnessResult w := by
  unfold ValidBranch at hb
  cases hr : run N ps b.1 with
  | none => simp [hr] at hb
  | some out =>
    have ho := run_preserves hc ha hr
    cases hl : b.2 with
    | conflict q =>
      exact False.elim (conflict_sound hc ho (by simpa [hr, hl, ValidLeaf] using hb))
    | pinConflict x c p =>
      exact False.elim (pinConflict_sound hc ho (by simpa [hr, hl, ValidLeaf] using hb))
    | witness q =>
      have hv : ValidWitness out q := by simpa [hr, hl, ValidLeaf] using hb
      obtain ⟨c, h⟩ := witness_sound ho hv
      refine ⟨q.1, c.val, hv.1, hv.2.1, c.isLt, ?_⟩
      intro d hd
      exact h d (fun he => hd (congrArg Fin.val he))

/-- Cover every possible colour of the selected branch site. -/
theorem six_branch_sound {N site : Nat} {ps : Pins} {w : Nat → Fin 6}
    (bs : Fin 6 → Branch) (hc : SchurColoring N w) (ha : Agrees w ps)
    (hb : ∀ d, ValidBranch N ((site,d) :: ps) (bs d)) : WitnessResult w := by
  apply branch_sound hc _ (hb (w site))
  intro x d hm
  simp only [List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | hm
  · rfl
  · exact ha x d hm

end ClassicalSchur.PropagationCertificate
