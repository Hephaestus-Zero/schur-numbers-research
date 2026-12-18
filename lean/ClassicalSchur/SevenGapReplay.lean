/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Adam McKenna
-/
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Intro

/-!
# Kernel proof terms for the seven-gap certificates

The trace begins with input clauses, then gives additions by reverse unit propagation
(RUP). An addition lists a clause, a zero, and the one-based IDs of its propagation
hints. Inputs and additions share one consecutive numbering. Literals use signed
one-based DIMACS numbers. A line beginning with a space continues the previous line.

`sevenGapFormula` elaborates the inputs into a literal list. `sevenGapRefute` takes the
input clauses as hypotheses, proves each addition under the negations of its literals,
and ends with the empty clause. The kernel checks the resulting proof of `Refute`.
`noModel` applies that proof to ordinary clause satisfaction.
-/
namespace ClassicalSchur.SevenGap

/-- A zero-based atom index and its polarity. -/
abbrev Lit := Nat × Bool

/-- A clause as a function from the falsity of all its literals to a contradiction. -/
def Clause (p : Nat → Prop) : List Lit → Prop
  | [] => False
  | (k, positive) :: xs => (if positive then ¬ p k else p k) → Clause p xs

/-- Curried input hypotheses allow the proof term to refer to each clause by a local name. -/
def Refute (p : Nat → Prop) : List (List Lit) → Prop
  | [] => False
  | c :: cs => Clause p c → Refute p cs

namespace Replay
open Lean Meta Elab Tactic

private abbrev Step := List Int × List Nat
private abbrev Database := Array (List Int × Expr)
private abbrev Facts := List (Int × Expr)

private def readData (name : Name) : CoreM (Array (List Int) × List Step) := do
  let some (.lit (.strVal s)) := (← getConstInfo name).value? |
    throwError "expected a literal certificate string"
  let mut inputs := #[]
  let mut steps := []
  for line in (s.replace "\n " " ").splitOn "\n" do
    if line.isEmpty then continue
    let some ns := (line.splitOn " ").mapM String.toInt? | throwError "invalid certificate integers"
    let (lits, tail) := ns.span (· != 0)
    if tail.isEmpty then
      unless steps.isEmpty do throwError "input clause after a derived clause"
      inputs := inputs.push lits
    else
      unless tail.tail.all (· > 0) do throwError "expected a positive hint ID"
      steps := (lits, tail.tail.map Int.toNat) :: steps
  return (inputs, steps.reverse)

elab "sevenGapFormula " id:ident : term => do
  let (inputs, _) ← readData (← resolveGlobalConstNoOverload id)
  return toExpr (inputs.toList.map (·.map (fun x => (x.natAbs - 1, decide (x > 0)))))

private def lit (p : Expr) (x : Int) : Expr :=
  let atom := mkApp p (mkNatLit (x.natAbs - 1))
  if x > 0 then atom else mkNot atom

private def applyClause (facts : Facts) (xs : List Int) (proof : Expr) : MetaM Expr := do
  let args ← xs.mapM fun x => do
    let some v := facts.lookup (-x) | throwError "missing complement of {x}"
    pure v
  return mkAppN proof args.toArray

-- Each hint either gives a conflict or forces its only remaining literal.
private def propagate (p : Expr) (db : Database) (known : Facts) : List Nat → MetaM Expr
  | [] => throwError "propagation ended without a conflict"
  | h :: hs => do
    let some (xs, proof) := db[h - 1]? | throwError "invalid hint {h}"
    match xs.filter (fun x => (known.lookup (-x)).isNone) with
    | [] =>
      unless hs.isEmpty do throwError "unused hints after a conflict"
      applyClause known xs proof
    | [x] =>
      let unit ← withLocalDeclD `assumeOpposite (lit p (-x)) fun y => do
        let body ← applyClause ((-x, y) :: known) xs proof
        let fn ← mkLambdaFVars #[y] body
        return if x > 0 then mkApp2 (mkConst ``Classical.byContradiction) (lit p x) fn else fn
      withLetDecl `unit (lit p x) unit fun v => do
        mkLetFVars #[v] (← propagate p db ((x, v) :: known) hs)
    | _ => throwError "non-unit hint {h}"

private def prove (p : Expr) (db : Database) (hs : List Nat) (known : Facts) :
    List Int → MetaM Expr
  | [] => propagate p db known hs
  | x :: xs => withLocalDeclD `opposite (lit p (-x)) fun v => do
      mkLambdaFVars #[v] (← prove p db hs ((-x, v) :: known) xs)

private def replay (p : Expr) (db : Database) : List Step → MetaM Expr
  | [] => throwError "missing empty clause"
  | (xs, hs) :: steps => do
    let pf ← prove p db hs [] xs
    if xs.isEmpty then
      unless steps.isEmpty do throwError "trailing steps"
      return pf
    let ty ← xs.foldrM (fun x ty => mkArrow (lit p (-x)) ty) (mkConst ``False)
    withLetDecl `derived ty pf fun v => do
      mkLetFVars #[v] (← replay p (db.push (xs, v)) steps)

elab "sevenGapRefute " id:ident : tactic => do
  let (inputs, steps) ← readData (← resolveGlobalConstNoOverload id)
  let goal ← getMainGoal
  let target ← goal.getType
  unless target.isAppOfArity ``Refute 2 do throwError "expected Refute"
  let (ids, remaining) ← goal.introN inputs.size
  remaining.withContext do
    let db := inputs.zip (ids.map mkFVar)
    remaining.assign (← replay target.appFn!.appArg! db steps)
  replaceMainGoal []

end Replay

def TrueLit (p : Nat → Prop) (l : Lit) : Prop :=
  if l.2 then p l.1 else ¬ p l.1

theorem ofSatisfied (p : Nat → Prop) (c : List Lit)
    (h : ∃ l ∈ c, TrueLit p l) : Clause p c := by
  induction c with
  | nil =>
    obtain ⟨_, hm, _⟩ := h
    cases hm
  | cons a cs ih =>
    rcases a with ⟨k, b⟩
    obtain ⟨l, hm, hl⟩ := h
    intro hn
    rcases List.mem_cons.mp hm with he | ht
    · subst l
      cases b
      · exact False.elim (hl hn)
      · exact False.elim (hn hl)
    · exact ih ⟨l, ht, hl⟩

theorem noModel (p : Nat → Prop) (f : List (List Lit)) (r : Refute p f)
    (h : ∀ c ∈ f, ∃ l ∈ c, TrueLit p l) : False := by
  induction f with
  | nil => exact r
  | cons c cs ih =>
    apply ih (r (ofSatisfied p c (h c List.mem_cons_self)))
    intro d hd
    exact h d (List.mem_cons_of_mem _ hd)

end ClassicalSchur.SevenGap
