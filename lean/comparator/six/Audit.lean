import SchurSixSolution
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
The conditional proof and the existing row producers must be clean. Walk the
open part of the final proof as well, so moving a placeholder into a helper
or introducing a new axiom fails CI even before the last row is closed.
-/

open Lean ClassicalSchur ClassicalSchur.ObstructionClosure546

run_cmd do
  let standard := #[``propext, ``Quot.sound, ``Classical.choice]
  let inputs := #[
    ``BlueprintS6.noFive, ``BlueprintS6.ramseyFour60,
    ``BlueprintS6.no_initial13, ``BlueprintS6.no_sevenLast,
    ``BlueprintS6.no_signature905, ``BlueprintS6.no_otherSignatures,
    ``BlueprintS6.no_exactlyFive, ``BlueprintS6.no_sixTo272]
  for n in #[``unique_row, ``unique_first546_row, ``proper_first546,
      ``no_proper_long_word_of_row_exclusions, ``no_atMostThree, ``no_outside18,
      ``BlueprintS6.no_sevenPair_of_bounds, ``BlueprintS6.no_sevenPair,
      ``BlueprintS6.exists_schurColoring545, ``schurNumber_six_lower,
      ``schurNumber_le_iff_noProper_succ, ``noFive_iff_schurNumber_le,
      ``schurNumber_six_of_bounds,
      ``BlueprintS6.no_proper546_of_rows, ``schurNumber_six_of_rows,
      ``BlueprintS6.no_proper546_of_obligations, ``schurNumber_six_of_obligations,
      ``SchurSixClaims.ObstructionClosure546.unique_row,
      ``SchurSixClaims.BlueprintS6.exists_schurColoring545,
      ``SchurSixClaims.schurNumber_six_lower,
      ``SchurSixClaims.noFive_iff_schurNumber_le,
      ``SchurSixClaims.schurNumber_six_of_bounds,
      ``SchurSixClaims.schurNumber_six_of_rows,
      ``SchurSixClaims.schurNumber_six_of_obligations] do
    let axioms ← collectAxioms n
    unless axioms.all standard.contains do
      throwError "{n} has unexpected axioms {axioms}"
    logInfo m!"{n} uses {axioms}"
  let env ← getEnv
  for root in #[``schurNumber_six, ``SchurSixClaims.schurNumber_six, ``BlueprintS6.no_proper546] do
    let mut seen : NameSet := {}
    let mut pending := #[root]
    let mut holes : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let axioms ← collectAxioms n
      unless axioms.all (fun a => standard.contains a || a == ``sorryAx) do
        throwError "{n} has unexpected axioms {axioms}"
      unless axioms.contains ``sorryAx do continue
      let some info := env.find? n | throwError "Missing declaration {n}"
      for dep in info.getUsedConstantsAsSet do
        if dep == ``sorryAx then
          unless inputs.contains n do
            throwError "Unexpected placeholder in {n}"
          holes := holes.push n
        else
          pending := pending.push dep
    logInfo m!"Open inputs reachable from {root} ({holes.size}) {holes}"
