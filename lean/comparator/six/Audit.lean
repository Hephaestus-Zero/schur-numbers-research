import SchurProofLibrary
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-!
Check the conditional proofs, then the imports and declarations of the whole
proof library. Trace the final theorems back to the remaining open inputs.
The allowed lists are upper bounds, so closing an input needs no audit edit.
-/

open Lean ClassicalSchur ClassicalSchur.ObstructionClosure546

run_cmd do
  let standard := #[``propext, ``Quot.sound, ``Classical.choice]
  let inputs := #[
    ``BlueprintS6.noFive, ``BlueprintS6.ramseyFour60,
    ``BlueprintS6.no_exactlyFive, ``BlueprintS6.no_sixTo272]
  for n in #[``unique_row, ``unique_first546_row, ``proper_first546,
      ``no_proper_long_word_of_row_exclusions, ``no_atMostThree, ``no_outside18,
      ``no_outside18_of_noFive, ``remaining_rows_of_noFive,
      ``BlueprintS6.five_le_mixedLabels_of_listed,
      ``BlueprintS6.no_proper546_of_seven_rows, ``schurNumber_six_of_seven_rows,
      ``SevenIsolatedColumns.graph_of_classification_designated,
      ``SevenIsolatedColumns.translatedMarks_card,
      ``SevenIsolatedColumns.periodic_bound,
      ``SevenIsolatedColumns.marks_card_le_315_designated,
      ``SevenIsolatedColumns.translatedMarks0_card_all,
      ``SevenIsolatedColumns.translatedMarks1_card_all,
      ``Reflection546.SevenLastEndpoints.of_sparse, ``Reflection546.SevenLastEndpoints.of_row,
      ``Reflection546.SevenLastEndpoints.Profile.centre_cases,
      ``Reflection546.SevenLastEndpoints.Profile.forced_labels,
      ``Reflection546.SevenLastEndpoints.Profile.terminal_sites,
      ``Reflection546.Centre.at364, ``Reflection546.Centre.normalized_four,
      ``Reflection546.Centre.census_counts, ``Reflection546.Centre.neither_cases,
      ``Reflection546.force_double, ``Reflection546.OtherSignatureEndpoints.of_row,
      ``Reflection546.OtherSignatureEndpoints.Profile.exclusions,
      ``Reflection546.OtherSignatureEndpoints.Profile.fresh78,
      ``FreeSetCapacity.cap_pivot, ``FreeSetCapacity.cap_pivot_div, ``FreeSetCapacity.cap_marks,
      ``FreeSetCapacity.Setup.leaf_false,
      ``BlueprintS6.no_sevenPair_of_noFive, ``BlueprintS6.no_proper546_of_rows_noFive,
      ``schurNumber_six_of_rows_noFive,
      ``Reflection546.SevenLastEndpoints.excluded,
      ``BlueprintS6.no_sevenLast_of_noFive, ``BlueprintS6.no_sevenLast,
      ``BlueprintS6.no_row_of_at364, ``BlueprintS6.rows_of_five, ``schurNumber_six_of_five_rows,
      ``Initial13Exclusion.no_initial13_of_noFive,
      ``Signature905Exclusion.no_signature905_of_noFive,
      ``OtherSignaturesExclusion.no_otherSignatures_of_noFive,
      ``BlueprintS6.no_initial13_of_noFive, ``BlueprintS6.no_initial13,
      ``BlueprintS6.no_signature905_of_noFive, ``BlueprintS6.no_signature905,
      ``BlueprintS6.no_otherSignatures_of_noFive, ``BlueprintS6.no_otherSignatures,
      ``BlueprintS6.five_le_mixedLabels_of_noFive,
      ``BlueprintS6.rows_of_two, ``BlueprintS6.no_proper546_of_two_rows,
      ``schurNumber_six_of_two_rows,
      ``BlueprintS6.no_sevenPair_of_bounds, ``BlueprintS6.no_sevenPair,
      ``SparseTerminal.seventeen_le_splits_of_six_dvd, ``SparseTerminal.seventeen_le_splits,
      ``SparseTerminal.two_terminal_sites_of_le_sixteen,
      ``BlueprintS6.exists_schurColoring545, ``schurNumber_six_lower,
      ``schurNumber_le_iff_noProper_succ, ``noFive_iff_schurNumber_le,
      ``schurNumber_six_of_bounds,
      ``BlueprintS6.no_proper546_of_rows, ``schurNumber_six_of_rows,
      ``BlueprintS6.no_proper546_of_obligations, ``schurNumber_six_of_obligations,
      ``SchurSixClaims.ObstructionClosure546.unique_row,
      ``SchurSixClaims.BlueprintS6.exists_schurColoring545,
      ``SchurSixClaims.BlueprintS6.five_le_mixedLabels_of_noFive,
      ``SchurSixClaims.schurNumber_six_lower,
      ``SchurSixClaims.noFive_iff_schurNumber_le,
      ``SchurSixClaims.schurNumber_six_of_seven_rows,
      ``SchurSixClaims.schurNumber_six_of_rows_noFive,
      ``SchurSixClaims.schurNumber_six_of_five_rows,
      ``SchurSixClaims.schurNumber_six_of_two_rows,
      ``SchurSixClaims.schurNumber_six_of_bounds,
      ``SchurSixClaims.schurNumber_six_of_rows,
      ``SchurSixClaims.schurNumber_six_of_obligations] do
    let axioms ← collectAxioms n
    unless axioms.all standard.contains do
      throwError "{n} has unexpected axioms {axioms}"
    logInfo m!"{n} uses {axioms}"
  let env ← getEnv
  -- Check the files on disk on every run, even when Lake reused every olean.
  -- A proof can live outside its module's namespace, or have a private name.
  let consumers := #[``BlueprintS6.remainingRows, ``BlueprintS6.no_proper546,
    ``schurNumber_six, ``SchurSixClaims.schurNumber_six]
  let inventory ← IO.Process.output { cmd := "git", args := #[
    "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"] }
  unless inventory.exitCode == 0 do
    throwError "Cannot list project sources with Git: {inventory.stderr}"
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut modules : NameSet := {}
  let mut openNames : Array Name := #[]
  let mut privateWitness := false
  for path in inventory.stdout.splitOn "\x00" do
    if path.isEmpty then continue
    let file := System.FilePath.mk path
    let parts := (file.withExtension "").components
    if parts == ["Challenge"] || parts == ["comparator", "six", "SchurSixChallenge"] ||
        parts == ["comparator", "six", "Audit"] then continue
    let parts := if parts.take 2 == ["comparator", "six"] then parts.drop 2 else parts
    let mod := parts.foldl Name.str .anonymous
    if modules.contains mod then
      throwError "Multiple project sources for module {mod} ({file})"
    let some idx := env.getModuleIdx? mod
      | throwError "Missing proof module {mod} ({file}). Import it in SchurProofLibrary."
    modules := modules.insert mod
    -- Equation lemmas may be generated by several modules. Check the body
    -- in each module before looking up its dependencies by name.
    for info in env.header.moduleData[idx.toNat]!.constants do
      let n := info.name
      if let .axiomInfo _ := info then throwError "Project axiom {n} in {mod}"
      checked := checked + 1
      if info.isTheorem then theorems := theorems + 1
      if mod == `SchurSix538 && privateToUserName? n == some `SchurWitness538.check_word538 then
        privateWitness := true
      let mut isOpen := false
      for dep in info.getUsedConstantsAsSet do
        if dep == ``sorryAx && !inputs.contains n then
          throwError "Unexpected placeholder in {n} in {mod}"
        let axioms ← collectAxioms dep
        unless axioms.all (fun a => standard.contains a || a == ``sorryAx) do
          throwError "{n} in {mod} uses {dep} with unexpected axioms {axioms}"
        if axioms.contains ``sorryAx then isOpen := true
      if isOpen then
        unless inputs.contains n || consumers.contains n do
          throwError "{n} in {mod} depends on an open proof"
        openNames := openNames.push n
  unless privateWitness do
    throwError "Audit did not see the private 538 witness proof. Run from lean/ with private imports."
  logInfo m!"Audited {checked} declaration entries ({theorems} theorems) in {modules.size} project modules"
  logInfo m!"Declarations depending on open proofs ({openNames.size}) {openNames}"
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
