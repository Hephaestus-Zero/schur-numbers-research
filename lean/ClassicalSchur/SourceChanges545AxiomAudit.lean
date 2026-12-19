import ClassicalSchur.SourceLossCeiling545
import ClassicalSchur.SourceProfile545
import ClassicalSchur.ReleaseExample545
import Lean.Util.CollectAxioms

/-! Check the source profile and release lemmas separately from the
four-colour conclusions that still assume finite checks. -/

open Lean ClassicalSchur ClassicalSchur.Locked545

example {K : List ℕ} {w v : ℕ → Fin 6}
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) :
    3 ≤ (Finset.univ.filter fun c : Fin 6 =>
      5 ≤ ((Finset.Icc 1 545).filter fun i =>
        (K[i-1]?).getD 6 < 6 ∧ π (w i) = c ∧ π (w i) ≠ v i).card).card :=
  three_source_colours_lose_five hk hw hv π

example {K : List ℕ} {w v : ℕ → Fin 6}
    (checks : ∀ L ∈ cores, RobustReleaseObstruction L 3)
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) :
    4 ≤ (Finset.univ.filter fun c : Fin 6 =>
      3 ≤ ((Finset.Icc 1 545).filter fun i =>
        (K[i-1]?).getD 6 < 6 ∧ π (w i) = c ∧ π (w i) ≠ v i).card).card :=
  changedSourceLabelsAtLeast_ge_four_perm (checks K hk) hw hv π

example {K : List ℕ} {w v : ℕ → Fin 6}
    (checks : ∀ L ∈ cores, LossObstruction L 4)
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) :
    4 ≤ (Finset.univ.filter fun c : Fin 6 =>
      4 ≤ ((Finset.Icc 1 545).filter fun i =>
        (K[i-1]?).getD 6 < 6 ∧ π (w i) = c ∧ π (w i) ≠ v i).card).card :=
  four_source_colours_lose_four checks hk hw hv π

-- At 1..5, doubling at 1 and then 2 forces the colours of 2 and 4.
-- The sums 1 + 3 = 4, 1 + 4 = 5 and 2 + 3 = 5 complete the contradiction.
private def instruction (z x y : ℕ) : ℕ := z + 1024 * x + 1048576 * y

private def fiveSteps : PairTrace := .leaf 5
  (instruction 2 1 1 + (instruction 4 2 2 <<< 30) + (instruction 3 1 4 <<< 60) +
    (instruction 5 1 4 <<< 90) + (instruction 5 2 3 <<< 120))

example : checkPairTrace 62 (.fork 1 fiveSteps fiveSteps) 0 0 = true ∧
    checkPairTrace 62 (.fork 1 fiveSteps (.leaf 0 0)) 0 0 = false ∧
    checkPairTrace 62 (.fork 1 (.leaf 0 0) fiveSteps) 0 0 = false ∧
    checkPairTrace 30 (.fork 1 fiveSteps fiveSteps) 0 0 = false := by decide +kernel

-- With target 2 in colour zero, the double at pin 1 costs exactly one pin.
-- An absent target, a wrong digit, or a repeated charge must be rejected.
example : let e := instruction 1 1 2
    lossPack 0 4 0 1 e 0 = true ∧ lossPack 0 0 0 1 e 0 = false ∧
    lossPack 0 4 1 1 e 0 = false ∧ lossPack 0 4 0 2 (e + (e <<< 30)) 0 = false := by
  decide +kernel

-- With two targets already known, the third site of a sum pays on its own.
-- Check addition, subtraction, reuse, a wrong pin colour and a missing target.
example : let e := instruction 3 2 1
    lossPack 0 6 0 1 e 0 = true ∧
    lossPack 0 10 0 1 (instruction 2 3 1) 0 = true ∧
    lossPack 0 6 0 2 (e + (e <<< 30)) 0 = false ∧
    lossPack 0 6 0 1 (instruction 4 2 1) 0 = false ∧
    lossPack 0 6 1 1 e 0 = false ∧ lossPack 0 4 0 1 e 0 = false := by
  decide +kernel

-- The forced set can close a monochromatic sum only for a singleton palette.
-- An explicit colour decision must cover all three sites to close a clash.
example : let none := fun _ : ℕ => 0
    checkPairCase 0 1 1 12 (.mono 1 2) 14 none none = true ∧
    checkPairCase 0 1 2 12 (.mono 1 2) 14 none none = false ∧
    checkPairCase 0 1 1 12 (.mono 1 2) 6 none none = false ∧
    checkPairCase 0 1 1 12 (.clash 1 2 0) 0 (fun _ => 14) none = true ∧
    checkPairCase 0 1 1 12 (.clash 1 2 0) 0 (fun _ => 6) none = false := by
  decide +kernel

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``changedSourceLabels_ge,
      ``checkPairTrace_sound,
      ``lossPack_sound,
      ``checkPairCase_sound,
      ``checkPairRow_sound,
      ``all_pair_rows_five,
      ``three_source_colours_lose_five,
      ``InPatterns.three_source_colours_lose_five,
      ``cores_locked,
      ``terminal_source_loses_twenty_seven,
      ``fixed_adoption_forces_source_loss,
      ``changed_pin_stays_released,
      ``frozen_complement,
      ``Release.update_iff_unblocked,
      ``Release.Repair.changeEndpoint,
      ``Release.exists_repair_iff_representative,
      ``Release.repair_iff_maximal,
      ``Release.repair_iff,
      ``Release.Repair.residual_candidates,
      ``Release.repair_iff_residual_candidates,
      ``Release.mem_candidates_iff_exists_maximalTransfer,
      ``Release.feasible_candidates_iff_unique_maximalTransfer,
      ``Release.image_crossing,
      ``Release.Feasible.card_le_crossing,
      ``Release.Feasible.eq_candidates_of_card,
      ``Release.Feasible.repair_iff_of_card,
      ``Release.crossing_of_frozen_arrival,
      ``Release.update_of_unique_crossing,
      ``Release.MaximalTransfer.mem_of_unique_crossing,
      ``Release.feasible_of_two_sets,
      ``Release.sum_crossing,
      ``Release.sum_released_sites,
      ``population_add_newSites_le,
      ``newSites_disjoint_fixedPins,
      ``population_of_five_counts,
      ``pattern_of_five_counts,
      ``pattern4_hue_two,
      ``alignment_of_five_counts,
      ``alignment_of_five_counts_and_crossings,
      ``transfer_disjoint_fixedPins,
      ``tracked_repair_iff_maximal,
      ``tracked_repair_iff_forced,
      ``completes_of_feasible,
      ``Release2345.cover_card,
      ``Release2345.domain_card,
      ``Release2345.extend,
      ``Release2345.maximal_eq,
      ``Release2345.repair_iff_six,
      ``Release2345.many_transfers,
      ``Release2345.saturated,
      ``Release2345.repair_iff_one,
      ``Release2345.of_counts,
      ``Release2345.three_of_repair,
      ``Release2345.maximal_card_le_three,
      ``Release2345.exists_three_maximal,
      ``Release2345.exists_repair_iff_three,
      ``exists_release_count_example,
      ``checkTerminalCase_sound,
      ``checkTerminalRow_sound,
      ``TerminalLossRow.exists_other,
      ``all_terminal_rows_twelve,
      ``second_source_loses_twelve,
      ``frozen_loss_profile,
      ``source_loss_profile,
      ``InPatterns.source_loss_profile,
      ``releaseObstruction_of_changedSourceLabels_ge,
      ``changedSourceLabels_ge_perm,
      ``changedSourceLabels_ge_four,
      ``RobustReleaseObstruction.of_direct,
      ``changedSourceLabelsAtLeast_ge_four,
      ``changedSourceLabelsAtLeast_ge_four_perm,
      ``RobustReleaseObstruction.releaseObstruction,
      ``LossObstruction.mono,
      ``LossObstruction.changedSourceLabelsAtLeast_ge_four,
      ``LossObstruction.changedSourceLabelsAtLeast_ge_four_perm,
      ``RobustReleaseObstruction.lossObstruction,
      ``four_source_colours_lose_four,
      ``not_lossObstruction_five_third,
      ``not_lossObstruction_five,
      ``loss_threshold_le_four] do
    let used ← collectAxioms name
    unless used.all allowed.contains do
      throwError "{name} has unexpected axioms {used}"
    logInfo m!"{name} uses {used}"
