import ClassicalSchur.SourceLossCeiling545
import ClassicalSchur.PairBound545
import Lean.Util.CollectAxioms

/-! Check the unconditional pair certificates separately from the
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
