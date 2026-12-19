import ClassicalSchur.RobustSources545
import Lean.Util.CollectAxioms

/-! Keep the three-source conclusions conditional on the finite checks. -/

open Lean ClassicalSchur ClassicalSchur.Locked545

example {K : List ℕ} {w v : ℕ → Fin 6}
    (checks : ∀ L ∈ cores, RobustReleaseObstruction L 3)
    (hk : K ∈ cores) (hw : Completes K w) (hv : SchurColoring 546 v)
    (π : Equiv.Perm (Fin 6)) :
    4 ≤ (Finset.univ.filter fun c : Fin 6 =>
      3 ≤ ((Finset.Icc 1 545).filter fun i =>
        (K[i-1]?).getD 6 < 6 ∧ π (w i) = c ∧ π (w i) ≠ v i).card).card :=
  changedSourceLabelsAtLeast_ge_four_perm (checks K hk) hw hv π

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``changedSourceLabels_ge,
      ``releaseObstruction_of_changedSourceLabels_ge,
      ``changedSourceLabels_ge_perm,
      ``changedSourceLabels_ge_four,
      ``RobustReleaseObstruction.of_direct,
      ``changedSourceLabelsAtLeast_ge_four,
      ``changedSourceLabelsAtLeast_ge_four_perm,
      ``RobustReleaseObstruction.releaseObstruction] do
    let used ← collectAxioms name
    unless used.all allowed.contains do
      throwError "{name} has unexpected axioms {used}"
    logInfo m!"{name} uses {used}"
