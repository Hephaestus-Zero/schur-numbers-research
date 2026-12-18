import ClassicalSchur.ElevenProjection182
import ClassicalSchur.SevenRestrictedMultiples
import Lean.Util.CollectAxioms

/-! Check the two finite projection arguments, including the original word statements. -/

open Lean ClassicalSchur

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ElevenExceptionalEdges.exceptional_degree_sum,
      ``ElevenExceptionalEdges.exceptional_pivot,
      ``ElevenExceptionalEdges.Sharp.sharp,
      ``Translated182.mem_exceptionalNeighbours_of_intersection,
      ``Translated182.eleven_projection,
      ``Translated182.no_seven_restricted_multiples_on_sites,
      ``Translated182.no_seven_restricted_multiples] do
    let used ← collectAxioms name
    unless used.all allowed.contains do
      throwError "{name} has unexpected axioms {used}"
    logInfo m!"{name} uses {used}"
