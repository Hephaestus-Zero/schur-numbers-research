import ClassicalSchur.ProjectionMarkers182
import ClassicalSchur.SevenRestrictedMultiples
import Lean.Util.CollectAxioms

/-! Check the finite projection arguments and the lift-marker construction. -/

open Lean ClassicalSchur

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``ElevenExceptionalEdges.exceptional_degree_sum,
      ``ElevenExceptionalEdges.exceptional_pivot,
      ``ElevenExceptionalEdges.Sharp.sharp,
      ``Translated182.mem_exceptionalNeighbours_of_intersection,
      ``Translated182.eleven_projection,
      ``Translated182.LiftMarker.mem_palette,
      ``Translated182.LiftMarker.available,
      ``Translated182.exists_signed_markers,
      ``Translated182.no_seven_restricted_multiples_on_sites,
      ``Translated182.no_seven_restricted_multiples] do
    let used ← collectAxioms name
    unless used.all allowed.contains do
      throwError "{name} has unexpected axioms {used}"
    logInfo m!"{name} uses {used}"
