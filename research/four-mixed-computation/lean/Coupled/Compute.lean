/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Growth

/-!
# All assignments of the target colours

Colour 0 has the two steps q and x. Colours 1 and 2 have one step
each. The other colours are clean. Each of the five targets has four
choices, since none points to its own colour.
-/

namespace ClassicalSchur.Coupled.Growth
open ThreeSplit.Cycle

-- Check small groups separately to keep peak memory down during replay.
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private def SmallAt (a b g : Colour) := ∀ u v : Colour, u ≠ 1 → v ≠ 2 →
  capacity (pattern a b g u v) 5 (List.finRange 5) ≤ 542

private instance (a b g : Colour) : Decidable (SmallAt a b g) := by unfold SmallAt; infer_instance

private theorem row111 : SmallAt 1 1 1 := by decide +kernel
private theorem row112 : SmallAt 1 1 2 := by decide +kernel
private theorem row113 : SmallAt 1 1 3 := by decide +kernel
private theorem row114 : SmallAt 1 1 4 := by decide +kernel
private theorem row121 : SmallAt 1 2 1 := by decide +kernel
private theorem row122 : SmallAt 1 2 2 := by decide +kernel
private theorem row123 : SmallAt 1 2 3 := by decide +kernel
private theorem row124 : SmallAt 1 2 4 := by decide +kernel
private theorem row131 : SmallAt 1 3 1 := by decide +kernel
private theorem row132 : SmallAt 1 3 2 := by decide +kernel
private theorem row133 : SmallAt 1 3 3 := by decide +kernel
private theorem row134 : SmallAt 1 3 4 := by decide +kernel
private theorem row141 : SmallAt 1 4 1 := by decide +kernel
private theorem row142 : SmallAt 1 4 2 := by decide +kernel
private theorem row143 : SmallAt 1 4 3 := by decide +kernel
private theorem row144 : SmallAt 1 4 4 := by decide +kernel
private theorem row211 : SmallAt 2 1 1 := by decide +kernel
private theorem row212 : SmallAt 2 1 2 := by decide +kernel
private theorem row213 : SmallAt 2 1 3 := by decide +kernel
private theorem row214 : SmallAt 2 1 4 := by decide +kernel
private theorem row221 : SmallAt 2 2 1 := by decide +kernel
private theorem row222 : SmallAt 2 2 2 := by decide +kernel
private theorem row223 : SmallAt 2 2 3 := by decide +kernel
private theorem row224 : SmallAt 2 2 4 := by decide +kernel
private theorem row231 : SmallAt 2 3 1 := by decide +kernel
private theorem row232 : SmallAt 2 3 2 := by decide +kernel
private theorem row233 : SmallAt 2 3 3 := by decide +kernel
private theorem row234 : SmallAt 2 3 4 := by decide +kernel
private theorem row241 : SmallAt 2 4 1 := by decide +kernel
private theorem row242 : SmallAt 2 4 2 := by decide +kernel
private theorem row243 : SmallAt 2 4 3 := by decide +kernel
private theorem row244 : SmallAt 2 4 4 := by decide +kernel
private theorem row311 : SmallAt 3 1 1 := by decide +kernel
private theorem row312 : SmallAt 3 1 2 := by decide +kernel
private theorem row313 : SmallAt 3 1 3 := by decide +kernel
private theorem row314 : SmallAt 3 1 4 := by decide +kernel
private theorem row321 : SmallAt 3 2 1 := by decide +kernel
private theorem row322 : SmallAt 3 2 2 := by decide +kernel
private theorem row323 : SmallAt 3 2 3 := by decide +kernel
private theorem row324 : SmallAt 3 2 4 := by decide +kernel
private theorem row331 : SmallAt 3 3 1 := by decide +kernel
private theorem row332 : SmallAt 3 3 2 := by decide +kernel
private theorem row333 : SmallAt 3 3 3 := by decide +kernel
private theorem row334 : SmallAt 3 3 4 := by decide +kernel
private theorem row341 : SmallAt 3 4 1 := by decide +kernel
private theorem row342 : SmallAt 3 4 2 := by decide +kernel
private theorem row343 : SmallAt 3 4 3 := by decide +kernel
private theorem row344 : SmallAt 3 4 4 := by decide +kernel
private theorem row411 : SmallAt 4 1 1 := by decide +kernel
private theorem row412 : SmallAt 4 1 2 := by decide +kernel
private theorem row413 : SmallAt 4 1 3 := by decide +kernel
private theorem row414 : SmallAt 4 1 4 := by decide +kernel
private theorem row421 : SmallAt 4 2 1 := by decide +kernel
private theorem row422 : SmallAt 4 2 2 := by decide +kernel
private theorem row423 : SmallAt 4 2 3 := by decide +kernel
private theorem row424 : SmallAt 4 2 4 := by decide +kernel
private theorem row431 : SmallAt 4 3 1 := by decide +kernel
private theorem row432 : SmallAt 4 3 2 := by decide +kernel
private theorem row433 : SmallAt 4 3 3 := by decide +kernel
private theorem row434 : SmallAt 4 3 4 := by decide +kernel
private theorem row441 : SmallAt 4 4 1 := by decide +kernel
private theorem row442 : SmallAt 4 4 2 := by decide +kernel
private theorem row443 : SmallAt 4 4 3 := by decide +kernel
private theorem row444 : SmallAt 4 4 4 := by decide +kernel

private theorem nonzero (x : Colour) (h : x ≠ 0) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x
  decide +kernel

theorem small (a b g u v : Colour) (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (hu : u ≠ 1) (hv : v ≠ 2) :
    capacity (pattern a b g u v) 5 (List.finRange 5) ≤ 542 := by
  suffices SmallAt a b g from this u v hu hv
  rcases nonzero a ha with rfl|rfl|rfl|rfl <;>
    rcases nonzero b hb with rfl|rfl|rfl|rfl <;>
    rcases nonzero g hg with rfl|rfl|rfl|rfl
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row121
  · exact row122
  · exact row123
  · exact row124
  · exact row131
  · exact row132
  · exact row133
  · exact row134
  · exact row141
  · exact row142
  · exact row143
  · exact row144
  · exact row211
  · exact row212
  · exact row213
  · exact row214
  · exact row221
  · exact row222
  · exact row223
  · exact row224
  · exact row231
  · exact row232
  · exact row233
  · exact row234
  · exact row241
  · exact row242
  · exact row243
  · exact row244
  · exact row311
  · exact row312
  · exact row313
  · exact row314
  · exact row321
  · exact row322
  · exact row323
  · exact row324
  · exact row331
  · exact row332
  · exact row333
  · exact row334
  · exact row341
  · exact row342
  · exact row343
  · exact row344
  · exact row411
  · exact row412
  · exact row413
  · exact row414
  · exact row421
  · exact row422
  · exact row423
  · exact row424
  · exact row431
  · exact row432
  · exact row433
  · exact row434
  · exact row441
  · exact row442
  · exact row443
  · exact row444

end ClassicalSchur.Coupled.Growth
