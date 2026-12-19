/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Score

/-! # Independent bounds for the ten-offset and eight-offset links -/
namespace ClassicalSchur.Coupled.Score
open ThreeSplit.Cycle Growth

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private def Line (a b c : Colour) := ∀ d e : Colour, d ≠ 0 → e ≠ 0 →
  score 0 (Ten.double a b c d e) ≤ 273

private instance (a b c : Colour) : Decidable (Line a b c) := by unfold Line; infer_instance

private theorem at111 : Line 1 1 1 := by decide +kernel
private theorem at112 : Line 1 1 2 := by decide +kernel
private theorem at113 : Line 1 1 3 := by decide +kernel
private theorem at114 : Line 1 1 4 := by decide +kernel
private theorem at121 : Line 1 2 1 := by decide +kernel
private theorem at122 : Line 1 2 2 := by decide +kernel
private theorem at123 : Line 1 2 3 := by decide +kernel
private theorem at124 : Line 1 2 4 := by decide +kernel
private theorem at131 : Line 1 3 1 := by decide +kernel
private theorem at132 : Line 1 3 2 := by decide +kernel
private theorem at133 : Line 1 3 3 := by decide +kernel
private theorem at134 : Line 1 3 4 := by decide +kernel
private theorem at141 : Line 1 4 1 := by decide +kernel
private theorem at142 : Line 1 4 2 := by decide +kernel
private theorem at143 : Line 1 4 3 := by decide +kernel
private theorem at144 : Line 1 4 4 := by decide +kernel
private theorem at211 : Line 2 1 1 := by decide +kernel
private theorem at212 : Line 2 1 2 := by decide +kernel
private theorem at213 : Line 2 1 3 := by decide +kernel
private theorem at214 : Line 2 1 4 := by decide +kernel
private theorem at221 : Line 2 2 1 := by decide +kernel
private theorem at222 : Line 2 2 2 := by decide +kernel
private theorem at223 : Line 2 2 3 := by decide +kernel
private theorem at224 : Line 2 2 4 := by decide +kernel
private theorem at231 : Line 2 3 1 := by decide +kernel
private theorem at232 : Line 2 3 2 := by decide +kernel
private theorem at233 : Line 2 3 3 := by decide +kernel
private theorem at234 : Line 2 3 4 := by decide +kernel
private theorem at241 : Line 2 4 1 := by decide +kernel
private theorem at242 : Line 2 4 2 := by decide +kernel
private theorem at243 : Line 2 4 3 := by decide +kernel
private theorem at244 : Line 2 4 4 := by decide +kernel
private theorem at311 : Line 3 1 1 := by decide +kernel
private theorem at312 : Line 3 1 2 := by decide +kernel
private theorem at313 : Line 3 1 3 := by decide +kernel
private theorem at314 : Line 3 1 4 := by decide +kernel
private theorem at321 : Line 3 2 1 := by decide +kernel
private theorem at322 : Line 3 2 2 := by decide +kernel
private theorem at323 : Line 3 2 3 := by decide +kernel
private theorem at324 : Line 3 2 4 := by decide +kernel
private theorem at331 : Line 3 3 1 := by decide +kernel
private theorem at332 : Line 3 3 2 := by decide +kernel
private theorem at333 : Line 3 3 3 := by decide +kernel
private theorem at334 : Line 3 3 4 := by decide +kernel
private theorem at341 : Line 3 4 1 := by decide +kernel
private theorem at342 : Line 3 4 2 := by decide +kernel
private theorem at343 : Line 3 4 3 := by decide +kernel
private theorem at344 : Line 3 4 4 := by decide +kernel
private theorem at411 : Line 4 1 1 := by decide +kernel
private theorem at412 : Line 4 1 2 := by decide +kernel
private theorem at413 : Line 4 1 3 := by decide +kernel
private theorem at414 : Line 4 1 4 := by decide +kernel
private theorem at421 : Line 4 2 1 := by decide +kernel
private theorem at422 : Line 4 2 2 := by decide +kernel
private theorem at423 : Line 4 2 3 := by decide +kernel
private theorem at424 : Line 4 2 4 := by decide +kernel
private theorem at431 : Line 4 3 1 := by decide +kernel
private theorem at432 : Line 4 3 2 := by decide +kernel
private theorem at433 : Line 4 3 3 := by decide +kernel
private theorem at434 : Line 4 3 4 := by decide +kernel
private theorem at441 : Line 4 4 1 := by decide +kernel
private theorem at442 : Line 4 4 2 := by decide +kernel
private theorem at443 : Line 4 4 3 := by decide +kernel
private theorem at444 : Line 4 4 4 := by decide +kernel

private theorem nonzero (x : Colour) (h : x ≠ 0) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x
  decide +kernel

theorem ten (a b c d e : Colour) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) : score 0 (Ten.double a b c d e) ≤ 273 := by
  suffices Line a b c from this d e hd he
  rcases nonzero a ha with rfl|rfl|rfl|rfl <;>
    rcases nonzero b hb with rfl|rfl|rfl|rfl <;>
    rcases nonzero c hc with rfl|rfl|rfl|rfl
  · exact at111
  · exact at112
  · exact at113
  · exact at114
  · exact at121
  · exact at122
  · exact at123
  · exact at124
  · exact at131
  · exact at132
  · exact at133
  · exact at134
  · exact at141
  · exact at142
  · exact at143
  · exact at144
  · exact at211
  · exact at212
  · exact at213
  · exact at214
  · exact at221
  · exact at222
  · exact at223
  · exact at224
  · exact at231
  · exact at232
  · exact at233
  · exact at234
  · exact at241
  · exact at242
  · exact at243
  · exact at244
  · exact at311
  · exact at312
  · exact at313
  · exact at314
  · exact at321
  · exact at322
  · exact at323
  · exact at324
  · exact at331
  · exact at332
  · exact at333
  · exact at334
  · exact at341
  · exact at342
  · exact at343
  · exact at344
  · exact at411
  · exact at412
  · exact at413
  · exact at414
  · exact at421
  · exact at422
  · exact at423
  · exact at424
  · exact at431
  · exact at432
  · exact at433
  · exact at434
  · exact at441
  · exact at442
  · exact at443
  · exact at444

theorem eight : ∀ a b c : Colour, a ≠ 1 → b ≠ 1 → c ≠ 1 →
    score 1 (joint ⟨a,b,c⟩) ≤ 255 := by decide +kernel

end ClassicalSchur.Coupled.Score
