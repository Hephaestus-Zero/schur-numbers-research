/-
Copyright (c) 2026 Onur Eşer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Onur Eşer
-/
import Coupled.Ten

/-!
# Capacity with two coincident colours off the centre

Each of five test differences is assigned a colour other than 0.
The single step in colour 1 has one further target, different from 1.
Check 4^6 possibilities in small rows to limit memory during replay.
-/

namespace ClassicalSchur.Coupled.Ten
open ThreeSplit.Cycle Growth

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

private def SmallAt (a b c d : Colour) := ∀ e t : Colour, e ≠ 0 → t ≠ 1 →
  capacity (book a b c d e t) 5 (List.finRange 5) ≤ 543

private instance (a b c d : Colour) : Decidable (SmallAt a b c d) := by unfold SmallAt; infer_instance

private theorem row1111 : SmallAt 1 1 1 1 := by decide +kernel
private theorem row1112 : SmallAt 1 1 1 2 := by decide +kernel
private theorem row1113 : SmallAt 1 1 1 3 := by decide +kernel
private theorem row1114 : SmallAt 1 1 1 4 := by decide +kernel
private theorem row1121 : SmallAt 1 1 2 1 := by decide +kernel
private theorem row1122 : SmallAt 1 1 2 2 := by decide +kernel
private theorem row1123 : SmallAt 1 1 2 3 := by decide +kernel
private theorem row1124 : SmallAt 1 1 2 4 := by decide +kernel
private theorem row1131 : SmallAt 1 1 3 1 := by decide +kernel
private theorem row1132 : SmallAt 1 1 3 2 := by decide +kernel
private theorem row1133 : SmallAt 1 1 3 3 := by decide +kernel
private theorem row1134 : SmallAt 1 1 3 4 := by decide +kernel
private theorem row1141 : SmallAt 1 1 4 1 := by decide +kernel
private theorem row1142 : SmallAt 1 1 4 2 := by decide +kernel
private theorem row1143 : SmallAt 1 1 4 3 := by decide +kernel
private theorem row1144 : SmallAt 1 1 4 4 := by decide +kernel
private theorem row1211 : SmallAt 1 2 1 1 := by decide +kernel
private theorem row1212 : SmallAt 1 2 1 2 := by decide +kernel
private theorem row1213 : SmallAt 1 2 1 3 := by decide +kernel
private theorem row1214 : SmallAt 1 2 1 4 := by decide +kernel
private theorem row1221 : SmallAt 1 2 2 1 := by decide +kernel
private theorem row1222 : SmallAt 1 2 2 2 := by decide +kernel
private theorem row1223 : SmallAt 1 2 2 3 := by decide +kernel
private theorem row1224 : SmallAt 1 2 2 4 := by decide +kernel
private theorem row1231 : SmallAt 1 2 3 1 := by decide +kernel
private theorem row1232 : SmallAt 1 2 3 2 := by decide +kernel
private theorem row1233 : SmallAt 1 2 3 3 := by decide +kernel
private theorem row1234 : SmallAt 1 2 3 4 := by decide +kernel
private theorem row1241 : SmallAt 1 2 4 1 := by decide +kernel
private theorem row1242 : SmallAt 1 2 4 2 := by decide +kernel
private theorem row1243 : SmallAt 1 2 4 3 := by decide +kernel
private theorem row1244 : SmallAt 1 2 4 4 := by decide +kernel
private theorem row1311 : SmallAt 1 3 1 1 := by decide +kernel
private theorem row1312 : SmallAt 1 3 1 2 := by decide +kernel
private theorem row1313 : SmallAt 1 3 1 3 := by decide +kernel
private theorem row1314 : SmallAt 1 3 1 4 := by decide +kernel
private theorem row1321 : SmallAt 1 3 2 1 := by decide +kernel
private theorem row1322 : SmallAt 1 3 2 2 := by decide +kernel
private theorem row1323 : SmallAt 1 3 2 3 := by decide +kernel
private theorem row1324 : SmallAt 1 3 2 4 := by decide +kernel
private theorem row1331 : SmallAt 1 3 3 1 := by decide +kernel
private theorem row1332 : SmallAt 1 3 3 2 := by decide +kernel
private theorem row1333 : SmallAt 1 3 3 3 := by decide +kernel
private theorem row1334 : SmallAt 1 3 3 4 := by decide +kernel
private theorem row1341 : SmallAt 1 3 4 1 := by decide +kernel
private theorem row1342 : SmallAt 1 3 4 2 := by decide +kernel
private theorem row1343 : SmallAt 1 3 4 3 := by decide +kernel
private theorem row1344 : SmallAt 1 3 4 4 := by decide +kernel
private theorem row1411 : SmallAt 1 4 1 1 := by decide +kernel
private theorem row1412 : SmallAt 1 4 1 2 := by decide +kernel
private theorem row1413 : SmallAt 1 4 1 3 := by decide +kernel
private theorem row1414 : SmallAt 1 4 1 4 := by decide +kernel
private theorem row1421 : SmallAt 1 4 2 1 := by decide +kernel
private theorem row1422 : SmallAt 1 4 2 2 := by decide +kernel
private theorem row1423 : SmallAt 1 4 2 3 := by decide +kernel
private theorem row1424 : SmallAt 1 4 2 4 := by decide +kernel
private theorem row1431 : SmallAt 1 4 3 1 := by decide +kernel
private theorem row1432 : SmallAt 1 4 3 2 := by decide +kernel
private theorem row1433 : SmallAt 1 4 3 3 := by decide +kernel
private theorem row1434 : SmallAt 1 4 3 4 := by decide +kernel
private theorem row1441 : SmallAt 1 4 4 1 := by decide +kernel
private theorem row1442 : SmallAt 1 4 4 2 := by decide +kernel
private theorem row1443 : SmallAt 1 4 4 3 := by decide +kernel
private theorem row1444 : SmallAt 1 4 4 4 := by decide +kernel
private theorem row2111 : SmallAt 2 1 1 1 := by decide +kernel
private theorem row2112 : SmallAt 2 1 1 2 := by decide +kernel
private theorem row2113 : SmallAt 2 1 1 3 := by decide +kernel
private theorem row2114 : SmallAt 2 1 1 4 := by decide +kernel
private theorem row2121 : SmallAt 2 1 2 1 := by decide +kernel
private theorem row2122 : SmallAt 2 1 2 2 := by decide +kernel
private theorem row2123 : SmallAt 2 1 2 3 := by decide +kernel
private theorem row2124 : SmallAt 2 1 2 4 := by decide +kernel
private theorem row2131 : SmallAt 2 1 3 1 := by decide +kernel
private theorem row2132 : SmallAt 2 1 3 2 := by decide +kernel
private theorem row2133 : SmallAt 2 1 3 3 := by decide +kernel
private theorem row2134 : SmallAt 2 1 3 4 := by decide +kernel
private theorem row2141 : SmallAt 2 1 4 1 := by decide +kernel
private theorem row2142 : SmallAt 2 1 4 2 := by decide +kernel
private theorem row2143 : SmallAt 2 1 4 3 := by decide +kernel
private theorem row2144 : SmallAt 2 1 4 4 := by decide +kernel
private theorem row2211 : SmallAt 2 2 1 1 := by decide +kernel
private theorem row2212 : SmallAt 2 2 1 2 := by decide +kernel
private theorem row2213 : SmallAt 2 2 1 3 := by decide +kernel
private theorem row2214 : SmallAt 2 2 1 4 := by decide +kernel
private theorem row2221 : SmallAt 2 2 2 1 := by decide +kernel
private theorem row2222 : SmallAt 2 2 2 2 := by decide +kernel
private theorem row2223 : SmallAt 2 2 2 3 := by decide +kernel
private theorem row2224 : SmallAt 2 2 2 4 := by decide +kernel
private theorem row2231 : SmallAt 2 2 3 1 := by decide +kernel
private theorem row2232 : SmallAt 2 2 3 2 := by decide +kernel
private theorem row2233 : SmallAt 2 2 3 3 := by decide +kernel
private theorem row2234 : SmallAt 2 2 3 4 := by decide +kernel
private theorem row2241 : SmallAt 2 2 4 1 := by decide +kernel
private theorem row2242 : SmallAt 2 2 4 2 := by decide +kernel
private theorem row2243 : SmallAt 2 2 4 3 := by decide +kernel
private theorem row2244 : SmallAt 2 2 4 4 := by decide +kernel
private theorem row2311 : SmallAt 2 3 1 1 := by decide +kernel
private theorem row2312 : SmallAt 2 3 1 2 := by decide +kernel
private theorem row2313 : SmallAt 2 3 1 3 := by decide +kernel
private theorem row2314 : SmallAt 2 3 1 4 := by decide +kernel
private theorem row2321 : SmallAt 2 3 2 1 := by decide +kernel
private theorem row2322 : SmallAt 2 3 2 2 := by decide +kernel
private theorem row2323 : SmallAt 2 3 2 3 := by decide +kernel
private theorem row2324 : SmallAt 2 3 2 4 := by decide +kernel
private theorem row2331 : SmallAt 2 3 3 1 := by decide +kernel
private theorem row2332 : SmallAt 2 3 3 2 := by decide +kernel
private theorem row2333 : SmallAt 2 3 3 3 := by decide +kernel
private theorem row2334 : SmallAt 2 3 3 4 := by decide +kernel
private theorem row2341 : SmallAt 2 3 4 1 := by decide +kernel
private theorem row2342 : SmallAt 2 3 4 2 := by decide +kernel
private theorem row2343 : SmallAt 2 3 4 3 := by decide +kernel
private theorem row2344 : SmallAt 2 3 4 4 := by decide +kernel
private theorem row2411 : SmallAt 2 4 1 1 := by decide +kernel
private theorem row2412 : SmallAt 2 4 1 2 := by decide +kernel
private theorem row2413 : SmallAt 2 4 1 3 := by decide +kernel
private theorem row2414 : SmallAt 2 4 1 4 := by decide +kernel
private theorem row2421 : SmallAt 2 4 2 1 := by decide +kernel
private theorem row2422 : SmallAt 2 4 2 2 := by decide +kernel
private theorem row2423 : SmallAt 2 4 2 3 := by decide +kernel
private theorem row2424 : SmallAt 2 4 2 4 := by decide +kernel
private theorem row2431 : SmallAt 2 4 3 1 := by decide +kernel
private theorem row2432 : SmallAt 2 4 3 2 := by decide +kernel
private theorem row2433 : SmallAt 2 4 3 3 := by decide +kernel
private theorem row2434 : SmallAt 2 4 3 4 := by decide +kernel
private theorem row2441 : SmallAt 2 4 4 1 := by decide +kernel
private theorem row2442 : SmallAt 2 4 4 2 := by decide +kernel
private theorem row2443 : SmallAt 2 4 4 3 := by decide +kernel
private theorem row2444 : SmallAt 2 4 4 4 := by decide +kernel
private theorem row3111 : SmallAt 3 1 1 1 := by decide +kernel
private theorem row3112 : SmallAt 3 1 1 2 := by decide +kernel
private theorem row3113 : SmallAt 3 1 1 3 := by decide +kernel
private theorem row3114 : SmallAt 3 1 1 4 := by decide +kernel
private theorem row3121 : SmallAt 3 1 2 1 := by decide +kernel
private theorem row3122 : SmallAt 3 1 2 2 := by decide +kernel
private theorem row3123 : SmallAt 3 1 2 3 := by decide +kernel
private theorem row3124 : SmallAt 3 1 2 4 := by decide +kernel
private theorem row3131 : SmallAt 3 1 3 1 := by decide +kernel
private theorem row3132 : SmallAt 3 1 3 2 := by decide +kernel
private theorem row3133 : SmallAt 3 1 3 3 := by decide +kernel
private theorem row3134 : SmallAt 3 1 3 4 := by decide +kernel
private theorem row3141 : SmallAt 3 1 4 1 := by decide +kernel
private theorem row3142 : SmallAt 3 1 4 2 := by decide +kernel
private theorem row3143 : SmallAt 3 1 4 3 := by decide +kernel
private theorem row3144 : SmallAt 3 1 4 4 := by decide +kernel
private theorem row3211 : SmallAt 3 2 1 1 := by decide +kernel
private theorem row3212 : SmallAt 3 2 1 2 := by decide +kernel
private theorem row3213 : SmallAt 3 2 1 3 := by decide +kernel
private theorem row3214 : SmallAt 3 2 1 4 := by decide +kernel
private theorem row3221 : SmallAt 3 2 2 1 := by decide +kernel
private theorem row3222 : SmallAt 3 2 2 2 := by decide +kernel
private theorem row3223 : SmallAt 3 2 2 3 := by decide +kernel
private theorem row3224 : SmallAt 3 2 2 4 := by decide +kernel
private theorem row3231 : SmallAt 3 2 3 1 := by decide +kernel
private theorem row3232 : SmallAt 3 2 3 2 := by decide +kernel
private theorem row3233 : SmallAt 3 2 3 3 := by decide +kernel
private theorem row3234 : SmallAt 3 2 3 4 := by decide +kernel
private theorem row3241 : SmallAt 3 2 4 1 := by decide +kernel
private theorem row3242 : SmallAt 3 2 4 2 := by decide +kernel
private theorem row3243 : SmallAt 3 2 4 3 := by decide +kernel
private theorem row3244 : SmallAt 3 2 4 4 := by decide +kernel
private theorem row3311 : SmallAt 3 3 1 1 := by decide +kernel
private theorem row3312 : SmallAt 3 3 1 2 := by decide +kernel
private theorem row3313 : SmallAt 3 3 1 3 := by decide +kernel
private theorem row3314 : SmallAt 3 3 1 4 := by decide +kernel
private theorem row3321 : SmallAt 3 3 2 1 := by decide +kernel
private theorem row3322 : SmallAt 3 3 2 2 := by decide +kernel
private theorem row3323 : SmallAt 3 3 2 3 := by decide +kernel
private theorem row3324 : SmallAt 3 3 2 4 := by decide +kernel
private theorem row3331 : SmallAt 3 3 3 1 := by decide +kernel
private theorem row3332 : SmallAt 3 3 3 2 := by decide +kernel
private theorem row3333 : SmallAt 3 3 3 3 := by decide +kernel
private theorem row3334 : SmallAt 3 3 3 4 := by decide +kernel
private theorem row3341 : SmallAt 3 3 4 1 := by decide +kernel
private theorem row3342 : SmallAt 3 3 4 2 := by decide +kernel
private theorem row3343 : SmallAt 3 3 4 3 := by decide +kernel
private theorem row3344 : SmallAt 3 3 4 4 := by decide +kernel
private theorem row3411 : SmallAt 3 4 1 1 := by decide +kernel
private theorem row3412 : SmallAt 3 4 1 2 := by decide +kernel
private theorem row3413 : SmallAt 3 4 1 3 := by decide +kernel
private theorem row3414 : SmallAt 3 4 1 4 := by decide +kernel
private theorem row3421 : SmallAt 3 4 2 1 := by decide +kernel
private theorem row3422 : SmallAt 3 4 2 2 := by decide +kernel
private theorem row3423 : SmallAt 3 4 2 3 := by decide +kernel
private theorem row3424 : SmallAt 3 4 2 4 := by decide +kernel
private theorem row3431 : SmallAt 3 4 3 1 := by decide +kernel
private theorem row3432 : SmallAt 3 4 3 2 := by decide +kernel
private theorem row3433 : SmallAt 3 4 3 3 := by decide +kernel
private theorem row3434 : SmallAt 3 4 3 4 := by decide +kernel
private theorem row3441 : SmallAt 3 4 4 1 := by decide +kernel
private theorem row3442 : SmallAt 3 4 4 2 := by decide +kernel
private theorem row3443 : SmallAt 3 4 4 3 := by decide +kernel
private theorem row3444 : SmallAt 3 4 4 4 := by decide +kernel
private theorem row4111 : SmallAt 4 1 1 1 := by decide +kernel
private theorem row4112 : SmallAt 4 1 1 2 := by decide +kernel
private theorem row4113 : SmallAt 4 1 1 3 := by decide +kernel
private theorem row4114 : SmallAt 4 1 1 4 := by decide +kernel
private theorem row4121 : SmallAt 4 1 2 1 := by decide +kernel
private theorem row4122 : SmallAt 4 1 2 2 := by decide +kernel
private theorem row4123 : SmallAt 4 1 2 3 := by decide +kernel
private theorem row4124 : SmallAt 4 1 2 4 := by decide +kernel
private theorem row4131 : SmallAt 4 1 3 1 := by decide +kernel
private theorem row4132 : SmallAt 4 1 3 2 := by decide +kernel
private theorem row4133 : SmallAt 4 1 3 3 := by decide +kernel
private theorem row4134 : SmallAt 4 1 3 4 := by decide +kernel
private theorem row4141 : SmallAt 4 1 4 1 := by decide +kernel
private theorem row4142 : SmallAt 4 1 4 2 := by decide +kernel
private theorem row4143 : SmallAt 4 1 4 3 := by decide +kernel
private theorem row4144 : SmallAt 4 1 4 4 := by decide +kernel
private theorem row4211 : SmallAt 4 2 1 1 := by decide +kernel
private theorem row4212 : SmallAt 4 2 1 2 := by decide +kernel
private theorem row4213 : SmallAt 4 2 1 3 := by decide +kernel
private theorem row4214 : SmallAt 4 2 1 4 := by decide +kernel
private theorem row4221 : SmallAt 4 2 2 1 := by decide +kernel
private theorem row4222 : SmallAt 4 2 2 2 := by decide +kernel
private theorem row4223 : SmallAt 4 2 2 3 := by decide +kernel
private theorem row4224 : SmallAt 4 2 2 4 := by decide +kernel
private theorem row4231 : SmallAt 4 2 3 1 := by decide +kernel
private theorem row4232 : SmallAt 4 2 3 2 := by decide +kernel
private theorem row4233 : SmallAt 4 2 3 3 := by decide +kernel
private theorem row4234 : SmallAt 4 2 3 4 := by decide +kernel
private theorem row4241 : SmallAt 4 2 4 1 := by decide +kernel
private theorem row4242 : SmallAt 4 2 4 2 := by decide +kernel
private theorem row4243 : SmallAt 4 2 4 3 := by decide +kernel
private theorem row4244 : SmallAt 4 2 4 4 := by decide +kernel
private theorem row4311 : SmallAt 4 3 1 1 := by decide +kernel
private theorem row4312 : SmallAt 4 3 1 2 := by decide +kernel
private theorem row4313 : SmallAt 4 3 1 3 := by decide +kernel
private theorem row4314 : SmallAt 4 3 1 4 := by decide +kernel
private theorem row4321 : SmallAt 4 3 2 1 := by decide +kernel
private theorem row4322 : SmallAt 4 3 2 2 := by decide +kernel
private theorem row4323 : SmallAt 4 3 2 3 := by decide +kernel
private theorem row4324 : SmallAt 4 3 2 4 := by decide +kernel
private theorem row4331 : SmallAt 4 3 3 1 := by decide +kernel
private theorem row4332 : SmallAt 4 3 3 2 := by decide +kernel
private theorem row4333 : SmallAt 4 3 3 3 := by decide +kernel
private theorem row4334 : SmallAt 4 3 3 4 := by decide +kernel
private theorem row4341 : SmallAt 4 3 4 1 := by decide +kernel
private theorem row4342 : SmallAt 4 3 4 2 := by decide +kernel
private theorem row4343 : SmallAt 4 3 4 3 := by decide +kernel
private theorem row4344 : SmallAt 4 3 4 4 := by decide +kernel
private theorem row4411 : SmallAt 4 4 1 1 := by decide +kernel
private theorem row4412 : SmallAt 4 4 1 2 := by decide +kernel
private theorem row4413 : SmallAt 4 4 1 3 := by decide +kernel
private theorem row4414 : SmallAt 4 4 1 4 := by decide +kernel
private theorem row4421 : SmallAt 4 4 2 1 := by decide +kernel
private theorem row4422 : SmallAt 4 4 2 2 := by decide +kernel
private theorem row4423 : SmallAt 4 4 2 3 := by decide +kernel
private theorem row4424 : SmallAt 4 4 2 4 := by decide +kernel
private theorem row4431 : SmallAt 4 4 3 1 := by decide +kernel
private theorem row4432 : SmallAt 4 4 3 2 := by decide +kernel
private theorem row4433 : SmallAt 4 4 3 3 := by decide +kernel
private theorem row4434 : SmallAt 4 4 3 4 := by decide +kernel
private theorem row4441 : SmallAt 4 4 4 1 := by decide +kernel
private theorem row4442 : SmallAt 4 4 4 2 := by decide +kernel
private theorem row4443 : SmallAt 4 4 4 3 := by decide +kernel
private theorem row4444 : SmallAt 4 4 4 4 := by decide +kernel

private theorem nonzero (x : Colour) (h : x ≠ 0) : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x
  decide +kernel

set_option maxHeartbeats 7000000 in
theorem small (a b c d e t : Colour) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (ht : t ≠ 1) :
    capacity (book a b c d e t) 5 (List.finRange 5) ≤ 543 := by
  suffices SmallAt a b c d from this e t he ht
  rcases nonzero a ha with rfl|rfl|rfl|rfl <;>
    rcases nonzero b hb with rfl|rfl|rfl|rfl <;>
    rcases nonzero c hc with rfl|rfl|rfl|rfl <;>
    rcases nonzero d hd with rfl|rfl|rfl|rfl
  · exact row1111
  · exact row1112
  · exact row1113
  · exact row1114
  · exact row1121
  · exact row1122
  · exact row1123
  · exact row1124
  · exact row1131
  · exact row1132
  · exact row1133
  · exact row1134
  · exact row1141
  · exact row1142
  · exact row1143
  · exact row1144
  · exact row1211
  · exact row1212
  · exact row1213
  · exact row1214
  · exact row1221
  · exact row1222
  · exact row1223
  · exact row1224
  · exact row1231
  · exact row1232
  · exact row1233
  · exact row1234
  · exact row1241
  · exact row1242
  · exact row1243
  · exact row1244
  · exact row1311
  · exact row1312
  · exact row1313
  · exact row1314
  · exact row1321
  · exact row1322
  · exact row1323
  · exact row1324
  · exact row1331
  · exact row1332
  · exact row1333
  · exact row1334
  · exact row1341
  · exact row1342
  · exact row1343
  · exact row1344
  · exact row1411
  · exact row1412
  · exact row1413
  · exact row1414
  · exact row1421
  · exact row1422
  · exact row1423
  · exact row1424
  · exact row1431
  · exact row1432
  · exact row1433
  · exact row1434
  · exact row1441
  · exact row1442
  · exact row1443
  · exact row1444
  · exact row2111
  · exact row2112
  · exact row2113
  · exact row2114
  · exact row2121
  · exact row2122
  · exact row2123
  · exact row2124
  · exact row2131
  · exact row2132
  · exact row2133
  · exact row2134
  · exact row2141
  · exact row2142
  · exact row2143
  · exact row2144
  · exact row2211
  · exact row2212
  · exact row2213
  · exact row2214
  · exact row2221
  · exact row2222
  · exact row2223
  · exact row2224
  · exact row2231
  · exact row2232
  · exact row2233
  · exact row2234
  · exact row2241
  · exact row2242
  · exact row2243
  · exact row2244
  · exact row2311
  · exact row2312
  · exact row2313
  · exact row2314
  · exact row2321
  · exact row2322
  · exact row2323
  · exact row2324
  · exact row2331
  · exact row2332
  · exact row2333
  · exact row2334
  · exact row2341
  · exact row2342
  · exact row2343
  · exact row2344
  · exact row2411
  · exact row2412
  · exact row2413
  · exact row2414
  · exact row2421
  · exact row2422
  · exact row2423
  · exact row2424
  · exact row2431
  · exact row2432
  · exact row2433
  · exact row2434
  · exact row2441
  · exact row2442
  · exact row2443
  · exact row2444
  · exact row3111
  · exact row3112
  · exact row3113
  · exact row3114
  · exact row3121
  · exact row3122
  · exact row3123
  · exact row3124
  · exact row3131
  · exact row3132
  · exact row3133
  · exact row3134
  · exact row3141
  · exact row3142
  · exact row3143
  · exact row3144
  · exact row3211
  · exact row3212
  · exact row3213
  · exact row3214
  · exact row3221
  · exact row3222
  · exact row3223
  · exact row3224
  · exact row3231
  · exact row3232
  · exact row3233
  · exact row3234
  · exact row3241
  · exact row3242
  · exact row3243
  · exact row3244
  · exact row3311
  · exact row3312
  · exact row3313
  · exact row3314
  · exact row3321
  · exact row3322
  · exact row3323
  · exact row3324
  · exact row3331
  · exact row3332
  · exact row3333
  · exact row3334
  · exact row3341
  · exact row3342
  · exact row3343
  · exact row3344
  · exact row3411
  · exact row3412
  · exact row3413
  · exact row3414
  · exact row3421
  · exact row3422
  · exact row3423
  · exact row3424
  · exact row3431
  · exact row3432
  · exact row3433
  · exact row3434
  · exact row3441
  · exact row3442
  · exact row3443
  · exact row3444
  · exact row4111
  · exact row4112
  · exact row4113
  · exact row4114
  · exact row4121
  · exact row4122
  · exact row4123
  · exact row4124
  · exact row4131
  · exact row4132
  · exact row4133
  · exact row4134
  · exact row4141
  · exact row4142
  · exact row4143
  · exact row4144
  · exact row4211
  · exact row4212
  · exact row4213
  · exact row4214
  · exact row4221
  · exact row4222
  · exact row4223
  · exact row4224
  · exact row4231
  · exact row4232
  · exact row4233
  · exact row4234
  · exact row4241
  · exact row4242
  · exact row4243
  · exact row4244
  · exact row4311
  · exact row4312
  · exact row4313
  · exact row4314
  · exact row4321
  · exact row4322
  · exact row4323
  · exact row4324
  · exact row4331
  · exact row4332
  · exact row4333
  · exact row4334
  · exact row4341
  · exact row4342
  · exact row4343
  · exact row4344
  · exact row4411
  · exact row4412
  · exact row4413
  · exact row4414
  · exact row4421
  · exact row4422
  · exact row4423
  · exact row4424
  · exact row4431
  · exact row4432
  · exact row4433
  · exact row4434
  · exact row4441
  · exact row4442
  · exact row4443
  · exact row4444

end ClassicalSchur.Coupled.Ten
