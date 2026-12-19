# Changes forced near the start of a 545-word

**PROVEN in Lean.** Fix any of the [23 patterns](../../lean/ClassicalSchur/LockedData545.lean)
and compare a completion w with any proper six-colouring f of [1,546].
Relabel the target by any permutation σ. Count a change at i only if the
pattern fixes that site and w(i) ≠ σ(f(i)).

| Sites counted | At least this many changes | Lean proof |
|---|---:|---|
| 1–100 | 1 | [`misses_prefix`](../../lean/ClassicalSchur/EarlyPins100.lean) |
| 1–178 | 2 | [`edits2`](../../lean/ClassicalSchur/EarlyPinsPacks545.lean) |
| 1–210 | 3 | [`edits3`](../../lean/ClassicalSchur/EarlyPinsPacks545.lean) |
| 1–255 | 4 | [`edits4`](../../lean/ClassicalSchur/EarlyPinsPacks545.lean) |
| 1–272 | 5 | [`edits5`](../../lean/ClassicalSchur/EarlyPinsPacks545.lean) |
| 1–545 | 60 | [`fixed_distance`](../../lean/ClassicalSchur/LockedDistance545.lean) |

The [joint theorem](../../lean/ClassicalSchur/EarlyPins545.lean)
keeps the same pattern, source and permutation in all six rows.
The intervals are nested. The first five changes can all count toward
the 60. The changed sites may depend on σ. No properness assumption
is needed on w.

For each early bound separately, w need only match the fixed pins up
to the stated cutoff. Every later site is free. In particular, replacing
the last 274 sites of a 546-word cannot avoid five differences from a
proper target if its first 272 entries agree with the tracked source.
For example, keep the first 546 − d entries of w and append
w(d), …, w(1) for 1 ≤ d ≤ 274. The proof uses no assumption on the
appended colours.

No optimality is claimed for the cutoffs. A general proof that S(6) ≤ 545
must also address prefixes outside these 23 patterns.

## Refuting a prefix

**PROVEN in Lean.** The [checker](../../lean/ClassicalSchur/EarlyPinsCheck545.lean)
starts with the known colours. To exclude colour d at x, a certificate
can give another known colour at x or a site p of colour d such that
|p − x| also has colour d. The latter gives a monochromatic sum if x
takes d. When p = 2x the two summands are x itself. All sites in these
sums are positive and at most 546.

Excluding five colours forces the remaining colour. Excluding six
ends the branch. A split first records deductions shared by every
child, then checks all six possible colours at the split site.
A separately checked subtree can be used only when its entire input
mask agrees with the pins at that point. The root test checks every
pattern in order, with no initial choice of colour at 546.

## Counting more than one change

**PROVEN in Lean.** A support is a subset of the fixed sites in a
prefix. If propagation from those pins alone leads to a contradiction
through 546, any proper target must change at least one of them.
If there are m such supports and no site occurs in more than b, then
k changes hit at most k · b supports. So m > (n − 1) · b forces at least
n distinct changes. Lean checks each contradiction and the multiplicity
bound before applying this count.

**EMPIRICALLY VERIFIED.** The [support lists](early_pins.json) have the
following sizes. For example, at 272 each pattern has nine supports.
Four changes hit at most eight of them.

| Cutoff | Patterns with disjoint supports | Patterns with load at most two | Total supports |
|---|---:|---:|---:|
| 178 | 23 × 2 | — | 46 |
| 210 | 15 × 3 | 8 × 5 | 85 |
| 255 | 2 × 4 | 21 × 7 | 155 |
| 272 | — | 23 × 9 | 207 |

## What the older 158-site example checks

**PROVEN in Lean.** [Product 2517](../../lean/ClassicalSchur/Product2517Certificate.lean)
has a separate certificate for its particular 140 pins through 158.
It tests all six choices at 286. The colour-2 branch supplies a common
gap for five colours. This [prevents extension](../../lean/ClassicalSchur/PropagationBridge.lean)
of any proper 545-word on the branch. The other five branches record
conflicts.

**EMPIRICALLY VERIFIED.** Pattern 23 leaves sites 81 and 138 of that pin
list free. Starting with just its fixed sites through 158, propagation
through 546 remains consistent on the branch assigning colour 2 at 286.
A surviving branch establishes no completion. Using only propagation
without a split, the first 171 sites refute 22 patterns and the first
172 refute all 23. The 100-site proof allows a separate decision tree for each pattern.

## Reproduction

Run from the repository root.

```sh
uv run --no-project python -I -B research/edit-bound-545/early_pins.py
uv run --no-project python -I -B research/edit-bound-545/replay_prefix.py research/edit-bound-545/early_pins.json
```

[The generator](early_pins.py) starts from the public patterns and the
lists of pivot sites and supports. It reconstructs the inferences and
compares both generated Lean modules byte for byte. Pass
`--output-dir DIR` to write fresh copies. The [independent replay](replay_prefix.py)
enumerates ordinary sums and doubles and uses a queue of forced colours.
It checks the controls above and verifies that a proper 545-site completion
of each pattern survives each unbranched prefix and support test.

**EMPIRICALLY VERIFIED.** The 100-site trees use 3,928 pivots.
The queue visits 6,658 contradictory leaves after skipping blocked
colours. Lean also checks those blocked choices, for 19,663 leaves.
Both methods check all 493 supports at the four longer cutoffs.

See the [audit](../../docs/skeptic-Early-pins-2026-12-19.md) for the scope,
counterchecks and dependency review.
