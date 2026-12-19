# The central pair and the last seven-grid exclusion

19 December 2026

**PROVEN in Lean, conditional on S(5) ≤ 160.** A proper six-colouring
through 546 cannot have its mixed labels contained in {56,182,231,238}.
Together with the [two earlier exclusions](../lean/ClassicalSchur/SevenIsolatedColumns.lean),
this rules out all three listed supports on the multiples of seven.
The [five-row theorem](../lean/ClassicalSchur/SevenLastExclusion.lean) also
restricts the two remaining singleton rows to representatives with
c(364) = c(546). The [blueprint](live-blueprint.md) still has seven
open inputs. The Schur equality remains open.

## Which words are covered

Take L = c(546). A label r between 1 and 272 is mixed when c(r) differs
from c(546−r). Every site below 546 carrying L is in a mixed pair,
since two L endpoints would give a monochromatic sum with result 546.
The midpoint 273 is excluded by its double.

**PROVEN in Lean, conditional on S(5) ≤ 160.** With four splits,
[the list theorem](../lean/ClassicalSchur/Reflection546NoFive.lean) and
[the endpoint theorem](../lean/ClassicalSchur/Reflection546Force.lean)
give one of 18 supports. Its three low endpoints other than 182 carry L.
The terminal sites are these three, 546 itself, and at most one of
182 and 364. The double 182 + 182 = 364 forces the centre to be mixed.

For each support, test whether adding one central site to the three lows
and 546 creates an ordinary sum in that set. The test includes doubles.
When neither centre site has colour L, a permitted addition recolours
one site to L. Every other colour class can only shrink. The edited
centre remains mixed and the mixed labels stay in the same order.
If a central site already carries L, keep the original word.

| Allowed additions, tested separately | Supports | Raw choices | Retained choices |
|---|---:|---:|---:|
| Only 182 | 2 | 4 | 2 |
| Only 364 | 9 | 18 | 9 |
| Either one | 4 | 12 | 8 |
| Neither one | 3 | 3 | 3 |
| **Total** | **18** | **37** | **22** |

[The Lean census](../lean/ClassicalSchur/CentreNormalization546.lean)
constructs a representative, checks that all 22 entries are distinct
and identifies the three supports retaining the zero marker. Their lows
are a, 182−a and 182+a for a in {26,52,78}. The first two lows sum to
182 and the last two to 364. Neither central site can take L.
The marker zero is ignored on the interval 1 through 546.
None of the candidate counts asserts existence of a proper word.

For each support outside `initial13`, only 364 passes. In particular,
the reduction to 364 concerns a representative. It gives no licence
to infer c(364) = L for the original word. The [Comparator challenge](../lean/comparator/six/SchurSixChallenge.lean)
uses the restricted exclusions in precisely this direction.

## The sevenLast proof

**PROVEN in Lean, conditional on S(5) ≤ 160.** The [two-pullback argument](../lean/ClassicalSchur/SevenLastEndpoints.lean)
first uses the weaker condition that each of two pullbacks can see mixed
labels only at indices 105 and 140 in 1 through 161. The inverse residues
95 and 113 ensure that neither pullback hits zero. A direct kernel check
establishes the condition under containment in the stated four labels.

| Multiplier modulo 546 | Fold at 35 | Fold at 105 | Fold at 140 |
|---:|---:|---:|---:|
| 23 | 259 | 231 | 56 |
| 29 | 77 | 231 | 238 |

At each folded label choose its low colour unless this is L, in which
case choose the reflected colour. The [pullback lemma](../lean/ClassicalSchur/SevenPullback.lean)
gives a monochromatic triple with at least two mixed occurrences.
Neither 105 nor 140 can be doubled inside the interval, and they cannot
both be summands. This forces 35 + 105 = 140 up to order.
The selected colour C at 231 is therefore the colour at 259, 287,
77 and 469, and the selected colour at 56 and 238.

If c(231) = C, the sums 56 + 231 = 287 and 231 + 259 = 490 forbid
both endpoints at 56 from carrying C. Thus c(231) = L and c(315) = C.
The sums 56 + 259 = 315 and 238 + 77 = 315 force the same orientation
at 56 and 238. The sums 77 + 182 = 259 and 287 + 77 = 364 exclude C
at either central site. Also 56 + 182 = 238 excludes L at 182.

The [capacity proof](../lean/ClassicalSchur/SevenLastCapacity.lean)
covers all its colour cases, including a third case where 364 carries C.
That case is redundant with the stronger endpoint argument. Recolouring
364 would allow using only its first case. The implemented
[exclusion](../lean/ClassicalSchur/SevenLastExclusion.lean) calls the
full proof, so it works directly from support containment. It checks
that every site outside 56, 182, 231, 238 and their four reflections
is matched, including the midpoint.

**EMPIRICALLY VERIFIED, conditional on the specified endpoint profiles.**
An independent reconstruction of the [certificate](../research/seven-last-capacity/cert.json)
checked all 90 entries, including 47 divisibility steps and four mark
bounds. The raw totals fall below the required 537 matched sites.
The kernel proof also checks a parity bound.

| Colour at 364 | Five caps before parity | Total |
|---|---|---:|
| L | 100, 72, 120, 120, 120 | 532 |
| Outside L, C and c(182) | 100, 65, 100, 105, 105 | 475 |
| C | 100, 65, 116, 116, 116 | 513 |

The replay included a proper small-colouring control and 20 damaged
inputs. It required all three profiles explicitly. The Lean proof
references each leaf and checks the hypotheses of
[the counting rules](../lean/ClassicalSchur/FreeSetCapacity.lean),
[the mark bound](../lean/ClassicalSchur/FreeSetMarks.lean) and
[the final count](../lean/ClassicalSchur/FreeSetLeaf.lean).
Its validity does not depend on the generator or a Python assertion.

## Four-split replay

**EMPIRICALLY VERIFIED, conditional on S(5) ≤ 160 and the finite
constraints and their coverage.** The internal `reserve-four` run
was reproduced on the full 37 terminal patterns. All 18 supports
were processed. The 1,499 search nodes gave six survivors with no
work limits. A single-support control retained the expected case
(65,182,234,247) with site 364 terminal. This reproduction did not
need the new 22-entry census.

The second run generated the input for each survivor and replayed
the common-colour joins. Every generated record was checked for
the support, terminal side, split colours and multiplicity one.
Both stages reproduced their recorded outputs byte for byte. The
internal C++ sources and run receipts are outside this repository.
The finite exclusions still need Lean certification.

| Support | Terminal centre | After capacity | After common-colour join |
|---|---:|---:|---:|
| (13,130,182,234) | 182 | 12,246 | 0 |
| (26,130,182,195) | 182 | 2,757 | 0 |
| (39,182,208,260) | 182 | 2,737 | 0 |
| (52,182,195,208) | 182 | 74,051 | 0 |
| (65,78,104,182) | 364 | 12,108 | 0 |
| (65,182,234,247) | 364 | 930,535 | 0 |
| **Total** | | **1,034,434** | **0** |

The first five belong to `initial13`. The last is `signature905`.
The other eight initial supports and the support of `otherSignatures`
already fail the first run. The three multiples-of-seven supports also
fail it, independently of their direct Lean exclusions.

The joins disabled the earlier mixed-triangle product filter and
retained the separate capacity products. The separation tests require
an avoidance set whose folded difference graph has at most three
available colours, vertex-disjoint monochromatic triangles and at most
one colour for all such triangles. The [isolated-triangle bound](../lean/ClassicalSchur/IsolatedTriples.lean#L384)
then permits at most 16 vertices. The [elementary recurrence](../lean/ClassicalSchur/Ramsey.lean)
supplies 66 and 327 at four and five colours. The public support
producer no longer needs a separate five-colour Ramsey premise.
This audit did not rerun the older product or no-separation controls.

## Pins on the support (26,182,195,208)

**PROVEN in Lean, conditional on S(5) ≤ 160.** In a pullback with only
one possible mixed label r, two mixed occurrences force the remaining
occurrence to fold to twice r. The zero residue is excluded.
Multiplier 3 sees label 195 at two positions, 65 and 117, so the
argument must allow repeated occurrences of one label. [The three
pullbacks](../lean/ClassicalSchur/OtherSignatureEndpoints.lean)
give c(52) = c(520), c(156) = c(351) and c(130) = c(338).
They also pin the reflected partners. The matched pair at 78 avoids
L and all three high colours by the sums 78 + 338 = 416,
78 + 78 = 156 and 52 + 468 = 520.

**EMPIRICALLY VERIFIED, conditional on the normalized profile and the
finite capacity checks.** An independent replay found 13 endpoint
profiles up to colour renaming. Two have immediate pinned sums.
The other 11 used 232 inequalities, with maximum raw total 532.
A separate checker rejected 14 damaged inputs, including missing
cases. This computation still needs the full Lean certificate.

## Proof audit

The library audit checked the new exclusions, centre census and
five-row implication against the three permitted axioms
`propext`, `Classical.choice` and `Quot.sound`. Neither the endpoint
arguments nor the capacity proof uses the open Ramsey input.
The [blueprint](../lean/ClassicalSchur/BlueprintS6.lean) still uses
the cited proposition for proposed proofs of other rows. The final
equality is **CONJECTURED**.
