# Lean status of the strengthened split bounds

The Lean modules below are in `lean/ClassicalSchur/`. They use the project
definition of properness, including equal summands, and count mixed
complementary pairs with labels 1 through 272. The midpoint 273 is an edge
label of the cyclic projection but is never a mixed pair.

**PROVEN.** `TwoException.no_two` excludes a symmetric five-colour cyclic
graph on ℤ/546 with exceptional unsigned differences `{182,d}`, for
1 ≤ d ≤ 272 and d ≠ 182, when every monochromatic triangle has at least two
exceptional edge occurrences. The proof requires no external Schur or Ramsey
bound. `TwoExceptionBridge.three_le_mixedLabels` uses this result to prove
that a proper six-colouring through 546 has at least three mixed pairs. The
bridge forces 182 into the support, pads a smaller support, and proves the
projection's triangle condition. `three_le_word` supplies the finite-word
form. An independent source audit checked the scope and the normalized-pair
reduction; a fresh consumer and axiom checks were also run.

**PROVEN.** `GreedyEndpoint.mixed_of_greedy_orbit` formalizes the endpoint
lemma, including the midpoint and repeated-summand cases. Its 546-site
corollaries show that the specified monochromatic folded orbit forces four
mixed pairs, and that the midpoint orbit is impossible.

**PROVEN, conditional on one of the explicit `ThreeSplit.GraphExclusions`,
`ThreeSplit.OrientedGraphExclusions`, or `ThreeSplit.ResidualExclusions`
premises.** The corresponding `four_le_of_*` theorems yield four mixed pairs.
`ThreeSplit.candidates_complete` and `ThreeSplit.coverage` prove
the unquotiented core enumeration is complete for an actual proper word;
the certificate modules also check the supplied 88 endpoint witnesses and
their unit transports. Neither graph-exclusion premise has been proved in
Lean. The earlier external graph-program results and row counts are not
kernel-checked certificates of those premises. The residual premise additionally
uses the unconditional two-exception graph theorem to discard candidates that
could be covered by just two exceptional labels.

**EMPIRICALLY VERIFIED.** Replaying the orientation and two-exception filters
on the 36,585 original supports leaves 39,585 candidate core orbits, down
from 42,998; none of the 88 endpoint witnesses remain. The replay script is
[`lean-cert/oriented.py`](lean-cert/oriented.py). These counts are external
computations rather than Lean proofs of the remaining graph exclusions.

**PROVEN, conditional on S(5) ≤ 161.** `Multiplier162.passes_test` proves
the 162-site multiplier test for every eligible endpoint choice and every
multiplier of order above 161; `NoFive162` has been related in both directions
to the project statement `schurNumber 5 ≤ 161`. The `Threshold162*` modules
prove the 162-site selection and terminal-filter reductions, including a
padded ordered support and the new boundary hit when a 161-site test fails.

**PROVEN, conditional on S(5) ≤ 161, `Old161GraphCertificate`, and
`New162GraphCertificate`.**
[`Threshold162.six_le_mixedLabels_of_schurNumber`](../../lean/ClassicalSchur/Threshold162Closure.lean#L168)
derives at least six mixed pairs in a proper word through 546 from the
numerical Schur bound and both graph certificates. The graph certificate
premises remain open. The remaining work includes exhaustive exact-type
coverage, reduction to the 504 partitions, and checked exclusions for both
the original 161-site calculation and its 162-site extension.

The named module builds and axiom checks use Lean's `propext`,
`Classical.choice`, and `Quot.sound` only, where axioms are needed; no new
axioms or `sorry` are introduced by these modules. The source of the two-split
argument and the status of the external calculations are documented in
[`two.md`](two.md), [`README.md`](README.md), and [`threshold.md`](threshold.md).
