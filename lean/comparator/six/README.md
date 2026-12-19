# Comparator checks for S(6)

**CONJECTURED.** The sixth Schur number is 545. The [challenge](SchurSixChallenge.lean)
states the equality with no assumptions. Its [definitions](SchurSixSpec.lean)
import only Mathlib. The [solution](SchurSixSolution.lean) proves the
Comparator declaration `SchurSixClaims.schurNumber_six` by applying
[`ClassicalSchur.schurNumber_six`](../../ClassicalSchur/BlueprintS6.lean)
directly. The separate namespace keeps the challenge's placeholders
out of the project's proof graph.

**PROVEN (Lean).** [The numerical lower bound](../../ClassicalSchur/SixClosure.lean)
is 545 ≤ S(6). For any k and n, S(k) ≤ n rules out a proper
k-colouring through n + 1. Conversely, ruling out that interval
gives the numerical upper bound by restriction. This identifies
`NoFive` with S(5) ≤ 160 and leaves the five-colour input open.

**PROVEN (Lean), conditional on the two bounds and two exclusions
below.** [`schurNumber_six_of_obligations`](../../ClassicalSchur/SixClosure.lean)
assembles the upper and lower bounds. The unconditional theorem applies
this implication to the four open inputs and the five proved listed four-split rows.

| Input | Scope |
|---|---|
| `noFive` | No proper five-colouring through 161 |
| `ramseyFour60` | R₄(3) ≤ 60, retained for compatibility with the two remaining open row signatures |
| `no_exactlyFive`, `no_sixTo272` | The last two split-count rows, with 182 among the splits |

The other seven rows are proved in Lean under `NoFive` alone. The [closure matrix](../../../research/obstruction-closure-matrix/README.md)
distinguishes formalized implications from empirical exclusions.

**PROVEN in Lean, conditional on S(5) ≤ 160.**
[`BlueprintS6.five_le_mixedLabels_of_noFive`](../../ClassicalSchur/FourSplitClosure.lean)
proves that every proper six-colouring through 546 has at least five split
pairs without any Ramsey premise, combining `SevenIsolatedColumns`,
`SevenLastExclusion`, `Initial13Exclusion`, `Signature905Exclusion` and
`OtherSignaturesExclusion`.

**PROVEN in Lean, conditional on S(5) ≤ 160 and two row exclusions.**
[`schurNumber_six_of_two_rows`](../../ClassicalSchur/FourSplitClosure.lean)
uses no Ramsey premise and reduces S(6) = 545 to S(5) ≤ 160 together with
`exactlyFive` and `sixTo272` alone.

**PROVEN in Lean, conditional on S(5) ≤ 160 and five row exclusions.**
[`schurNumber_six_of_five_rows`](../../ClassicalSchur/SevenLastExclusion.lean)
uses no Ramsey premise. The `sevenLast` support is excluded by two
pullbacks and a capacity certificate. For `signature905` and
`otherSignatures` the theorem only requires exclusions when site 364
has the colour of 546. [Recolouring](../../ClassicalSchur/CentreNormalization546.lean)
produces such a representative without changing the mixed labels.
The remaining inputs are `initial13`, `exactlyFive` and `sixTo272`.

**PROVEN (Lean), conditional on S(5) ≤ 160 and six row exclusions.**
[`schurNumber_six_of_rows_noFive`](../../ClassicalSchur/SevenIsolatedColumns.lean)
takes the six exclusions directly. The five-colour bound rules out the
two `sevenPair` supports using 336 marked sites and the 331-site bound
for isolated monochromatic triangles. This implication requires no
Ramsey bound. The six-row interface retains a `sevenLast` argument
for callers that supply the complete set of six exclusions.

**PROVEN (Lean), conditional on S(5) ≤ 160 and seven row exclusions.**
[`schurNumber_six_of_seven_rows`](../../ClassicalSchur/SixClosure.lean)
takes the six exclusions above and one for `sevenPair`, with the same
forced low endpoints as the other listed groups. The five-colour bound
alone rules out at most three splits and four splits outside the 18
listed supports. This implication has no Ramsey hypothesis.

**PROVEN (Lean), conditional on S(5) ≤ 160, R₄(3) ≤ 62 and the same
six specialized exclusions.** [`schurNumber_six_of_rows`](../../ClassicalSchur/SixClosure.lean)
uses the Ramsey bound at 62 to exclude `sevenPair`. The blueprint still
derives R₅(3) ≤ 307 for the open row arguments and uses R₄(3) ≤ 60 for
`signature905` and `otherSignatures`.

## Running the checks

Use Lean from [`lean-toolchain`](../../lean-toolchain) on Linux with
Bubblewrap available to an unprivileged user. Start with a fresh checkout.
From `lean/`, run the two configurations separately.

```sh
lake exe cache get
lake comparator --config comparator/six/closure.json
lake comparator --config comparator/six/config.json
```

* [`closure.json`](closure.json) requires twelve successes. It checks
  the unique row for every word through 546, the proper 545-colouring,
  the five-split lower bound under `NoFive`, 545 ≤ S(6), the five-colour
  premise in both directions, and seven conditional equalities. It checks
  the two-, five-, six- and seven-row theorems without a Ramsey premise. At the Ramsey threshold 62 it checks
  both `NoFive` and S(5) ≤ 160 as inputs. At 60 it checks the
  blueprint implication. The solution compares the independently
  declared rows with the rows in the public proof.
* [`config.json`](config.json) requires the unconditional equality.
  While its proof depends on `sorryAx`, expect a rejection. Both
  configurations permit only `propext`, `Quot.sound` and `Classical.choice`.

The [workflow](../../../.github/workflows/six-comparator.yml) runs both
checks on Lean or workflow changes. For the equality, the [report gate](check_report.py)
accepts a successful sandboxed kernel replay or reports the proof as
**open** if Lake matched the statement and rejected precisely `sorryAx`
before replay. The latter outcome is a Comparator rejection. A green
progress check alone does not prove S(6) = 545. A build error, a different
rejection, a missing sandbox, or a changed target list fails CI.
Manual dispatch defaults to `require_closed`, which also fails on the
open outcome.

The separate [Lean workflow](../../../.github/workflows/lean.yml) builds
[the proof library](../../SchurProofLibrary.lean) and runs
[`Audit.lean`](Audit.lean) in its own checkout. The audit checks the
axioms of every declaration in each proof module, including private
lemmas and generated declarations. It also checks the import list against
the Lean sources in the Git checkout, including new files that Git
doesn't ignore. When adding a standalone proof, include it in the
library's imports. Both challenges stay outside the proof library.

Only the four inputs above may contain placeholders. Only those inputs,
`remainingRows`, `no_proper546` and the two unconditional equality
declarations may depend on an open proof. The audit lists the open inputs
reachable from each final theorem, so the list can shrink as proofs land.

To run the audit and report tests, use these commands from `lean/`.

```sh
lake build SchurProofLibrary
lake env lean comparator/six/Audit.lean
uv run --no-project python -B -m unittest discover -s comparator/six -v
```

The [538 comparator](../../comparator.json) has its own challenge and
Palomar workflow. Neither S(6) configuration changes that submission.
