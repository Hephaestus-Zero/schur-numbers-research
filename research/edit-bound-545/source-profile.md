# Which colours must lose fixed sites?

**PROVEN in Lean.** Let w complete one of the [23 locked
patterns](../../lean/ClassicalSchur/LockedData545.lean). Relabel w by any
permutation π. Compare π ∘ w with a proper six-colouring v of [1,546].
A **loss** of colour d is a fixed site i of the pattern where π(w(i)) = d
and v(i) ≠ d. Write c = v(546).

| Source colour | Minimum number of losses |
|---|---:|
| c | 27 |
| Some d different from c | 12 |
| Some e different from both c and d | 5 |

These are three distinct groups of changes within the [total of at least
60](README.md). The three entries account for at least 44 of those
changes. The argument permits any assignment at the free positions of w,
including an improper completion.

In [SourceProfile545.lean](../../lean/ClassicalSchur/SourceProfile545.lean),
`source_loss_profile` gives the three bounds for a specified pattern.
`InPatterns.source_loss_profile` chooses a single witnessing pattern before
v and π are chosen and proves both the total and the three bounds.
This applies in particular to [proper unit images](unit-images.md) using
the fixed sites of the destination pattern.

## Freezing some colours

**PROVEN in Lean.** Choose a set R of colours allowed to change. Suppose
that every fixed site with source colour outside R keeps its colour.
Then c belongs to R, and every fixed site with source colour in R also
ends in R. At least 60 fixed sites change from one colour in R to another.
The three colours in the table belong to R, so R must contain at least
three colours.

To see why a changed pin cannot take a frozen colour, try assigning it
that colour. The [locking check](../../lean/ClassicalSchur/FrozenPins545.lean)
supplies a sum involving the pin and fixed sites of the proposed colour.
The sum may use the pin twice. Properness forces at least one of those
other sites to change. That contradicts the freezing assumption.
See `cores_locked`, `fixed_adoption_forces_source_loss`,
`frozen_complement` and `frozen_loss_profile`.

For example, if four source colours are released and two are frozen,
a new occurrence of a frozen colour among sites 1 through 545 can only
be at a free site. Counting the possible assignments of frozen colours at
free sites gives no upper bound on the number of changes within R.
When **all** old sites of frozen colours stay unchanged, the
[transfer reduction](release.md) applies to a proper source.

## Why the three bounds hold

**PROVEN in Lean.** For the terminal colour c, each pair of fixed sites
of that colour with sum 546 must lose at least one member. The double
273 + 273 counts once. The check in `terminal_source_loses_twenty_seven`
finds 27 disjoint charges for every pattern and terminal colour.

For the second colour suppose each colour other than c loses at most
11 fixed sites. A branch of the proof records the colours of selected
sites. For each proposed assignment of a site to d ≠ c, there are two
ways to obtain an immediate contradiction.

* Three sites known to have colour d already form a Schur sum.
* There are twelve disjoint sets of fixed sites of source colour d, each
  forced to lose a member. For each set the checker verifies a sum using
  one or two known sites of colour d and the charged pins. Two known
  sites can force a single pin to change. A doubled pin also costs one
  loss. Known sites may be reused across sums, while the charged sets
  are pairwise disjoint.

Where neither immediate check suffices, the certificate branches on
whether the proposed assignment holds. Once all five alternatives are
excluded, the site has colour c. Forcing a whole sum into c closes the
branch. This verifies each of the six choices of c for every pattern.

Finally, [at least three colours lose five pins each](pair-losses.md).
At most two of these colours can be c and d, so one more colour loses
at least five pins.

## Reproduction and scope

The [hints](terminal_cuts.json) are in pattern order, then colour order
0 through 5. Each node `[a,b,children]` asks to force a, b and a+b into
the terminal colour. A child `[x,d,tree]` continues under the assumption
v(x) = d. The [generator](terminal_losses.py) reconstructs the charges.
To check the generated file from the repository root, run

```sh
uv run --no-project python -I -B research/edit-bound-545/terminal_losses.py
```

Use `--write` to regenerate it. The [Lean certificate](../../lean/ClassicalSchur/TerminalCert545.lean)
contains 138 cases with 554 additive triples. Lean checks the
[charges](../../lean/ClassicalSchur/PairTrace545.lean), both branches of
each [decision](../../lean/ClassicalSchur/PairLosses545.lean) and
[coverage of all terminal colours](../../lean/ClassicalSchur/TerminalLosses545.lean).
The [axiom audit](../../lean/ClassicalSchur/SourceChanges545AxiomAudit.lean)
also checks rejection of invalid sums, missing targets and repeated charges.

The [four-colour loss test](source-losses.md) has a separate finite
premise. The bounds here leave open whether any proper word of length
545 lies outside all 23 patterns. They do not exclude an entire
[split row](../obstruction-closure-matrix/README.md).
