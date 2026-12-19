# Four changes in each of four source colours

**EMPIRICALLY VERIFIED.** Fix one of the
[23 locked patterns](../../lean/ClassicalSchur/LockedData545.lean).
Compare a completion w, after any permutation of its colours, with any
proper six-colouring v of [1,546]. At least four distinct source colours
must each lose at least four fixed sites. A loss for c is a fixed site
i ≤ 545 where the relabelled w has colour c and v has a different colour.
The comparison allows arbitrary assignments at the free sites and at 546.

This strengthens the [three-loss result](three-source.md) by keeping
track of which pins change. It complements the [total of at least
51 edits](README.md). These patterns need not describe arbitrary
545-prefixes, so no universal obstruction row is removed.

**PROVEN in Lean.** A [separate test of all pairs](pair-losses.md)
gives five losses in each of at least three source colours. The ceiling
below concerns the test for four source colours.

## The loss-set test

**PROVEN in Lean, conditional on the finite loss-set checks.** The
[deduction](../../lean/ClassicalSchur/SourceLosses545.lean) works for
any threshold q. Undo the initial permutation on v. If at most three
source colours have q or more losses, include them all in a three-colour
palette R. For every colour c outside R, let E(c) be its set of lost
fixed sites. Then |E(c)| < q.

A blocker for (x,c) consists of the other sites in an additive triple
containing x, all fixed to c. The triple may have equal summands.
A blocker disjoint from E(c) forbids colour c at x. If each outside
colour has such a blocker, v(x) must belong to R.

`LossObstruction K q` requires that for every R and E satisfying
these size bounds, there is a set S of sites in [1,546] with both
properties below.

* At each site of S every outside colour has a surviving blocker.
* The triples entirely within S forbid every colouring of S in R.

Restriction of v to S then gives a contradiction.
[`four_source_colours_lose_four`](../../lean/ClassicalSchur/SourceLosses545.lean)
uses the premise for all 23 patterns with q = 4. The
[axiom audit](../../lean/ClassicalSchur/SourceChanges545AxiomAudit.lean)
also checks the expanded numerical statement.

## Why the 460 refutations suffice

**EMPIRICALLY VERIFIED.** Each pair of a pattern and a three-colour
palette has a [checked LRAT refutation](source-losses.receipt). The
formulas use one disjoint family of blockers for each site and outside
colour, generated as in the [three-loss check](three-source.md).
Candidates are the sites that start with at least one generated blocker
in every outside colour. They include 546.

The [encoder](three_source.py) uses a loss variable per outside pin.
Separate prefix counters for each outside colour forbid four losses.
A flag for reaching j losses propagates along the prefix. A new loss
forces the first flag and advances each flagged count by one. A loss
after reaching three is forbidden. Exact prefix counts supply a model
of these clauses for every choice of up to three losses per colour.

Every candidate site must choose a palette colour or an outside colour
whose generated blockers are all hit. Each outside choice implies a
lost pin in every one of its supports. Four disjoint supports make that
choice impossible, so the encoder omits it. Negative clauses forbid
each monochromatic triple in a palette colour, including doubles.

To see the direction used, fix any E allowed by the premise. Flag the
corresponding outside pins and assign exact prefix counts. Let S be the
candidates where every outside colour still has a surviving generated
blocker. If S had a proper colouring in R, select just that colour at
each site of S. At each remaining candidate select an outside choice
whose supports are all hit, leaving all its palette variables false.
This satisfies the formula, contradicting the refutation. Thus S
witnesses the required obstruction. No completeness assumption on the
chosen blocker families is needed.

## Where this test stops

**PROVEN in Lean.** A threshold q that satisfies this loss-set premise
for all 23 patterns must have q ≤ 4. For pattern 3 take R = {0,3,5}
and remove the following four pins per outside colour.

| Colour | Lost pins |
|---|---|
| 1 | 66, 73, 480, 492 |
| 2 | 92, 99, 165, 172 |
| 4 | 14, 39, 87, 364 |

[The Lean witness](../../lean/ClassicalSchur/SourceLossCeiling545.lean)
colours every site still blocked in all three outside colours using
only R. This covers every possible S, including choices based on
blockers omitted by the encoder. It refutes the premise at q = 5 and
every higher threshold. The witness is partial. Whether four source
colours must each lose five sites in a proper colouring through 546
remains open.

## Reproduction

Use Python 3.10 or newer from the repository root.

```sh
python3 -I -B research/edit-bound-545/three_source.py --losses
python3 -I -B research/edit-bound-545/three_source.py --losses --solve
```

The first command runs in CI. It checks the locked patterns, all DIMACS
hashes, length-545 positive controls with saturated counters, and the
partial colouring on the 175 sites computed by the independent
four-pin removal test. The second also regenerates and checks every
proof using CaDiCaL and `cake_lpr`.

Each receipt row gives the pattern and palette, candidate count, clause
count, DIMACS SHA-256 and binary LRAT SHA-256. The traces produced with
CaDiCaL 3.1.0 total 1,640,129,461 bytes. They are omitted from the
checkout. To verify those exact traces, replace `--solve` with
`--replay DIR`, with `<key>.lrat` in that directory for each row.
This checks both the recorded proof hash and the LRAT derivation.
The finite checks for q = 4 remain outside Lean.
