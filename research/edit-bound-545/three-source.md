# How many source colours must lose fixed sites?

The [loss-set check](source-losses.md) strengthens the per-colour
threshold below from three to four.

**EMPIRICALLY VERIFIED.** Let w complete any of the
[23 locked patterns](../../lean/ClassicalSchur/LockedData545.lean). Compare
any relabelling of w with a proper six-colouring v of [1,546]. At least
**four distinct source colours each lose at least three fixed sites**.
For a source colour c we count positions i in [1,545] where the pattern
is fixed, the relabelled w has colour c, and v has a different colour.

The [60-edit bound](README.md) counts the total number of changes. This
test controls how they are distributed. Changes at the free sites are
unrestricted. The new site 546 has no prescribed colour. These patterns
need not cover every proper word through 545.

## Reduction

**PROVEN in Lean, conditional on the finite obstruction for each pattern.**
[RobustSources545.lean](../../lean/ClassicalSchur/RobustSources545.lean)
proves the following argument with a general threshold q. The
[statement audit](../../lean/ClassicalSchur/SourceChanges545AxiomAudit.lean)
expands the conclusion for q = 3 and checks the dependencies.
[ReleasedSources545.lean](../../lean/ClassicalSchur/ReleasedSources545.lean)
also gives the direct three-class version with no permitted losses
outside the three chosen colours.

Suppose at most three source colours lose q or more fixed sites. Include
all of them in a set R of exactly three colours. Each colour c outside
R then loses at most q−1 fixed sites.

A blocker for c at x is the set of sites left after removing x from a
triple a + b = d containing x, all of them fixed to c. If v(x) = c,
at least one of those sites must change. A double can leave one site,
as in x + x = d or a + a = x. Thus q disjoint blockers rule out c at x.

Take S to be the sites where this test rules out all three outside
colours. Each such site must take a colour in R. If the triples wholly
inside S forbid a colouring in R, the chosen R is impossible. The
argument also permits additional sites that must all take the same
outside colour, with q blockers disjoint across the family.

## The finite check at q = 3

**EMPIRICALLY VERIFIED.** There are 23 × 20 choices of pattern and R.
In 459 cases the set S alone sufficed. For pattern 3 and R = {0,1,3}
the 130-site set S admits a proper colouring. The checker includes
that colouring as a positive control.

Both S ∪ {9} and S ∪ {125} separately forbid the three colours.
At each added site, colours 2 and 5 have at least three disjoint
blockers each. Thus both sites would have colour 4. The following
four pairs, all pinned to 4, are mutually disjoint.

| Site | First pair | Second pair |
|---|---|---|
| 9 | 52 − 43 | 503 − 494 |
| 125 | 145 − 20 | 526 − 401 |

Each pair would lose a site. Four losses contradict the allowance of two.

[The checker](three_source.py) takes singleton blockers first. For each
remaining pinned i, in decreasing order, it tries the partner |i−x|
when that partner is smaller and both sites are available. It checks
the arithmetic and disjointness of the chosen blockers. A maximum
matching is unnecessary.

The formulas give each site three variables, one for each colour in R.
Every site has a positive clause requiring at least one choice. Each
additive triple inside the set gives a negative clause for each colour.
Doubles have two distinct variables. Any colouring satisfies the clauses
by selecting its colours. Conversely, choosing any true colour at each
site preserves the prohibitions, even if the assignment selected more
than one colour at a site. The endpoint has the same choices as the
other sites, after the outside colours have been ruled out by blockers.

## Reproducing the check

The [receipt](three-source.receipt) lists the pattern and palette,
number of sites, number of clauses, DIMACS SHA-256 and binary LRAT
SHA-256 for each of the 459 + 2 refutations. A suffix `+9` or `+125`
indicates the single added site. The formulas range from 125 to 194 sites.
The proof files total 637,564,869 bytes and are omitted from the checkout.

From the repository root, with Python 3.10 or newer, run

```sh
python3 -I -B research/edit-bound-545/three_source.py
```

This CI check compares the Lean patterns to those generated from the
3,072 products. It rebuilds all 461 formulas, checks their hashes,
and verifies the exceptional model. For each formula it also removes
site 546 and checks a proper completion from a product as a positive
control. It does not run a solver.

For a full replay with CaDiCaL and `cake_lpr` on the path, run

```sh
python3 -I -B research/edit-bound-545/three_source.py --solve
```

This regenerates each proof and requires a successful independent LRAT
check. The recorded traces were produced with CaDiCaL 3.1.0. Different
versions may produce different proofs. To check the exact traces, use
`--replay DIR` with one `<key>.lrat` file per receipt entry. This checks
each proof hash before invoking `cake_lpr`. Both modes passed for all
461 formulas. Lean has no proof of these finite computations.
