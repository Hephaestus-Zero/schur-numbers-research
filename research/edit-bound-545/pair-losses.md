# Five changes in each of three source colours

**PROVEN in Lean.** Fix a completion w of one of the [23 locked
patterns](../../lean/ClassicalSchur/LockedData545.lean). Relabel w by any
colour permutation. Every proper six-colouring v of [1,546] differs from
the relabelled w on **at least five fixed sites in each of at least three
distinct source colours**. A site counts for its colour in the relabelled
w. The assignments at free sites are unrestricted, and w may be improper.

[The two theorems](../../lean/ClassicalSchur/PairBound545.lean) cover a
specified pattern and a word that belongs to any tracked pattern up to
relabelling. In the second theorem one choice of pattern works for every
comparison. This includes [proper unit images](unit-images.md), counting
pins of the destination pattern.

The [51-edit bound](README.md) measures total changes. Combining the
three-colour theorem with the checks at 546 gives [losses of at least
27, 12 and 5 in distinct colours](source-profile.md). The [four-colour test](source-losses.md)
asks for four losses in each of four colours and uses a different finite
premise. Its ceiling of four applies to that premise. Coverage of arbitrary
proper 545-prefixes remains open.

## Why a pair of colours suffices

Suppose at most two source colours lose five or more fixed sites. Include
them in a pair, adding arbitrary colours if necessary. Undo the source
permutation on the pair labels. Each of the four outside colours can now
lose at most four pins.

Suppose a site x has outside colour d in the comparison, using the
relabelled names. If two original d-pins u and t satisfy u + t = x or
|u − t| = x, at least one of them must change. The same holds for a
single d-pin u if 2u = x or u = 2x. These are ordinary Schur triples,
including doubles.

Five disjoint sets of such pins exclude colour d at x. On a branch
where other sites already have colour d, the five sets may come from
any of those sites together with x. Disjointness counts a changed pin
at most once across the whole group.

The [case checker](../../lean/ClassicalSchur/PairLosses545.lean)
branches on whether a specified site has an outside colour. Both
answers must lead to a contradiction. Once every outside colour is
excluded at a site, the site may be used in a two-colour argument.

The [trace checker](../../lean/ClassicalSchur/PairTrace545.lean)
requires 546 itself to be confined to the pair. Call its colour A and
the other B. If two sites in an additive triple have the same colour,
the third must have the other colour whenever it is confined to the
pair. Where propagation alone does not settle a site, the trace can
split into two branches and must close both. No condition on the
colour at 546 is imposed ahead of time.

## Coverage and reproduction

The [kernel checks](../../lean/ClassicalSchur/PairCert545.lean) cover
15 unordered pairs per pattern, 345 cases in all. Of these, 313 use
individual site exclusions alone. The remaining 32 use 54 outside-colour
splits in total. The [hints](pair_cuts.json) describe only these splits.
A key gives the one-based pattern number and two zero-based colours.
A node `[x,d,yes,no]` branches on colour d at x. A zero leaf asks the
generator to find a two-colour contradiction.

From the repository root, regenerate in memory and compare to the
checked-in file with

```sh
uv run --no-project python -I -B research/edit-bound-545/pair_losses.py
```

Add `--write` to replace the generated Lean file. The [generator](pair_losses.py)
reuses the [public pattern and support checks](three_source.py). The
[axiom audit](../../lean/ClassicalSchur/SourceChanges545AxiomAudit.lean)
also tests truncated traces, missing sites, a wrong pin colour and a
repeated charge.
