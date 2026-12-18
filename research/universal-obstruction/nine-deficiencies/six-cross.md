# Excluding eight good neighbours with at most six available labels

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
the two-good and diagonal rules, the five-residue bound and the
eleven-site edge bound.** Let X be an eleven-site subset of ℤ/182 whose
nonzero differences omit A and B on all lifts of both signs. Suppose
that at most six noncentral deficient labels omit A and B on all
their lifts, with at most three of these labels odd. Every site of X
has at most seven neighbours through noncentral good labels. The
antipodal label 91 is counted as exceptional throughout. Each site
therefore has at least three exceptional neighbours on eleven sites.

This applies to X inside a translated intersection of A and B under
the same availability and parity assumptions. A larger intersection
with a pivot and eight noncentral good neighbours contains an
eleven-site subset retaining that pivot and those neighbours. The
bound leaves open intersections whose sites all have at most seven
noncentral good neighbours. [Projection setup](README.md#setup)

## Finite reduction

With eight good neighbours, the five-residue bound forces four of
each remaining majority colour C and D. Their two four-site blocks
have disjoint internal folded gaps. Within the C block the only
possible internal majority is D, and those good edges form a matching.
The D block has the corresponding property with C. Each block needs
at least two noncentral exceptional labels. An antipodal pair forces
two distinct exceptional gaps to a third site by the diagonal rule.
Without an antipodal pair the matching leaves each vertex at least
two exceptional neighbours, so a single exceptional label would
force the block to contain a whole cycle of its step, of length at
least seven.

The enumeration takes one block up to translations and units and the
other up to translations before trying every relative translation.
With disjoint internal gaps the sixteen signed cross differences are
distinct. At most four cross edges can be good in each hue, so at
least eight are exceptional. Each unused label can account for at
most two of those edges. Testing cross assignments, then appending
the pivot and its two exceptional neighbours, uses the degree limits,
two-good and diagonal rules and the requirement of at least 22
exceptional edges. [Eleven-site edge bound](../../../lean/ClassicalSchur/ElevenProjection182.lean)

| Noncentral exceptional labels used before adding the pivot | Block placements | Passing cross assignments |
|---:|---:|---:|
| 4 | 0 | 0 |
| 5 | 250 | 6 |
| 6 | 24,850 | 1,701 |

The archived [output](six-cross.out) records 172 distinct eleven-site
assignments before the optional seven-label filter. These give 86 site
shapes up to translation and a common unit. Keeping only the folded
gap labels gives 34 signatures up to a common unit and hue exchange.
One signature accounts for six assignments with five noncentral
exceptional labels. The other 33 account for 166 assignments with six.
All 34 signatures enter the lift check. The geometry replay reproduced
the archived output byte for byte.

## Ordinary lift replay

In the four-majority branch, one of 182 and 364 has terminal colour
L and the other has colour e. For each signature one combined formula
considers all 36 units up to sign. For each unit it uses the ordinary
sites at 182, 364 and 546 and all lifts of the transformed gap labels.
Each selected ordinary site has one colour in its palette. The clauses
forbid all ordinary monochromatic sums on the sites and require two
reflected pairs in the specified colour on each good label. The
relaxed formula restores A and B to the palettes of nonspecial sites.

The original audit records 34 checked DRAT refutations. Fresh replay
generated and independently checked a new refutation for each of the
34 original formulas and checked all 34 relaxed SAT models clause by
clause. The [receipt](six-cross.sha256) records the original formula,
proof, relaxed formula and model hashes in signature order. The original
geometric enumerator has SHA-256
`930af7b183515dcb024657167a1e3eed5a1fb350e26fb6fcfcf1a56853a11a96`.

Run the [receipt checker](six-cross.py) from this directory.

```sh
uv run --offline --no-cache --no-project python -I -B six-cross.py
```

The default check validates the archived signature counts, mask orbits
and receipt hashes. `--formulas` additionally rebuilds all 68 formulas
and compares their hashes. `--replay DIRECTORY` also generates fresh
certificates and checks the proofs and control models. It requires
CaDiCaL and DRAT-trim on PATH and writes to a new directory. Fresh
solver output can have different hashes. Replaying the geometric
enumeration requires the original enumerator.
