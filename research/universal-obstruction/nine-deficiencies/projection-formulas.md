# Five-label projection and certificate inputs

The [ledger](README.md#five-available-labels) counts normalized eleven-site
shapes. Each formula belongs to a single shape and allows all its recorded
gap words. The pilot, first pass and retry use the same [census](five-complete.census).

## Markers on the signed labels

**PROVEN (Lean), conditional on a proper colouring through 546 with
w(546) ∈ {w(182), w(364)} and two nonspecial colours A,B.**
[Signed markers](../../../lean/ClassicalSchur/ProjectionMarkers182.lean)
can be chosen on all nonzero labels. Both signs have the same marker.
A majority forces that colour. Otherwise prefer A or B if either
occurs on any lift of either sign. If neither occurs, choose a
nonspecial colour occurring there. Such a colour exists by the
[two-colour exclusion](../../../lean/ClassicalSchur/ExclusivePalette182.lean).

Among the deficient representatives in 1,…,90, those with markers
outside A,B are exactly the available labels. The marker at 91
does not contribute to this count. `LiftMarker.mem_palette` puts
each marker in every palette valid for its label.

## From a colouring to a formula

**PROVEN, conditional on the four-majority projection, two-good,
diagonal and five-residue rules and census coverage of a compatible
normalized gap word.** Assume exactly nine noncentral deficient labels,
at most three odd and at most five available for A,B. Take C,D to be
the remaining nonspecial colours. The signed classes contain both signs
of their majority labels in 1,…,90 and omit 0 and 91. Suppose that an
eleven-site set X has translates in A and B.

When normalizing X, translate only the sites. Apply the same unit
modulo 182 to the sites, signed classes, markers and palette data.
It preserves parity and the antipode. Changing the sign of a side
can interchange the folded diagonals, so both are tested. This
transports the quotient constraints and requires no permutation
of the original word through 546.

1. Choose the starts of the two translates. They are distinct because
   the classes are disjoint. Exchange A and B to put the first start
   before the second. The C,D names remain free for the separate
   gap-word normalization.
2. All nonzero gaps of X exclude A and B on both signs by the two-good
   rule. In each placement the nonzero sums of two sites also omit
   its colour, including doubles. A translate of X has at most four
   entries in each of C and D. Five entries of one colour would
   exclude three nonspecial colours on every nonzero difference,
   leaving only three colours even after including the special sites.
   This contradicts the five-residue test. The counter counts sites,
   including repeated occurrences of a variable for opposite signs.
3. Select a compatible word. The digits 1 and 2 specify good C and D.
   The digits 4 and 5 specify exceptional gaps with those markers.
   Away from 91 these exceptional gaps are deficient. A zero means
   the gap is absent. Flag just the available deficient representatives
   for the availability counter.
4. Set a colour's exclusion flag when it is absent from every lift
   of both signs. The two-good rule and the excluded gaps of X justify
   all forced flags. If three nonspecial colours are absent, the
   palette lies in the two special colours and the remaining hue.
   If this holds for the same hue on both sides and both diagonals,
   the diagonal rule forces each noncentral diagonal deficient.
5. Set the prefix flags to the true comparisons of prefix counts
   with their thresholds. These values satisfy the upper and lower
   count constraints.

The retry chooses just one start per colour and one word. Its lower
count of nine uses the exact deficiency assumption. Five noncentral
exceptional gaps exhaust availability, so any other deficient label
must have an A or B marker. Three odd exceptional gaps exhaust the
odd budget when all three are noncentral. These two implications
give the guards on the selected word.

## Regeneration

**EMPIRICALLY VERIFIED.** Regeneration matched all 1,231 recorded
formula hashes, including timeouts. There are 48 pilot, 1,173
first-pass and ten retry formulas. Each retry revisits a previous
key with more constraints. The [generator](projection_formulas.py)
reconstructs the projected formulas from public inputs without a
solver. It compares the counts of options, variables and clauses,
then the SHA-256 digest of each DIMACS file.

```sh
uv run --offline --no-project python -I -B projection_formulas.py
```

Use `--sample` for a verified case and a timeout from each group,
as in CI. Use `--key PREFIX` for a single shape and add `--out DIR`
to save its formulas. The prefix must identify one shape. The
[packet checker](README.md#proof-packet-replay) uses the same
formula hashes. These comparisons do not establish completeness
of the census or close the remaining cases.
