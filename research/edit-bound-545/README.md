# At least 60 fixed-site changes are needed to reach 546

**PROVEN in Lean.** Let w agree with the fixed sites of one of the
[23 patterns](../../lean/ClassicalSchur/LockedData545.lean). For any proper
six-colouring v of [1,546] and any colour permutation σ, **at least 60
fixed sites** i satisfy w(i) ≠ σ(v(i)). This holds for every assignment to
the free sites, including improper assignments.

**PROVEN in Lean.** [Changes must start early](prefix.md). At least
1, 2, 3, 4 and 5 fixed sites change by positions 100, 178, 210, 255
and 272 respectively. Each prefix bound uses just the pins up to that
position. These counts overlap with the 60.

The bound covers all 23 × 6 choices of pattern and terminal colour,
including pattern 5 with terminal colour 3. Whether 60 is attainable
remains open. This argument does not show that every proper 545-word
belongs to one of the 23 families.

**PROVEN in Lean.** Among the fixed sites that change, [at least 27
start in the colour at 546, 12 in another colour and 5 in a third](source-profile.md).
If all fixed sites of certain colours keep their colours, no changed
fixed site can take any of those colours. These bounds hold under any
relabelling, even for an improper source completion.

For a proper word, [releasing four colours](release.md) freezes every old
site outside the palette. The reduction there identifies which transfers
into frozen colours have to be tested.

**EMPIRICALLY VERIFIED.** Under any relabelling, at least four original
colours each lose at least four fixed sites. The [loss-set check](source-losses.md)
strengthens the [three-loss bound](three-source.md). The deduction
in Lean takes the finite tests as a premise.

The patterns come from the [3,072 products](../independent-site-family/packing3072/products.txt).
Begin with the sites restricted to one colour. Repeatedly remove every site
that can change colour without creating a monochromatic sum among the
remaining fixed sites. Order the colours by first remaining occurrence
and keep each distinct pattern once, in order of first appearance.
The [scan](scan.py) produces 23 patterns. This does not classify all
proper 545-words.

**PROVEN (Lean).** Every [proper unit image](unit-images.md) of a
completion also belongs to a tracked pattern up to renaming. The edit
bound then counts fixed sites of the destination pattern. All five
nine-pair tests carry over even when neither word is proper.

## Charging several forced recolourings

**PROVEN.** Fix a pattern and a proper target. Start by recording the
colour of 546. A branch keeps a list of known target colours, newest first.
A **support** is a set of one or two fixed sites on which at least one
colour must change. There are three ways to justify one.

* **One known site.** Suppose t has target colour j. Two fixed j-sites
  u and v cannot both keep j if u + v = t or |u − v| = t. This includes
  u = v when 2u = t. A fixed j-site at 2t must also change.
* **Two known sites.** If t and s both have target colour j, a fixed
  j-site at t + s or |t − s| must change whenever that site lies in [1,545].
* **A known change.** If the target colour of a fixed site is already
  known and differs from its original colour, use that site alone.

Charging a support counts one change and reserves **every site** in it.
Reserved sites cannot receive another charge on that path. To acquire new
information, split on a support of the first kind. At least one endpoint
leaves j. Try each endpoint and each of its five possible new colours,
prepending that choice to the known colours. For a singleton only one
endpoint is needed. A split makes no charge, so it may use reserved sites.

For example, a terminal colour j forces a change in every complementary
pair of fixed j-sites. If the branch assigns x in such a pair colour k,
it can now use x to find further supports among the fixed k-sites. It
can keep using any earlier known site as well. Every proper target follows
at least one branch. Sixty charges along every path therefore give sixty
distinct changed sites.

**EMPIRICALLY VERIFIED.** An [independent replay](replay_edits.py)
counts 21,832 two-site splits and 287 single-site splits in the 138
trees. All 197,774 paths carry exactly 60 charges, counting the shared
subtree of a single-site split once. The [generator](emit.py) searches
for disjoint supports and moves a charge above a split when every child
can retain enough disjoint supports. The order and quality of these choices
affect the size of the certificate. Only the proof checks justify the bound.

**EMPIRICALLY VERIFIED.** The earlier [checker](bound.cpp) closes all 23 × 6
cases at 50. It tries a pair maximising the minimum immediate charge and
can retry with a different first pair. The [receipt](bound.out) lists
the pattern number followed by six entries in colour order 0–5.
A plus indicates success, followed by |P| and the number of recursive calls
across attempts. Since all six terminal colours pass, the argument applies
after any relabelling. No external Ramsey or Schur upper bound is used.

## A parity constraint independent of the patterns

**PROVEN.** In any proper colouring w of [1,545], suppose a,b,d have
one colour and w(a) = w(546−a). If a+b ≡ d modulo 273, then a+b+d is odd.
Neither b nor d needs to be matched to its reflection.

*Proof.* Otherwise a+b−d is even and divisible by 273, so it is a multiple
of 546. The range −543 through 1089 leaves just 0 and 546. The former
gives a+b=d and the latter (546−a)+d=b. Both violate properness. ∎

For a fixed colour, project its matched sites modulo 273. If a residue
has both lifts matched in that colour, it cannot occur anywhere in an
additive triple of the projected matched set. Indeed, with all other
occurrences fixed, switching the lift of just that occurrence reverses
the parity. Occurrences can be chosen independently even for repeated
residues. On the remaining triples, the lift parities therefore satisfy
linear equations over the two-element field, with right-hand side 1.

**PROVEN.** Let S be the projection of the *entire* colour class,
including sites with unmatched reflections. If a has two matched lifts
in that colour, then S and S+a are disjoint. In particular,

**2|S| + gcd(273,a) ≤ 273.**

Indeed, if b and b+a belong to S, choose any two sites representing them.
Applying parity with each lift of a gives opposite answers for the same
two sites. Now translation by a partitions the residues into gcd(273,a)
cycles, each of odd length m. Consecutive vertices cannot both be in S,
so each cycle contains at most (m−1)/2 members of S. Summing gives the
bound. For example, a multiple of 13 permits at most 130 residues.
See [MatchedSupport545](../../lean/ClassicalSchur/MatchedSupport545.lean).

## Fixed tests with nine complementary pairs

**EMPIRICALLY VERIFIED.** Write x for the pair (x,546−x). A fixed set
passes if every colour occurs on both endpoints of some pair in the set.
Two such tests are

- 13, 39, 65, 117, 143, 169, 195, 221, 247
- 39, 42, 84, 117, 126, 168, 195, 210, 252.

For the other three, take the six indices 13, 65, 143, 169, 221, 247 and adjoin any of

- 26, 39, 208
- 52, 130, 195
- 104, 117, 260.

All five sets pass on fixed sites of every pattern, as checked by
[scan.py](scan.py). They also exhaust the possibilities for a universal
test of this size. Whether any passes on every proper 545-word is open.

[The enumeration](covers.cpp) takes 24 particular members of the
[products](../independent-site-family/packing3072/products.txt), choosing unequal
endpoints where possible. It checks every ordinary sum in each word
before forming 144 requirements, one per word and colour. Each pair
covers at most one requirement per word. With k choices left, a word
missing k colours requires every remaining choice to cover a missing
colour there. With u requirements left in total, each choice must cover
at least u−24(k−1) of them. The search branches on the first selected
pair covering a chosen outstanding requirement, excluding earlier
alternatives in subsequent branches. This partitions the possibilities.
The [output](covers.out) has no smaller cover and five of size nine.
Every universal test must work on these particular proper words.

**PROVEN.** At least seven pairs are necessary, independently of the
exhaustive search. Select a pair covering colour 0 in the ninth witness
(in the enumeration order). For every such choice, at least one other
witness has unequal colours at its endpoints. All six colours in that
witness still need distinct pairs. The finite check and counting
argument are in [CoverLower545](../../lean/ClassicalSchur/CoverLower545.lean).

**PROVEN (Lean).** Every finite universal test needs at least **eight**
distinct complementary-pair representatives. The theorem
[`eight_le_universal`](../../lean/ClassicalSchur/CoverEight545.lean#L738)
accepts arbitrary finite sets of sites. It
[folds a universal set into the interval 1 through 273](../../lean/ClassicalSchur/CoverLower545.lean#L95)
without increasing its size. The midpoint counts once.

Suppose a test has at most seven folded representatives. In any witness,
three distinct selected indices must together cover at least two
colours. Otherwise five other colours require five further indices,
giving at least eight in total.

This rule also excludes pairs of indices. If some required row has
every possible third choice forbidden by the rule, the two indices
cannot both be selected. Repeat this inference, also excluding a third
choice when it would form a previously excluded pair with either index.
The [Lean proof](../../lean/ClassicalSchur/CoverEight545.lean) checks
three levels of this inference using [generated hints](hints.py).
For each way to hit the first row of the ninth witness, it identifies
another required row whose every choice forms an excluded pair with
the first choice. Indices need only be distinct when applying the
three-index rule.

## Lean statements and scope

[LockedDistance545](../../lean/ClassicalSchur/LockedDistance545.lean)
gives the uniform theorem `Locked545.fixed_distance` and its indexed form
`Locked545.fixed_distance_by_colour`. In the
[checker](../../lean/ClassicalSchur/LockedEdit545.lean), `recheck_sound`
counts the differences still available outside the reserved sites.
Every charge strictly reduces that count. At a split the proof selects
a branch compatible with the actual target.

Each generated module covers six possible terminal colours for one pattern.
See [the first of 23 modules](../../lean/ClassicalSchur/LockedCert545_00.lean). The generator divides larger
trees into subtrees to limit kernel memory. Each cut carries a Lean proof
of `Continuation` for the exact packed pattern, list of known colours,
reserved-site mask and remaining number of changes. The checker verifies
all four parameters before using a cut. Each subtree and each root is
checked by `decide +kernel`. No search heuristic is a proof premise.

[MatchedParity545](../../lean/ClassicalSchur/MatchedParity545.lean)
proves `matchedParity545` and `matchedUniqueLifts545` for any number of
colours. Only the first summand needs a matching reflection for parity.

[LockedCovers545](../../lean/ClassicalSchur/LockedCovers545.lean)
proves `Locked545.covers` for the five tests on all 23 patterns.
[CoverWords545](../../lean/ClassicalSchur/CoverWords545.lean)
reduces universality to 144 necessary conditions using 24 explicit words.
The classification in
[NineCover545Universal](../../lean/ClassicalSchur/NineCover545Universal.lean)
has an explicit hypothesis `NineCover545.EnumerationOK`. Lean proves the
search sound. The exhaustive computation remains external. None of the
other results needs this hypothesis. Membership of the archived words
in the 23 patterns is also checked externally.

## Reproduction

**EMPIRICALLY VERIFIED.** The [public scan](public-scan.out) finds that all
149,175 distinct canonical words in the two public lists match one of
the 23 patterns up to relabelling. Lean proves the bound for every
completion independently of this check. Run the following at the repository
root. The emitter reads the public Lean pins. With `--check` it compares
all 23 generated files byte for byte. Omit that flag to regenerate them.
The historical [C++ search](generate.cpp) produced the former 51 and 52
bounds.

```sh
d=research/edit-bound-545
mkdir -p scratch
out=$(mktemp -d scratch/edits.XXXXXX)
uv run --offline --no-project --no-cache python -B "$d/scan.py" > "$out"/cores
uv run --offline --no-project --no-cache python -B "$d/emit.py" --check --raw-dir "$out"/trees
uv run --offline --no-project --no-cache python -B "$d/replay_edits.py" "$out"/trees
uv run --offline --no-project --no-cache python -B "$d/hints.py"
c++ -O3 -std=c++17 "$d/bound.cpp" -o "$out"/bound
"$out"/bound 50 < "$out"/cores | diff -u "$d/bound.out" -
c++ -O3 -std=c++17 -march=native "$d/covers.cpp" -o "$out"/covers
"$out"/covers < research/independent-site-family/packing3072/products.txt | diff -u "$d/covers.out" -
uv run --offline --no-project --no-cache python -B "$d/scan.py" --public | diff -u "$d/public-scan.out" -
```
