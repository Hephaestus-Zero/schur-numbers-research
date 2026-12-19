# A 51-edit obstruction to extending a six-colouring

**PROVEN.** Let w be any proper completion of any of the
[23 locked patterns](../../lean/ClassicalSchur/LockedData545.lean). If v is
a proper six-colouring of [1,546], then v differs from w in **at least
51 of the first 545 positions**, even after any permutation of the colours.
In fact the differences can be counted on the fixed sites alone.
Thus even 50 edits cannot suffice, allowing improper intermediate words.
The bound rises to **52** unless the pattern is the fifth in the list
and the colour assigned to 546 is 3 in that pattern's labelling
(colours numbered 0 through 5). The weaker certificate for this one case
does not show that 51 is attainable.

**PROVEN in Lean.** Among the fixed sites that change, [at least 27
start in the colour at 546, 12 in another colour and 5 in a third](source-profile.md).
If all fixed sites of certain colours keep their colours, no changed
fixed site can take any of those colours. These bounds hold under any
relabelling, even for an improper source completion.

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

**PROVEN.** Fix a partial colouring K on [1,n] and a candidate colour c
for n+1. Form the set P of all pairs of fixed c-sites with sum n+1,
including the midpoint once if applicable. At least |P| fixed c-sites
must change, since distinct pairs are disjoint.

For each pair choose one endpoint x that changes and its destination
colour j ≠ c. In the original fixed j-sites any of the following sets
must lose at least one site of colour j.

- A singleton {u} with 2u = x or u = 2x.
- A pair {u,v} with u+v = x or |u−v| = x.

Keeping all the indicated sites would make an ordinary monochromatic sum
with x. Hence every collection of mutually disjoint such sets across
the chosen destinations forces that many additional changes. They are
all outside the original c-sites.

Choose an unprocessed pair and branch on every endpoint and destination.
In each branch greedily pack disjoint sets as above, excluding every site
used by earlier packs on that path. Charge one change per set and reserve
**all** its sites. Close a branch once the charges plus |P| reach the
desired lower bound. If every branch closes, the bound holds. Any
hypothetical colouring determines at least one path, so adaptive pair
ordering is allowed. A failed attempt gives no upper bound.

Adding independent costs without reserving sites would double count.

The proof at 51 sometimes takes only part of a maximal disjoint family.
An omitted support may share a site with a later one. Reserving fewer
sites now can therefore increase the total number of disjoint supports
available along every continuation of a branch.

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

In [LockedDistance545](../../lean/ClassicalSchur/LockedDistance545.lean),
`Locked545.fixed_distance` gives the uniform bound and
`Locked545.fixed_distance_by_colour` gives the stronger bound in 137
of the 138 cases. Both compare an arbitrary completion with any
proper six-colouring of [1,546] after an arbitrary permutation. The
completion itself need not be proper. The [checker](../../lean/ClassicalSchur/LockedEdit545.lean)
reserves both endpoints of each charged support and checks the additive
relation, fixed colours and disjointness. At a split it considers each
endpoint and every possible colour different from the terminal colour.
The 138 trees are data. The proof uses no assumption about the generator.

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
root. The emitter regenerates the 23 Lean certificate files.

```sh
d=research/edit-bound-545
out=$(mktemp -d)
uv run --offline --no-project --no-cache python -B "$d/scan.py" > "$out"/cores
c++ -O3 -std=c++17 "$d/generate.cpp" -o "$out"/generate
"$out"/generate < "$out"/cores > "$out"/certs.json
uv run --offline --no-project --no-cache python -B "$d/emit.py" < "$out"/certs.json
uv run --offline --no-project --no-cache python -B "$d/hints.py"
c++ -O3 -std=c++17 "$d/bound.cpp" -o "$out"/bound
"$out"/bound 50 < "$out"/cores | diff -u "$d/bound.out" -
c++ -O3 -std=c++17 -march=native "$d/covers.cpp" -o "$out"/covers
"$out"/covers < research/independent-site-family/packing3072/products.txt | diff -u "$d/covers.out" -
uv run --offline --no-project --no-cache python -B "$d/scan.py" --public | diff -u "$d/public-scan.out" -
```
