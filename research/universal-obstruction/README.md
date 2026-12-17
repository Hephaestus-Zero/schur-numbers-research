# A universal obstruction to a six-colour extension

**CONJECTURED.** The sixth Schur number S(6) is 545. A proper
six-colouring of [1, N] assigns one of six colours to each integer and
has no monochromatic solution of a + b = c, including a = b. The upper
bound S(6) ≤ 545 remains open. The [Lean construction](../../lean/ClassicalSchur/Stronger545.lean)
provides proper six-colourings through 545 and hence the lower bound.

A *word* is the list of colours of the consecutive integers. A *partition*
forgets colour names. For a 545-word w, a **complementary pair** for a
colour is a pair a ≤ b of that colour with a + b = 546; the midpoint
pair (273, 273) is allowed. Such a pair prevents assigning that colour to
546 while preserving properness.

## The extension criterion

**PROVEN.** If some colour has no complementary pair, a proper 545-word extends
to a proper 546-word. If it extends, the appended colour has no
complementary pair. Indeed, a complementary pair of
the appended colour creates a monochromatic sum at 546. Conversely, any
new monochromatic sum after appending a colour must have sum 546, so its
summands form a complementary pair of that colour. Restricting a longer
proper word to [1, 546] shows that excluding 546 excludes every greater
length.

Thus the desired upper bound would follow from the following statement.

**CONJECTURED.** In every proper six-colouring of [1, 545], every colour
has a complementary pair.

The conjecture is global: tests on particular colourings or on a family of
colourings do not establish it. Two stronger proposed statements are:

* **CONJECTURED.** Every colour has a complementary pair inside [216, 330].
  Since the two endpoints sum to 546, it is enough to bound the larger
  endpoint by 330.
* **CONJECTURED.** There is a gap t such that five distinct colours each
  have a witness of the kind below with all witness sites at most 291 and
  outside the multiples of 13.

The second statement need not exhibit the sixth colour's pair below 291.
The two statements each imply nonextension, but their failure need not
supply a proper extension.

## Five colours and a common gap

For 1 ≤ t ≤ 273, a **gap-t witness** for a colour consists of three sites
x, 546−x and y of that colour, with 0 < y < x and
x−y ∈ {t, 546−t}. A witness is **exterior** if all three sites are outside
the multiples of 13.

**PROVEN.** If a proper six-colouring through 545 has gap-t witnesses in
five distinct colours, it cannot extend to 546.

*Proof.* Each witness contains a complementary pair, so its colour cannot
be assigned to 546. For a witness write g = x−y. The identities y+g=x
and (546−x)+y=546−g show that neither g nor 546−g can have its colour.
As {g, 546−g} = {t, 546−t}, the sites t and 546−t must both have the
sixth colour. They form a complementary pair of that colour, which also
cannot be assigned to 546. This includes t = 273. ∎

The argument needs neither exteriority nor a cutoff at 291. It uses at
most 15 witness sites and remains valid for any proper colouring that
agrees at those sites.

## Reflection restrictions

For a hypothetical proper six-colouring w through 546, write L = w(546),
A = w(182), and B = w(364). Properness gives A ≠ B. These assumptions
concern a word already defined through 546; they cannot be imposed on an
arbitrary proper 545-word.

For 1 ≤ x ≤ 272, the pair (x, 546−x) is **split** when its endpoints have
different colours and **matched** otherwise. The midpoint 273 is fixed by
reflection. The pair indexed by 182 is split because 182 + 182 = 364.

**PROVEN, conditional on S(5) ≤ 160.** Every proper six-colouring through
546 has at least four split pairs. A kernel-checked proof in a separate
Lean development uses the stated five-colour bound as a hypothesis; that
proof is not included in this repository.

The following local lemma describes how a monochromatic modular triangle
forces split occurrences. It is independent of the five-colour bound.

**PROVEN.** Let w be proper through M−1. Suppose 0 < r, s, t < M,
r+s+t is M or 2M, and some colour occurs at an endpoint of each of the
reflection pairs (r, M−r), (s, M−s), and (t, M−t). Then at least two
of the three pair occurrences are split. Occurrences are counted with
multiplicity: repeated values of r, s, t are allowed.

*Proof.* When r+s+t=2M, replace all three values by their complements;
the new sum is M and the pairs and their split status are unchanged.
Suppose therefore r+s+t=M, and suppose at least two pair occurrences are
matched, say those at r and s. Their four endpoints all have the common
colour. If the endpoint M−t has that colour, then r+s=M−t gives a
monochromatic sum. If instead t has the colour, then r+t=M−s gives one.
Both contradict properness. The argument treats repeated occurrences in
the same way. ∎

Another restriction uses reflection modulo 182. For each d in [1, 91],
consider the three sites d, d+182 and d+364. A site x is **matched** if
w(x)=w(546−x). A label d is **good** if two distinct sites in this triple
are matched and have the same colour; otherwise it is **deficient**.
Reflection gives the same test for the opposite residue, and label 91 is
its own negative and is counted once.

**PROVEN.** If A ≠ L and B ≠ L, a proper six-colouring through 546 has
at least seven deficient labels among 1,…,91. The counting proof for this
restriction is not included in this note. It does not assert seven labels
among 1,…,90, and it does not apply without the displayed hypotheses.

## Scope of the constructions

The public [independent-site family](../independent-site-family/README.md)
describes large families of proper 545-colourings, including a packed
collection formed from independently chosen site colours. Such families
give substantial lower-bound constructions; they are not known to exhaust all
proper 545-colourings. In particular, a verified obstruction within any
one family does not establish the universal extension criterion above.
