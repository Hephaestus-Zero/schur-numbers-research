# A conjectured universal obstruction to a six-colour extension

**CONJECTURED.** The sixth Schur number S(6) is 545. A proper
six-colouring of [1, N] assigns one of six colours to each integer and
has no monochromatic solution of a + b = c, including a = b. The upper
bound S(6) ≤ 545 remains open.

**PROVEN (Lean).** S(6) ≥ 545. See Onur Eşer's
[545-word](https://github.com/Hephaestus-Zero/schur-545/tree/v1).
This repository supplies a [family of proper six-colourings through 545](../../lean/ClassicalSchur/Stronger545.lean).
The theorem `ClassicalSchur.Stronger545.many_partitions` has the axioms `propext`,
`Classical.choice` and `Quot.sound`, which the repository's Lean workflow checks.

A *word* is the list of colours of the consecutive integers. A *partition*
forgets colour names. For a 545-word w, a **complementary pair** for a
colour is a pair a ≤ b of that colour with a + b = 546; the midpoint
pair (273, 273) is allowed. Such a pair prevents assigning that colour to
546 while preserving properness.

## The extension criterion

**PROVEN (Lean).** If some colour has no complementary pair, a proper 545-word extends
to a proper 546-word. If it extends, the appended colour has no
complementary pair. Indeed, a complementary pair of
the appended colour creates a monochromatic sum at 546. Conversely, any
new monochromatic sum after appending a colour must have sum 546, so its
summands form a complementary pair of that colour. Restricting a longer
proper word to [1, 546] shows that excluding 546 excludes every greater
length. See [`extension_545_iff` and `no_six_colour_extension_545_iff`](../../lean/ClassicalSchur/OneStepExtension.lean)
for the extension test and [`proper_first546`](../../lean/ClassicalSchur/ObstructionClosure546.lean)
for restriction of finite words.

The criterion gives two implications for the following statement. The
statement implies S(6) ≤ 545: a proper six-colouring of [1, N] with
N ≥ 546 restricts to a proper 546-word, hence to a proper 545-word in which
the colour at 546 has no complementary pair (second and last sentences of
the criterion). Conversely, S(6) ≤ 545 implies the statement: a proper
545-word with a colour that has no complementary pair extends to a proper
546-word (first sentence of the criterion).

**CONJECTURED.** In every proper six-colouring of [1, 545], every colour
has a complementary pair.

The conjecture is global: tests on particular colourings or on a family of
colourings do not establish it. Two stronger proposed statements are:

* **CONJECTURED.** In every proper six-colouring of [1, 545], every colour
  has a complementary pair inside [216, 330]. Since the two endpoints sum
  to 546, it is enough to bound the larger endpoint by 330.
* **CONJECTURED.** In every proper six-colouring of [1, 545] there is a
  gap t, which may depend on the colouring, such that five distinct colours
  each have a witness of the kind below with all witness sites at most 291
  and outside the multiples of 13.

The second statement need not exhibit the sixth colour's pair at sites at
most 291. The two statements each imply nonextension, but their failure
need not supply a proper extension.

**EMPIRICALLY VERIFIED.** Scope: the files named here, and nothing else.
The scripts are in [`checks/`](checks/); each runs as
`uv run --no-project python -I checks/<script> <file>...`.

* In each of the 149,175 distinct words of
  [`all-545-words.txt`](../all-545-words.txt) and
  [`all-545-words-2.txt`](../all-545-words-2.txt) (`audit_words.py`,
  `cap_hist.py`): the word is a proper six-colouring of [1, 545], every
  colour has a complementary pair, every colour has a pair inside
  [216, 330], and some gap t gives five distinct colours witnesses outside the
  multiples of 13 with all sites at most 291.
* The constants 330 and 291 are the largest values observed on these
  words: the least larger endpoint of the pairs inside [216, 330] reaches 330
  for 2,957 words, and the least cutoff for the second statement reaches 291
  for 2,934 words. The constants may therefore reflect this sample rather
  than a general bound.
* In each of the 256 products of
  [`stronger545/products.txt`](../independent-site-family/stronger545/products.txt)
  and the 3,072 products of
  [`packing3072/products.txt`](../independent-site-family/packing3072/products.txt)
  (`audit_products.py`), every choice of one allowed colour per site is proper,
  and every colour has a pair inside [216, 330] in every choice. For the
  second statement, the singleton sites of each product already give a gap t
  with five exterior colours at sites at most 291, so it holds for every
  choice.
* `check_oracle.py` compares the properness check against a direct per-site
  check on all 2,725 single-site mutations of the first word of
  `all-545-words.txt` (2,633 improper, 0 disagreements).

All of these colourings come from this project's own searches and
constructions. No counterexample exists in this scope, and this scope does
not cover the universal statements.

## Five colours and a common gap

For 1 ≤ t ≤ 273, a **gap-t witness** for a colour consists of three sites
x, 546−x and y of that colour, with 0 < y < x and
x−y ∈ {t, 546−t}. A witness is **exterior** if all three sites are outside
the multiples of 13.

**PROVEN (Lean).** If a proper six-colouring through 545 has gap-t witnesses in
five distinct colours, it cannot extend to 546. See
[`FiveWitness.ForcesGap.not_extension`](../../lean/ClassicalSchur/FiveWitness.lean).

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
concern a word already defined through 546. The restrictions below leave
open whether such a word exists. The [closure matrix](../obstruction-closure-matrix/README.md)
tracks coverage and the remaining exclusions.

For 1 ≤ x ≤ 272, the pair (x, 546−x) is **split** when its endpoints have
different colours and **matched** otherwise. The midpoint 273 is fixed by
reflection. The pair indexed by 182 is split because 182 + 182 = 364.

**PROVEN (Lean).** [`TwoExceptionBridge.three_le_mixedLabels`](../../lean/ClassicalSchur/TwoExceptionBridge.lean)
gives at least three splits without an external Schur or Ramsey bound.

**PROVEN (Lean), conditional on S(5) ≤ 160.**
[`MixedPair546.four_le_mixedLabels`](../../lean/ClassicalSchur/MixedPair546.lean)
gives at least four splits, and
[`BlueprintS6.five_le_mixedLabels_of_noFive`](../../lean/ClassicalSchur/FourSplitClosure.lean)
gives **at least five splits** without any external Ramsey bound. Its hypothesis
`NoFive` says that [1, 161] has no proper five-colouring. That bound is the
result of M. J. H. Heule, "Schur number five", AAAI-18 (2018), 6598–6606,
arXiv:1711.08076, a computer-assisted proof that is not formalized in Lean here.
Together with [`SevenIsolatedColumns`](../../lean/ClassicalSchur/SevenIsolatedColumns.lean)
and [`SevenLastExclusion`](../../lean/ClassicalSchur/SevenLastExclusion.lean),
the Ramsey-free exclusions in
[`Initial13Exclusion`](../../lean/ClassicalSchur/Initial13Exclusion.lean),
[`Signature905Exclusion`](../../lean/ClassicalSchur/Signature905Exclusion.lean)
and [`OtherSignaturesExclusion`](../../lean/ClassicalSchur/OtherSignaturesExclusion.lean)
close every four-split row of `ObstructionClosure546` under `NoFive` alone.

**PROVEN (Lean), conditional on S(5) ≤ 160 and R₄(3) ≤ 60.** If L
occurs exactly twice, at least [17 pairs split](terminal-seventeen.md).
The [sixteen-split bound](terminal-sixteen.md) counts signed neighbours
at 0 and 6. Equality would force at least 60 independent neighbours at
272. With at most 16 splits, two different split labels must carry L.

**PROVEN (Lean), conditional on the residual graph exclusions.**
[`ThreeSplit.four_le_of_residual_exclusions`](../../lean/ClassicalSchur/ThreeSplitResidual.lean)
also gives at least four splits without the five-colour bound.
The required graph certificates remain open.

**PROVEN (Lean), conditional on S(5) ≤ 161, `Old161GraphCertificate`
and `New162GraphCertificate`.**
[`Threshold162.six_le_mixedLabels_of_schurNumber`](../../lean/ClassicalSchur/Threshold162Closure.lean#L168)
gives at least six splits in every proper word through 546. The
[certificate description](../five-split-strengthening/lean-status.md)
lists the remaining work for both graph certificates.

The following local lemma describes how a monochromatic modular triangle
forces split occurrences. It is independent of the five-colour bound.

**PROVEN (pen-and-paper).** Let w be proper through M−1. For 0 < r < M,
the pair (r, M−r) is split when w(r) ≠ w(M−r) and matched otherwise; when
r = M/2 the two endpoints coincide and the pair is matched. Suppose
0 < r, s, t < M, r+s+t is M or 2M, and some colour occurs at an endpoint of
each of the reflection pairs (r, M−r), (s, M−s), and (t, M−t). Then at
least two of the three pair occurrences are split. Occurrences are counted
with multiplicity: repeated values of r, s, t are allowed.

*Proof.* When r+s+t=2M, replace all three values by their complements;
the new sum is M and the pairs and their split status are unchanged.
Suppose therefore r+s+t=M, and suppose at least two pair occurrences are
matched. The hypotheses are symmetric in r, s, t, so we may take the
occurrences at r and s. Their endpoints all have the common colour κ. If
the endpoint M−t has colour κ, then r+s=M−t gives a monochromatic sum. If
instead t has colour κ, then r+t=M−s gives one. Both contradict
properness. Each identity is a sum a+b=c of sites in [1, M−1], and
properness excludes a=b as well, so the argument holds when some of r, s, t
are equal. ∎

Another restriction uses reflection modulo 182. For each d in [1, 91],
consider the three sites d, d+182 and d+364. A site x is **matched** if
w(x)=w(546−x). A label d is **good** if two distinct sites in this triple
are matched and have the same colour; otherwise it is **deficient**.
Reflection gives the same test for the opposite residue, and label 91 is
its own negative and is counted once.

**PROVEN (Lean), conditional on A ≠ L and B ≠ L.** At least **sixteen**
labels among 1,…,90 are deficient, even after omitting 91. The proof of
[`Translated182.sixteen_le_deficient`](../../lean/ClassicalSchur/DestinationProjection182.lean)
uses no external bound. Call a column *rainbow* if its three sites are
matched and have three different colours. For columns 1,…,90 the
number of rainbow columns plus the number of splits is [at least 17](../../lean/ClassicalSchur/RainbowColumns182.lean#L75) and
[at least 18 when label 91 splits](../../lean/ClassicalSchur/RainbowColumns182.lean#L92).

The [projection notes](projection-182.md) separate this result from
the finite checks for both choices of the special colours, including
the case where one of A and B equals L.

## Scope of the constructions

The public [independent-site family](../independent-site-family/README.md)
describes large families of proper 545-colourings, including a packed
collection formed from independently chosen site colours. Such families
give substantial lower-bound constructions; they are not known to exhaust all
proper 545-colourings. In particular, a verified obstruction within any
one family does not establish the conjecture above that every colour has a
complementary pair in every proper six-colouring of [1, 545].
