# Seven even gaps in an eleven-site intersection

**EMPIRICALLY VERIFIED, conditional on the four-majority projection,
two-good, diagonal and five-residue rules and the finite four-site block
classification.** At nine noncentral deficiencies with five available
labels, at most three odd, every site of an eleven-site translated
intersection has at most **seven good neighbours**. The antipodal
step 91 counts as exceptional. Each site therefore has at least
three exceptional neighbours.

## Reduction to seven gaps

Let A and B be the two translated majority classes. Call the remaining
two majority colours C and D. The [Lean edge bound](../../../lean/ClassicalSchur/ElevenProjection182.lean)
gives at least 22 exceptional edges. The two colour graphs each have
degree at most four. Eight good neighbours of a site z would therefore
split into two blocks of size four.

**EMPIRICALLY VERIFIED, conditional on the preceding projection rules
and block classification.** Up to translation, multiplication by a
unit of ℤ/182 and exchange of C and D, the surviving placements have

- z = 20,
- C neighbours at 0, 2, 4, 6,
- D neighbours at −10, −2, 8, 16,
- two more sites chosen from −6, 10, 12.

The good C gaps include 14, 16, 18 and 20. Good D gaps include
4, 12 and 22. Every nonzero gap omits A and B on all lifts.
Differences among the four C gaps exclude C on 2, 4 and 6.
The sums and differences 12−4, 22−12, 12+4 and 22−4 exclude D
on 8, 10, 16 and 18. The two-good rule supplies these exclusions
for both signs. The [source manifest](source.sha256) identifies the
classification and original lift check.

## Ordinary sums on the even positions

Take v(j) = w(2j) for 1 ≤ j ≤ 273. Let L be the terminal colour and e
the second special colour. Then v(273) = L and (v(91), v(182)) is either
(L, e) or (e, L). To undo the normalization of the gap labels, take
the inverse unit modulo 91 up to sign. Its representative d lies in
1,…,45 and is coprime to 91. There are 36 choices.

For each row i, take the three sites x = (id mod 91) + 91j for j = 0, 1, 2,
together with the three reflected sites 273−x. A majority in a row
requires at least two of these three reflected pairs to have the indicated
colour at both ends. The test uses ordinary sums x+y=z in the selected
sites, including x=y. The modular action determines the sites only.

| Row i | Allowed colours on all six sites | Original majority requirement |
|---|---|---|
| 1, 3 | L, e, D | None |
| 2 | L, e, D | D |
| 4, 5 | L, e, C | None |
| 8, 9 | L, e, C | C |

**EMPIRICALLY VERIFIED, conditional on the seven palettes and special
sites above.** The row 8 majority requirement can be dropped. Requiring
only D on row 2 and C on row 9 as majorities leaves no proper partial
colouring for any of the 72 choices of d and order.

[Direct enumeration](seven_labels.py) starts with only the row 9
majority. It tries all three choices for the possibly exceptional pair.
A fixed colour at two summands rules out that colour at their sum.
Fixing a summand and its sum also rules it out at the other summand.
Doubling gives an exclusion as soon as either site is fixed. After these
deductions the search branches on all remaining colours at one site.
Each returned word is checked by a separate scan of the interval.

**EMPIRICALLY VERIFIED, conditional on the same palettes and only
the row 9 majority.** The sole surviving case has d = 22 and v(91) = L.
There are [24 partial words](row-nine.models) on the 45 selected sites.
All have v(138) = v(226) = L. These sites lie in different row 2
pairs, so at most one pair can be all D. In fact every word has four D
sites but just one D pair on row 2. Row 8 has zero, one or two C pairs
in 8, 12 and 4 words respectively. These partial words have no asserted
extension to the rest of the interval.

A separate SAT enumeration blocked each of the 24 assignments on its
45 sites. The resulting unsatisfiability proof and the other 71
refutations passed DRAT checking. In the model file the first line
lists the sites. The remaining lines use 0, 1, 2, 3 for L, e, C, D.
As a positive control, omitting row 1 at d = 1 permits a word with all
three original majorities in both orders.

## Effect on the census

**EMPIRICALLY VERIFIED, conditional on the five-label census and its
gap assignments.** The original three-majority test has
[53 recorded hits](five-blocks-close.hits) on distinct shape keys.
The recorded maximum good degrees are six for 18 hits, seven for 32
and eight for three. All 53 pass the earlier diagonal test, so the two
tests account for 382 + 53 = 435 distinct assignment exclusions.
Each of the three degree-eight shapes loses one of six assignments.
The census reports that all 53 shapes retain other assignments under
these two tests. Other methods can exclude the same shapes.

The hit rows give the shape key, gap word, maximum good degree,
dilation and hue exchange flag. The [ledger checker](check.py) tests
the gap words for the palette restrictions and for disjointness from
the diagonal exclusions. The [original proof receipts](five-blocks-close.sha256)
name both files for each of the 72 cases with three majorities.
