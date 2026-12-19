# Three shifts at the next threshold

Suppose neither 182 nor 364 has the final colour and **68 good signs** can be chosen. Use the [trimmed three-colour model](threshold.md), ordered by decreasing size. Then the second class must have **at least 20 signs**. This handles only one part of the 68-sign problem. The case with two or more classes of at least 20 signs remains open.

The reduction [Border.second_at_least_twenty](../../lean/Residues/Border.lean) has one finite hypothesis, `Border.Catalogue`. [The checker](../../tests/check_border.py) verifies it outside Lean. The new [three-shift argument](../../lean/Residues/ThreeShifts.lean) is proved in Lean directly from three pointwise inequalities. It works for any coordinates satisfying two additive relations.

```sh
./scripts/check_border.sh --replay
python3 tests/check_border.py --independent
```

Use Lean 4.37.0 and the same tools as in [the preceding calculation](threshold.md). The nine axiom checks and both Lean replays passed. Nanoda checked 2,256 declarations. The two catalogue searches agree before taking unit images.

## Why only three cases remain

Work in the cyclic group of order 182. Let A, B and C count residues, so that their sizes sum to 136. Suppose $|B|,|C|\le38$. For $k=|B\cap(A-s)|$, we have $k\le21$ and $k|C|\le720$. Thus $k+|C|\le56$. The same applies with B and C exchanged.

Put $Z=G\setminus(A-A)$. Each $A-s$ with $s\in Z$ hits the 46 unused points at least 24 times. Any two of these translates overlap in at least two points. Thus $Z-Z=A-A$ and Z is sum-free. Every difference outside Z has at least two representations. More importantly it has a representation inside A. The two endpoints avoid 91, so removing 91 from Z still leaves every outside sign blocked. This avoids any need for four representations.

We have $|Z|\ge|A|\ge60$. As in the [catalogue argument](residues.md), A has an even member. Enumerate maximal symmetric sum-free sets on signs 1 through 90 with at least 30 signs and an even member. There are 62 raw rows in seven unit orbits. Test both choices for 91, retaining only sum-free sets with both properties above. This leaves three orbits.

* For $|Z|=63$ or 65, cover the complement of two shifts as before. The outside parts of B and C have even sizes. Their sum is therefore at least 74 or 72, respectively. Their product is at least $38\cdot36=1368$ or $38\cdot34=1292$. The covers give only 1,336 or 1,240.
* For $|Z|=60$ we must have $A=Z$ and $|B|=|C|=38$. Up to a unit, A consists of both lifts modulo 91 of $30,32,33,\ldots,59,61$. Here the next argument applies.

## The three shifts

Write $b_i$ for the number of points of B above $i$ modulo 91, so $b_i=b_{-i}$ and $0\le b_i\le2$. Write $M_s=|B\cap(A+s)|$. Each $M_s\le18$ since $19\cdot38>720$.

The 19 positive-side points of B lie over $1,\ldots,29,31$. Consider the negative side by symmetry. Translating A by 30 covers all of this side except $-1$. Translating by 31 misses $-29,-31$ and also picks up $+1$. Translating by 32 misses $-28,-31$. It picks up $+2$, which can be ignored. Consequently

$$
b_1\ge1,\qquad b_{29}+b_{31}\ge1+b_1\ge2,\qquad b_{28}+b_{31}\ge1.
$$

If $b_{31}=0$, B contains both lifts of 29 and at least one lift each of 1 and 28. Their sum is a lift of 29, impossible. Hence B meets the fibre 31. The same proof applies to C.

By doubling a lift of 31 and negating, both classes must omit 120, one of the two lifts of 29. But each class needs at least two points over 29 and 31 together. There are now only three available points. This proves the contradiction.

The Lean proof adds the two inequalities for opposite shifts to avoid a choice of side. The checker verifies the three inequalities at all 120 permitted points in each of the 72 unit images. As an independent control, give the eight points over 1, 28, 29, 31 the statuses B, C or unused and reflect. Exactly 92 assignments pass the three weak occupancy bounds in both colours. None is sum-free.
