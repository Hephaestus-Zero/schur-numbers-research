# A three-step walk with a loop removes four difficult cases

Let the five colours on the nonzero differences of the 546-cycle be red and four others. Opposite differences have the same colour. Assume that only red has monochromatic triangles. A set D of red steps covers the red link if every red edge between red neighbours of zero has at least one endpoint in D. In what follows the same proof also allows extra steps in D.

Two graph obstructions follow. In each line write the four numbers in the middle column for upper bounds on clique sizes using red and one specified other colour. Renaming those four colours is allowed.

| Cover | Pair bounds | Maximum number of available labels among 1 through 272 |
| --- | --- | ---: |
| At most eight steps, with a step not divisible by 91 if there are eight | 10, 9, 9, 9 | 271 |
| Both signs of 7, 28, 49, 182 | 10, 10, 9, 9 | 270 |

Both rows are impossible because the 272 labels must all receive colours.

These are **conditional graph lemmas**. They do not assert that an arbitrary word gives these pair bounds. Run `./scripts/check_lazy.sh --replay` with Lean 4.37.0. [AuditLazy](../../lean/AuditLazy.lean) exposes the exact hypotheses of both rows and the independent walk lemma. All ten axiom checks, both Lean replays and Nanoda on 2,927 declarations passed. The finite certificates are checked by kernel reduction.

## Why allow staying put?

Let X be nonempty and suppose that for every vertex in X at least seven of its eight neighbours at the steps `±7, ±28, ±49, ±182` also belong to X. Add zero to the list of steps. Starting at one point in X there are now at least `8³ = 512` three-step walks that stay in X.

Even unrestricted walks have few ways to end in X if X is small. Of all `9³ = 729` walks, let `m(d)` be the number with total displacement d. Then

$$
 \sum_{d} \max(0,m(d)-9)=208.
$$

The walks split into nine layers with distinct displacements in each layer, plus 208 leftover walks. At most `9 |X| + 208` walks can end in X. For 33 points that is 505, less than 512. Thus **X has at least 34 points**. This includes the case of a union of several cosets.

Without the zero step, the 33 largest endpoint multiplicities sum to 418. Including the start as one of the 33 points reduces this upper bound to 414. The lower bound is only `7³ = 343`. Adding the loop makes a difference. It also keeps the argument in integer arithmetic. [Lazy](../../lean/Coupled/Lazy.lean) proves the general lower and upper bounds. [Seven](../../lean/Coupled/Seven.lean) checks that the endpoint list is a permutation of the nine layers and the remainder.

```python
from collections import Counter
from itertools import product

for loops in (0, 1):
    steps = [7, -7, 28, -28, 49, -49, 182, -182] + [0] * loops
    ends = Counter(sum(w) % 546 for w in product(steps, repeat=3))
    bound = ends[0] + sum(sorted((n for d, n in ends.items() if d), reverse=True)[:32])
    assert (bound, (7 + loops)**3) == [(414, 343), (505, 512)][loops]
    if loops:
        assert sum(max(n - 9, 0) for n in ends.values()) == 208
```

## Propagation to all five colours

Cliques using only the other colours have upper bounds 2, 5, 16 and 65. The recursion is `r(0)=1` and `r(k+1)=1+(k+1)r(k)`. At a vertex of a clique with red available, the red neighbours after removing translates of D use only the other colours. Charge only the translates that are present.

For the red colour and two others with pair bounds a and b, the first bound is `1 + 5 + 8 + a + b`. At equality the clique must contain all eight translates at every vertex. Adding a step d would preserve the clique, so its size n must satisfy `n d = 0` modulo 546. This follows by summing the vertices. For sizes 32, 33, 34, 118 and 120 it would make every step a multiple of 91. This contradicts the cover hypothesis. A shorter cover gives the same saving directly.

For the second row, after this first saving, the size is at most 33. Attaining the new upper bound would require at least seven translates at every vertex. The walk argument saves one more point. Thus the bound for the triple is `13 + a + b` in the first row and `12 + a + b` in the second.

For red and three others, add 25 to the sum of the three relevant triple bounds. Here 25 is `1 + 16 + 8`. Again remove equality at 118 and 120. We get the following degree bounds in the full graph.

| Row | Red | Other four colours in order |
| --- | ---: | --- |
| First | 73 | 117, 119, 119, 119 |
| Second | 73 | 117, 117, 119, 119 |

The red bound is `65 + 8`. Each other colour has no monochromatic triangle, so its neighbours use only the remaining four colours. Finally, each label below 273 contributes both signs to its colour class. Halving each bound separately and rounding down gives 271 or 270 as in the first table. The midpoint was never counted. [Concentrated](../../lean/Coupled/Concentrated.lean) formalizes the full argument.
