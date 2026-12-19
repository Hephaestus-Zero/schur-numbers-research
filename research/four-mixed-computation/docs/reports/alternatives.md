# Four mixed pairs force a triple or a short relation

Consider a proper six-colouring of the integers from 1 to 546, allowing equal summands. Assume exactly four complementary pairs have different colours. For each label `x` between 1 and 272 select the colour at `x` unless that is the colour of 546, in which case select the colour at `546 − x`.

**Two distinct mixed labels x and y away from 182 have the same selected colour. Either a third mixed label has this colour, or one of the following equations holds.** Here `f(t)` denotes the distance from `t` to the nearest multiple of 546.

$$
 y=f(2x),\quad x=f(2y),\quad y=f(3x),\quad x=f(3y),\quad x+y=273.
$$

Only 672 of the 36,585 unordered pairs of distinct labels away from 182 satisfy these equations. That count concerns the second alternative alone. The third label in the first alternative may be 182. Neither alternative proves existence.

Run `./scripts/check_alternatives.sh --replay` with Lean 4.37.0 from the package root. [AuditAlternatives](../../lean/AuditAlternatives.lean) states the result with the raw arithmetic hypotheses and the explicit filter. [Ten.alternatives](../../lean/Coupled/Alternatives.lean) has no numerical Schur, Ramsey or external graph hypothesis. Both Lean replays and Nanoda on 5,751 declarations passed. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## From the word to a ten-vertex graph

The [previous theorem](off-centre.md) gives the repeated pair. Call its colour red. Suppose no third mixed label is red. Let `a,b` be the directed endpoints selected at `x,y` in the word. We work in the cyclic group of order 546 with the symmetric difference colouring given by the selected colours.

A red triangle needs two selected red occurrences in one cyclic orientation. This follows from [projected_arcs](../../lean/ClassicalSchur/ThreeSplitProjection.lean), which retains the signs and allows repetitions. Consequently the possible unsigned red triangle types are given by `(a,a,2a)`, `(a,b,a+b)` and `(b,b,2b)` after folding. Translate one vertex to zero. The endpoints of red edges between its red neighbours lie among

```text
 a, −a, b, −b, 2a, −2a, a+b, −a−b, 2b, −2b.
```

Suppose the ten offsets are distinct. In their displayed order with indices starting at zero, there are only twelve possible edges.

```text
 01  03  04  06  12  15  17  23  26  28  37  39
```

[TenFrame](../../lean/Coupled/TenFrame.lean) justifies this graph. It is bipartite. It also has a small vertex cover on any set of positions present in a clique. A vertex cover is a set meeting every edge. Deleting those positions from the red neighbours leaves a clique on the remaining colours.

## Sharing information between palettes

For a clique with allowed colours A, record whether A contains the colours at each of the five differences

$$
 a-b,\quad 2a+b,\quad a+2b,\quad 3a,\quad 3b.
$$

Call the five answers `u,v,w,p,r`. If a test has colour red, use an arbitrary different colour. This is safe because any two present positions used to require that test would have a nonred edge between them. [TenModel](../../lean/Coupled/TenModel.lean) proves this implication and lifts each vertex cover back to the actual neighbours.

The following rules apply from the first matching row. The [finite lemma](../../lean/Coupled/Ten.lean) checks all 1,024 subsets of the ten positions and proves monotonicity when more colours are available.

| Available tests | Maximum number of deletions needed |
| --- | ---: |
| `u,v,w` and at least one of `p,r` | 4 |
| `u` and at least one of the pairs `(v,w)`, `(v,p)`, `(w,r)` | 3 |
| None | 1 |
| All remaining cases | 2 |

With none available, the induced link has at most one edge. The important point is that every smaller palette uses the **same** five target colours.

If the two other mixed labels have different selected colours, the step `z` away from 182 has one more test at `3z`. The colour of 182 alone has a one-vertex link cover. When this cover is needed at every vertex, translation by 182 preserves the clique, forcing its size to be a multiple of three. [TenCompute](../../lean/Coupled/TenCompute.lean) checks all `4^6` assignments of the six targets. The full clique has size at most 543.

If the other labels have the same selected colour, call it blue. Use the [eight offsets](off-centre.md) for blue. The remaining three colours have no monochromatic triangle. The recurrence now separates into two short checks. Write `B(A)` for the upper bound on a clique using A and `t_i(A)` for the cover bound of colour `i`. Expand the inequality

$$
 B(A)\le 1+\sum_{i\in A}(t_i(A)+B(A\setminus\{i\}))
$$

only while both red and blue remain. For a subset L of the three clean colours, the number of deletion orders reaching L is `(3 − |L|)!`. The constants sum to 16. For each of red and blue, [Score.split](../../lean/Coupled/Score.lean) groups the terms into

$$
 \sum_L (3-|L|)!\left(t_i(\{\mathrm{red},\mathrm{blue}\}\cup L)
        + B(\{i\}\cup L)\right).
$$

[ScoreCheck](../../lean/Coupled/ScoreCheck.lean) bounds the red sum by 273 over 1,024 assignments and the blue sum by 255 over 64. Thus the full bound is at most `16 + 273 + 255 = 544`. Both bounds contradict the 546 vertices.

## When two offsets coincide

The ten offsets must therefore have a repetition. [TenRelations](../../lean/Coupled/TenRelations.lean) normalises the first directed step by multiplication by a unit fixing 182. There are 20 representatives. The kernel checks the implication for all 546 residues of the second step at each representative. The inverse unit transfers the relation back. [TenLabel](../../lean/Coupled/TenLabel.lean) removes the signs, yielding the five equations above. This operation preserves the cyclic equations. It makes no assumption that multiplication preserves order in the word.

The optional count below is independent of the Lean proof.

```python
from itertools import combinations

def f(t):
    return min(t % 546, -t % 546)

pairs = list(combinations([x for x in range(1, 273) if x != 182], 2))
short = [(x, y) for x, y in pairs if
         y in (f(2*x), f(3*x)) or x in (f(2*y), f(3*y)) or x+y == 273]
assert (len(pairs), len(short)) == (36585, 672)
```
