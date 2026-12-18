#!/usr/bin/env python3
"""Check the 18 four-split supports given the five-colour Schur bound.

Run in Python 3.10 or later. No table of graph exclusions is read.
The command with --all also counts the cases before the multiplier tests.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

M = 546
Q = 182
COLOURS = tuple(range(5))
PAIRS = tuple(combinations(COLOURS, 2))
UNITS = tuple(u for u in range(1, M // 2 + 1) if gcd(u, M) == 1)
SHORT = (17, 23, 29, 121)
SIX = (1, 131, 269, 139, 23, 263)
SUPPORTS = (
    (13, 130, 182, 234), (14, 182, 196, 231), (26, 130, 182, 195),
    (26, 156, 182, 208), (26, 156, 182, 221), (26, 182, 195, 208),
    (39, 104, 182, 260), (39, 182, 208, 260), (52, 117, 130, 182),
    (52, 117, 182, 260), (52, 130, 182, 234), (52, 182, 195, 208),
    (56, 105, 182, 238), (56, 182, 231, 238), (65, 78, 104, 182),
    (65, 182, 234, 247), (78, 104, 182, 260), (78, 182, 247, 260),
)


def fold(x):
    return min(x % M, -x % M)


def signed(labels):
    return frozenset(y for x in labels for y in (x, M - x))


def sum_free(points):
    return all(a + b not in points for a in points for b in points)


def holes():
    """The three low sites off Q are terminal by the previous reduction."""
    for index, support in enumerate(SUPPORTS, 1):
        for omitted in (Q, 2 * Q):
            h = tuple(omitted if x == Q else x for x in support)
            terminal = {x for x in h if x < 273} | {M}
            if sum_free(terminal):
                yield index, support, frozenset(h)


def partitions(labels):
    """All unlabelled partitions, once each."""
    if not labels:
        yield ()
        return
    for blocks in partitions(labels[1:]):
        for j, part in enumerate(blocks):
            yield blocks[:j] + ((labels[0],) + part,) + blocks[j + 1:]
        yield ((labels[0],),) + blocks


def extra_labels(block, h):
    # If two gaps are holes, the third has the folded length of their sum.
    # The alternative with all three complements omitted adds no new label.
    skipped = [x for x in h if fold(x) in block]
    candidates = {fold(x + y) for x in skipped for y in skipped if x + y < M}
    return tuple(sorted(candidates - {fold(x) for x in h}))


@cache
def types(labels):
    return tuple((a, b, c) for a, b, c in combinations_with_replacement(labels, 3)
                 if a + b == c or a + b + c == M)


@cache
def options(block, h):
    candidates = extra_labels(block, h)
    out = []
    for count in range(len(candidates) + 1):
        for more in combinations(candidates, count):
            labels = tuple(sorted(block + more))
            if not sum_free(signed(labels) - h):
                continue
            triples = types(labels)
            core = frozenset(x for t in triples for x in t)
            if core.issuperset(more):
                out.append((labels, core))
    return tuple(out)


def placements():
    for index, support, h in holes():
        for blocks in partitions(support):
            for parts in product(*(options(b, h) for b in blocks)):
                labels, cores = zip(*parts)
                if sum(map(len, labels)) == len(set().union(*labels)):
                    yield index, h, labels, cores + (frozenset(),) * (5 - len(cores))


@cache
def seen(core, u):
    # Apply S(5) <= 160 to the progression with step u. Pull all three
    # distances back. The two short summands and their sum must occur.
    inverse = pow(u, -1, M)
    for t in types(tuple(sorted(core))):
        a, b, c = sorted(fold(inverse * x) for x in t)
        if a + b == c and c <= 161:
            return True
    return False


def survives(cores, multipliers):
    return all(any(seen(f, u) for f in cores) for u in multipliers)


def bipartite(f):
    colours = {}
    for start in f:
        if start in colours:
            continue
        colours[start] = 0
        queue = [start]
        while queue:
            p = queue.pop()
            for q in f:
                if (p - q) % M not in f:
                    continue
                if q not in colours:
                    colours[q] = 1 - colours[p]
                    queue.append(q)
                elif colours[q] == colours[p]:
                    return False
    return True


@cache
def row_clique(n, steps):
    """Clique number in the Cayley graph. Translate one point to zero."""
    mask = (1 << n) - 1
    adjacent = [((steps << s) & mask) | (steps >> (n - s)) for s in range(n)]
    best = 1

    def grow(possible, size):
        nonlocal best
        best = max(best, size)
        while size + possible.bit_count() > best:
            bit = possible & -possible
            possible ^= bit
            grow(possible & adjacent[bit.bit_length() - 1], size + 1)

    grow(steps, 1)
    return best


@cache
def profile(core):
    """A link cover, a monochromatic bound and the translation period."""
    f = signed(core)
    if not f:
        return (), 2, 1, True
    edges = tuple((p, q) for p, q in combinations(sorted(f), 2) if (p - q) % M in f)
    order = lcm(*(M // gcd(M, x) for x in f))
    # The period is a tie-breaker among covers. Every selected offset
    # must be present at every vertex of a saturated clique.
    for count in range(len(f) + 1):
        for cover in combinations(sorted(f), count):
            if not all(x in cover or y in cover for x, y in edges):
                continue
            if lcm(*(M // gcd(M, x) for x in cover)) != order:
                continue
            mono = max(2, row_clique(M, sum(1 << x for x in f)))
            return cover, mono, order, bipartite(f)
    raise AssertionError("the entire link is always a cover")


def admissible(assigned, x):
    """Adding both signs must create no further monochromatic triangle."""
    return ((2 * x) % M not in assigned and
            all((x + y) % M not in assigned for y in assigned))


@cache
def extensions(core, reserved, spacing):
    """Enumerate maximal extensions of ONE colour within the row."""
    order = M // spacing
    initial = signed(core)
    available = frozenset(x for x in range(spacing, 274, spacing)
                          if x not in reserved and admissible(initial, x))
    results = []

    def visit(current, remaining, skipped):
        if not remaining:
            if not skipped:
                results.append(sum(1 << (x // spacing) for x in current))
            return
        x = min(remaining)
        rest = remaining - {x}
        larger = current | {x, M - x}
        visit(larger, frozenset(y for y in rest if admissible(larger, y)),
              frozenset(y for y in skipped if admissible(larger, y)))
        visit(current, rest, skipped | {x})

    visit(initial, available, frozenset())
    assert results and all(r.bit_length() <= order and r % 2 == 0 for r in results)
    return tuple(results)


@cache
def row_bound(a, b, reserved, spacing):
    if not a and not b:
        return 5
    ma, mb = profile(a)[1], profile(b)[1]
    bound = max(5, 2 * ma, 2 * mb, 1 + ma + mb)
    n = M // spacing
    # Each actual class fits into a maximal extension. Allow the two
    # extensions to overlap, and bound cliques in their union.
    for x in extensions(a, reserved, spacing):
        for y in extensions(b, reserved, spacing):
            if 1 + (x | y).bit_count() > bound:
                bound = max(bound, row_clique(n, x | y))
    return bound


def capacities(cores, use_rows):
    stats = tuple(map(profile, cores))
    reserved = frozenset().union(*cores)
    spacing = gcd(M, *reserved)

    @cache
    def upper(palette):
        if len(palette) == 1:
            return stats[palette[0]][1]
        count = 1 + sum(len(stats[i][0]) + upper(tuple(j for j in palette if j != i))
                        for i in palette)
        if any(count % stats[i][2] for i in palette):
            count -= 1
        if len(palette) == 2:
            i, j = palette
            if stats[i][3] and not cores[j] or stats[j][3] and not cores[i]:
                count = min(count, 8)
            if use_rows:
                count = min(count, row_bound(cores[i], cores[j], reserved, spacing))
        return count

    return upper(COLOURS)


def run(all_cases=False):
    evaluated = Counter()
    before = 0
    residual = []
    highest = Counter()
    for i, h, labels, cores in placements():
        before += 1
        passes = survives(cores, SIX)
        if not all_cases and not passes:
            continue
        size = capacities(cores, False)
        spacing = gcd(M, *frozenset().union(*cores))
        method = "degree"
        if size >= M and spacing >= 13:
            size = capacities(cores, True)
            method = "row"
        if size >= M:
            residual.append(cores)
            if passes or survives(cores, SHORT):
                raise AssertionError((i, h, labels, cores, size))
        if passes:
            evaluated[method] += 1
            highest[method] = max(highest[method], size)
    if before != 4496 or sum(evaluated.values()) != 162:
        raise AssertionError((before, evaluated))
    print("18 supports,", sum(1 for _ in holes()), "terminal choices,", before, "partitions with extensions")
    print("After the six unit tests:", sum(evaluated.values()))
    for stage in sorted(evaluated):
        print(stage, evaluated[stage], "excluded, largest upper bound", highest[stage])
    if all_cases:
        masks = {u: sum(1 << j for j, cs in enumerate(residual) if not survives(cs, (u,)))
                 for u in UNITS}
        full = (1 << len(residual)) - 1
        for k in (1, 2, 3):
            if any(union_of_masks(masks, us) == full for us in combinations(UNITS, k)):
                raise AssertionError("a shorter set exists")
        assert union_of_masks(masks, SHORT) == full and len(residual) == 216
        print("Without the initial test:", before - len(residual), "excluded by counting,",
              len(residual), "covered by", SHORT)
        print("No set of three unit multipliers covers these same residual cases.")
    print("Conditional calculation complete. The five-colour Schur bound is assumed.")


def union_of_masks(masks, units):
    out = 0
    for u in units:
        out |= masks[u]
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="also evaluate every pre-filter case")
    run(parser.parse_args().all)
