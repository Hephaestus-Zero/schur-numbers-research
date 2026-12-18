"""Finite checks for the five splits 78, 104, 143, 182, 195 at 546.

The terminal colour occurs at 78, 195 and 546. Work in units of 13 on
the subgroup of order 42. See README.md for the counting argument.
"""

from itertools import combinations
from math import gcd

N = 42
LABELS = set(range(1, N // 2 + 1))
CHOSEN = {6: 36, 8: 8, 11: 11, 14: 14, 15: 27}
EQUILATERAL = (14, 14, 14)


def label(x):
    return min(x % N, -x % N)


def triangle(x, y):
    return tuple(sorted((label(x), label(y), label(x + y))))


def compatible(labels):
    """All these sites in the original word would have the same colour."""
    sites = set()
    for d in labels:
        sites.update({CHOSEN[d]} if d in CHOSEN else {d, N - d})
    return all(x + y not in sites for x in sites for y in sites)


def forced_labels(types):
    if any(label(x) != d or x in {6, 15, 42} for d, x in CHOSEN.items()):
        raise ValueError("Invalid endpoint choice")
    possible = {t for t in types if sum(d in CHOSEN for d in t) >= 2 and compatible(t)}
    forced = set()
    for u in (55, 5, 11, 17):
        if gcd(u, 546) != 1:
            raise ValueError("Expected a unit modulo 546")
        hits = {triangle(u * x, u * y) for x in range(1, 13) for y in range(1, 13 - x)}
        matches = hits & possible
        if len(matches) != 1:
            raise ValueError(f"Expected one triangle for multiplier {u}, found {matches}")
        t = matches.pop()
        if forced and not forced.intersection(t):
            raise ValueError("The forced triangles must share a colour")
        forced.update(t)
        print(f"Multiplier {u}: {t}")
    if forced != {2, 5, 6, 8, 11, 12, 15} or not compatible(forced):
        raise ValueError("Unexpected forced colour")
    additions = {d for d in LABELS - forced if compatible(forced | {d})}
    if additions != {21}:
        raise ValueError("Unexpected extensions of the forced colour")
    if any(t != EQUILATERAL and forced.isdisjoint(t) for t in possible):
        raise ValueError("Unexpected monochromatic triangle outside the forced colour")
    return forced


def clique_size(labels):
    """Translate one vertex to zero, then try each possible next vertex."""

    def extend(vertices):
        best = 0
        while len(vertices) > best:
            x = vertices.pop()
            neighbours = {y for y in vertices if label(x - y) in labels}
            best = max(best, 1 + extend(neighbours))
        return best

    return 1 + extend({x for x in range(1, N) if label(x) in labels})


def check():
    # Translate a triangle to the vertices 0, x, y with 0 < x < y < 42.
    types = {triangle(x, y - x) for x, y in combinations(range(1, N), 2)}
    forced = forced_labels(types)
    print("Forced A labels:", sorted(forced))
    forbidden = types - {EQUILATERAL}
    for a in (forced, forced | {21}):
        # B contains label 14. The other three colours avoid it.
        free = LABELS - a - {14}
        ab = ac = 0
        for k in range(len(free) + 1):
            for extra in combinations(free, k):
                c = set(extra)
                b = c | {14}
                if not any(c.issuperset(t) for t in types):
                    ac = max(ac, clique_size(a | c))
                if not any(b.issuperset(t) for t in forbidden):
                    ab = max(ab, clique_size(a | b))
        mono = clique_size(a)
        print(f"21 in A: {21 in a}. Row maxima: A {mono}, AB {ab}, AC {ac}.")
        if mono > 4 or ab > 9 or ac > 8:
            raise ValueError("A row exceeds the claimed bounds")


if __name__ == "__main__":
    check()
    print("All row bounds hold.")
