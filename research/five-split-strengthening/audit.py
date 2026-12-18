"""Cross-check coverage using all candidate exact sets of triangle types."""

from itertools import combinations, combinations_with_replacement, product
from math import gcd

import cores as primary

M = 546


def d(x):
    a = x % M
    return a if a <= 273 else M - a


def supports():
    units = [u for u in range(1, M) if gcd(M, u) == 1]
    return {
        min(tuple(sorted((d(x * u), d(y * u)))) for u in units)
        for x, y in combinations([t for t in range(1, 273) if t != 182], 2)
    }


def triangles(group):
    return {
        tuple(sorted((a, b, d(a + s * b))))
        for a, b in combinations_with_replacement(group, 2)
        for s in [-1, 1]
        if d(a + s * b)
    }


def exact(ds):
    full = triangles(ds)
    equi = (182, 182, 182)
    opt = sorted(full - {equi})
    for n in range(len(opt) + 1):
        for t in combinations(opt, n):
            ts = {equi, *t}
            components = []
            for triple in ts:
                s = set(triple)
                disjoint = []
                for c in components:
                    if c & s:
                        s |= c
                    else:
                        disjoint.append(c)
                components = disjoint + [s]
            if len(components) > 3:
                raise ValueError("Too many colour components")
            for choice in product(*[range(i + 1) for i in range(len(components))]):
                if set(choice) != set(range(max(choice) + 1)):
                    continue
                groups = [set() for i in range(max(choice) + 1)]
                for c, j in zip(components, choice):
                    groups[j] |= c
                got = {t for g in groups for t in triangles(g) if set(t) <= g}
                if got == ts:
                    yield tuple(sorted(tuple(sorted(g)) for g in groups))


if __name__ == "__main__":
    supports2 = supports()
    if supports2 != {s[1:] for s in primary.supports()} or len(supports2) != 659:
        raise ValueError("Support mismatch")
    print(len(supports2), "verified orbits", flush=True)
    tab = {k for pair in supports2 for k in exact({182, *pair})}
    print(len(tab), "cores", flush=True)
    rebuilt = {
        tuple(sorted(c for c in groups if c))
        for ds in primary.supports()
        for p in primary.partitions(ds)
        for groups in product(*(primary.extras(block, ds) for block in p))
        if len(set().union(*groups)) == sum(map(len, groups))
    }
    print("diff", len(rebuilt - tab), len(tab - rebuilt))
    if rebuilt != tab or len(tab) != 57819:
        raise ValueError("Core mismatch")
