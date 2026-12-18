"""Enumerate possible monochromatic triangle labels with at most three splits."""

from itertools import combinations, combinations_with_replacement, product
from math import gcd

M = 546
UNITS = [u for u in range(1, 274) if gcd(u, M) == 1]


def fold(x):
    return min(x % M, -x % M)


def image(ds, u):
    return tuple(sorted(fold(x * u) for x in ds))


def supports():
    seen = set()
    for d, e in combinations(sorted(set(range(1, 273)) - {182}), 2):
        de = tuple(sorted((d, e)))
        if de not in seen:
            seen.update(image(de, u) for u in UNITS)
            yield (182, *de)
    if len(seen) != 36585:
        raise ValueError("Incomplete support coverage")


def partitions(ds):
    if not ds:
        yield ()
        return
    x, *tail = ds
    for p in partitions(tail):
        for j, block in enumerate(p):
            yield p[:j] + (block | {x},) + p[j + 1 :]
        yield ({x},) + p


def thirds(ds):
    return {
        fold(x + sy) for x, y in combinations_with_replacement(ds, 2) for sy in (y, -y)
    } - {0}


def extras(p, ds):
    other = sorted(thirds(p) - set(ds))
    # For a monochromatic triangle in this colour, two edges are in p. Hence any
    # two labels outside p have neither sum nor difference in this colour.
    for k in range(len(other) + 1):
        for extra in combinations(other, k):
            e = set(extra)
            if not (thirds(e) & (e | p)):
                core = e | {x for x in p if x in thirds(p | e)}
                yield tuple(sorted(core))


def cases():
    unique = {}
    n = 0
    for ds in supports():
        n += 1
        for p in partitions(ds):
            for cores in product(*(extras(block, ds) for block in p)):
                if len(set().union(*cores)) != sum(map(len, cores)):
                    continue
                key = tuple(sorted(c for c in cores if c))
                unique.setdefault(key, ds)
    if (n, len(unique)) != (659, 57819):
        raise ValueError("Unexpected support or core count")
    print(n, "support orbits", len(unique), "cores before core symmetry", flush=True)
    seen = set()
    for core, ds in sorted(unique.items()):
        if core not in seen:
            seen.update(tuple(sorted(image(c, u) for c in core)) for u in UNITS)
            yield core, ds
