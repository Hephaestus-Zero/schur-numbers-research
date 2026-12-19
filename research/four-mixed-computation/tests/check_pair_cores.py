#!/usr/bin/env python3
"""Independent raw-word check of the 20 and 21 core lists.

No pruning by unit orbits, mask enumeration or lookup in the production
enumerator. Use actual omitted sites, integer addition, and unordered
triples. The only arguments are the two lists to compare after generation.
"""

import argparse
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from pathlib import Path

M, Q = 546, 182
UNITS = [u for u in range(1, 273) if gcd(u, M) == 1]


def dist(x):
    return min(x % M, (-x) % M)


def sum_free(s):
    return all(x+y not in s for x in s for y in s)


def signed(letters):
    return set(letters) | {M-x for x in letters}


def connected_bipartition(labels):
    """Colour the entire actual link, including disconnected components."""
    points = signed(labels)
    remaining = set(points)
    while remaining:
        u = remaining.pop()
        sides = {u: True}
        queue = [u]
        while queue:
            x = queue.pop()
            for y in points:
                if dist(x-y) not in labels:
                    continue
                if y in sides:
                    if sides[x] == sides[y]:
                        return False
                else:
                    remaining.remove(y)
                    queue.append(y)
                    sides[y] = not sides[x]
    return True


def strip(labels):
    out = set()
    for x, y, z in combinations_with_replacement(sorted(labels), 3):
        if x+y == z or x+y+z == M:
            out.update((x, y, z))
    return tuple(sorted(out))


@cache
def standard(labels):
    return min(tuple(sorted(dist(x*u) for x in labels)) for u in UNITS)


def generate(central):
    result = set()
    total = 0
    for lo, hi in combinations([x for x in range(1, 273) if x != Q], 2):
        required = {lo, hi, Q} if central else {lo, hi}
        for x, y in product((lo, M-lo), (hi, M-hi)):
            total += 1
            slots = required | {dist(2*x), dist(x+y), dist(2*y)}
            if not central and len(signed(slots - {Q})) == 10:
                continue
            for q in ((Q, M-Q) if central else (None,)):
                holes = {x, y, q} if central else {x, y}
                if not sum_free({v for v in holes if v < 273}):
                    continue
                base = signed(required) - holes
                if not sum_free(base):
                    continue
                # A new active label must be the fold of a sum of two
                # omitted word sites below M. Otherwise the two selected
                # opposite sites would sum to an unremoved red site.
                ext = sorted({dist(a+b) for a in holes for b in holes if a+b < M}
                             - required - {Q})
                if central and connected_bipartition(required.union(ext)):
                    continue
                for n in range(len(ext)+1):
                    for sub in combinations(ext, n):
                        labels = required.union(sub)
                        if not sum_free(signed(labels) - holes):
                            continue
                        if central and connected_bipartition(labels):
                            continue
                        result.add(standard(strip(labels)))
    if total != 146340:
        raise ValueError("incomplete enumeration")
    return result


def read(path):
    result = []
    for row in path.read_text(encoding="ascii").splitlines():
        n, *items = map(int, row.split())
        if len(items) != n:
            raise ValueError("bad length")
        result.append(tuple(items))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing cores20 and cores21")
    args = parser.parse_args()
    for code in ("20", "21"):
        generated = generate(code == "21")
        supplied = read(args.directory / ("cores" + code))
        if sorted(generated) != supplied:
            missing = generated.difference(supplied)
            extra = set(supplied).difference(generated)
            raise ValueError(f"mode {code}: missing {sorted(missing)[:5]}, extra {sorted(extra)[:5]}")
        print(f"Mode {code}: all {len(generated)} cores agree with the raw-word enumeration.", flush=True)
        standard.cache_clear()


if __name__ == "__main__":
    main()
