"""Exact small-radius counts of unlabelled ordinary Schur partitions."""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def count(word, radius):
    """Return sphere sizes 0 through radius, including simultaneous moves."""
    ref = [0] + [1 << (int(c) - 1) for c in word]
    n = len(word)
    sizes = sorted(Counter(word).values())
    if len(sizes) < 2 or radius < 0 or radius >= sizes[0]:
        raise ValueError("Radius must be smaller than the smallest class size")
    palette = sum(set(ref))
    domain = [0] + [palette] * n
    edges = []
    for i in range(1, n // 2 + 1):
        for j in range(i, n + 1 - i):
            if ref[i] & ref[j] & ref[i+j]:
                raise ValueError(f"Monochromatic sum {i}+{j}={i+j}")
            edges.append((i, i+j) if i == j else (i, j, i+j))

    # A change to c must hit all residual c-blockers. A disjoint
    # subcollection of size radius makes that change impossible.
    used = [{} for _ in ref]
    for edge in edges:
        for i in edge:
            other = [j for j in edge if i != j]
            c = ref[other[0]] & ref[other[-1]]
            if c:
                sites, freq = used[i].get(c, (0, 0))
                m = (1 << other[0]) | (1 << other[-1])
                if not sites & m:
                    used[i][c] = (sites | m, freq + 1)
                    if freq + 1 >= radius:
                        domain[i] &= ~c

    constraints = []
    for edge in edges:
        mask = palette
        for i in edge:
            mask &= domain[i]
        constraints.extend((c, edge) for c in bits(mask))
    one = (1,) + (0,) * radius
    zero = (0,) * (radius + 1)

    def mul(a, b):
        return tuple(sum(a[j] * b[i-j] for j in range(i+1)) for i in range(radius+1))

    @lru_cache(maxsize=20000)
    def solve(items, rules):
        dom = dict(items)
        # Remove an option if all other sites in a forbidden event force it.
        while True:
            changed = False
            remaining = []
            for c, edge in rules:
                if any(not dom[i] & c for i in edge):
                    continue
                free = tuple(i for i in edge if dom[i] != c)
                if not free:
                    return zero
                if len(free) == 1:
                    dom[free[0]] ^= c
                    changed = True
                else:
                    remaining.append((c, free))
            rules = tuple(remaining)
            if not changed:
                break

        graph = {}
        for _, edge in rules:
            for i in edge:
                graph.setdefault(i, set()).update(edge)
        result = one
        for i, mask in dom.items():
            if i not in graph:
                same = int(bool(mask & ref[i]))
                alt = mask.bit_count() - same
                if not same or alt:
                    result = tuple(same * x + (alt * result[k-1] if k else 0)
                                   for k, x in enumerate(result))
        if not graph or result == zero:
            return result

        while graph:
            sites = set()
            stack = [next(iter(graph))]
            while stack:
                i = stack.pop()
                if i not in sites:
                    sites.add(i)
                    stack.extend(graph[i] - sites)
            pivot = max(sorted(sites), key=lambda i: len(graph[i]))
            for i in sites:
                del graph[i]
            sub = tuple((i, dom[i]) for i in sorted(sites))
            subrules = tuple(rule for rule in rules if rule[1][0] in sites)
            # Branch on one site, including its original colour when available.
            acc = zero
            for c in bits(dom[pivot]):
                branch = tuple((i, c if i == pivot else m) for i, m in sub)
                vals = solve(branch, subrules)
                acc = tuple(x+y for x,y in zip(acc, vals))
            result = mul(result, acc)
        return result

    return solve(tuple(enumerate(domain[1:], 1)), tuple(constraints))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", type=Path, help="one proper word, digits 1 through 6")
    parser.add_argument("radius", type=int)
    args = parser.parse_args()
    word = args.word.read_text().strip()
    if set(word) != set("123456"):
        parser.error("expected all six digits 1 through 6")
    ans = count(word, args.radius)
    print("distance,exact,cumulative")
    for i, value in enumerate(ans):
        print(i, value, sum(ans[:i+1]), sep=",")
