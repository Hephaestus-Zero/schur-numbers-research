"""Cross-check the normalized support census and sample the edge weights."""
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "profiles"))
import involution as inv


def reference():
    # Start with all 44 choose 5 sets, including every non-sum-free one.
    roots = []
    images = [[1 << min(i*u % 91, -i*u % 91) for i in range(46)]
              for u in range(1, 46) if gcd(u, 91) == 1]
    for tail in combinations(range(2, 46), 5):
        p = (1,)+tail
        x = sum((1 << i) | (1 << (91-i)) for i in p)
        if any(x & ((x << i) | (x >> (91-i))) for i in p):
            continue
        mask = sum(1 << i for i in p)
        minimal = True
        for perm in images:
            z = sum(perm[i] for i in p)
            if z & 2 and z < mask:
                minimal = False
                break
        roots.append((p, minimal))
    return roots


def direct(x):
    pts = list(x)+[182-i for i in x]
    count = [0]*92
    for a, b in combinations(pts, 2):
        d = abs(a-b)
        count[min(d, 182-d)] += 1
    inv.require(sum(count) == 66 and count[0] == count[91] == 0, "invalid points")
    return sum(sorted(count, reverse=True)[:8])


def main():
    expected = reference()
    observed = [(p, inv.canonical(p)) for p in inv.supports()]
    inv.require(expected == observed, "support search disagrees with the direct census")
    reps = [p for p, minimal in expected if minimal]
    inv.require((len(expected), len(reps)) == (166009, 34582), "wrong totals")
    tests = 0
    for p in reps[::37]:
        rows = list(inv.lifts(p))
        inv.require(len(set(rows)) == 32, "missing lift")
        for x in rows:
            inv.require(inv.capacity(x) == direct(x), "wrong edge weight")
            tests += 1
    print(f"All {len(expected):,} supports and {tests:,} edge-weight tests passed.")


if __name__ == "__main__":
    main()
