#!/usr/bin/env python3
"""Check Border.Catalogue at the threshold of 68 signs.

Build the large maximal sets directly. With --independent repeat this
step via the parity search and keep only the rows of size at least 30.
"""
import argparse
from itertools import combinations, product
from math import gcd
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "residues"
sys.path.insert(0, str(BASE))
from catalogue import (PATTERNS, canonical, check_roots, lifts, parse_row, require)

G = set(range(182))
SPECIAL = lifts(91, {30, 61, *range(32, 60)})


def generate(src, folder, flags=()):
    exe = Path(folder) / src.stem
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
                    *flags, str(src), "-o", str(exe)], check=True)
    out = exe.with_suffix(".txt")
    with out.open("wb") as stream:
        subprocess.run([str(exe)], stdout=stream, check=True)
    with out.open(encoding="ascii") as stream:
        return sorted(row for row in stream if int(row.split(maxsplit=1)[0]) >= 30)


def classify(rows):
    check_roots()
    seen, passed = set(), set()
    for row in rows:
        _, sites = parse_row(row, minimum=30)
        raw = frozenset(sites)
        require(raw not in seen, "duplicate")
        seen.add(raw)
        # Every difference outside Z must have two endpoints away from
        # 91. This proves maximality of Z without 91. Try both choices.
        outer = {(y-x) % 182 for x in sites for y in sites}
        for z in (sites, sites | {91}):
            if not G-z <= outer:
                continue
            reps = [sum((x+d) % 182 in z for x in z) for d in range(182)]
            if any(reps[d] for d in z) or min(reps[d] for d in G-z) < 2:
                continue
            passed.add(canonical(z))
    ref = {canonical(SPECIAL)} | {canonical(lifts(m, t)) for m, t, _ in PATTERNS[:2]}
    require(len(seen) == 62 and len(ref) == 3 and passed == ref, "classification failure")
    return len(seen), len({canonical(x) for x in seen}), sorted(map(len, passed))


def price(m, t, expected):
    """Construct a list for each actual shift and check all 182 residues."""
    z = lifts(m, t)
    rows = [{x for x in G if (x+s) % 182 in z} for s in range(m)]
    total = 0
    for s in range(1, 182):
        need = {x for x in G-z if (x+s) % 182 not in z}
        cover = next(w for i in range(4) for w in combinations(range(m), i)
                     if need <= set().union(*(rows[j] for j in w)))
        require(all(any((x+j) % 182 in z for j in cover) for x in need), "bad list")
        total += 4 * len(cover)
    require(total == expected, "wrong price")
    # A unit transports each entire list and permutes the nonzero shifts.
    return len(z), total


def shifts():
    tested = 0
    for unit in range(1, 182):
        if gcd(unit, 182) != 1:
            continue
        z = {unit*x % 182 for x in SPECIAL}
        p, q, r, v, d, e, f = (k*unit % 182 for k in (1, 28, 29, 31, 30, 31, 32))
        require((p+q) % 182 == r and 2*v % 182 in (-r % 182, (-r-91) % 182),
                "bad additive relations")
        for x in G-z-{0, 91}:
            def slots(a):
                return sum(x == i % 182 for i in (a, -a, a+91, -a-91))

            def pair(a):
                return int((x+a) % 182 in z) + int((x-a) % 182 in z)

            require(1 <= pair(d) + slots(p), "first shift fails")
            require(1 + slots(p) <= pair(e) + slots(r) + slots(v), "second shift fails")
            require(1 <= pair(f) + slots(q) + slots(v), "third shift fails")
            tested += 1
    require(tested == 72 * 120, "missing tests")
    return tested


def local_control():
    # Independent check on the four signed fibres, allowing unused points.
    before = after = 0
    for labels in product(range(3), repeat=8):
        classes = [set(), set(), set()]
        for i, label in enumerate(labels):
            x = (1, 28, 29, 31)[i//2] + 91*(i % 2)
            classes[label].update((x, 182-x))
        parts = classes[1:]
        if any(not any(x % 91 == 1 for x in s) or
               sum(x % 91 in (29, 31) for x in s) < 2 or
               not any(x % 91 in (28, 31) for x in s) for s in parts):
            continue
        before += 1
        if all((x+y) % 182 not in s for s in parts for x in s for y in s):
            after += 1
    require((before, after) == (92, 0), "local control failed")
    return before, after


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="border-") as folder:
        rows = generate(HERE / "check_residue_catalogue.cpp", folder, ["-DAT_LEAST_THIRTY"])
        if args.independent:
            other = generate(BASE / "parity.cpp", folder)
            require(rows == other, "different large maximal sets")
            print("Both searches agree before taking unit images.")
        print("Raw rows, orbits, surviving sizes", classify(rows))
    print("Cover costs", [price(*item) for item in PATTERNS[:2]])
    print("Three-shift checks", shifts())
    print("Local assignments before and after sum-freeness", local_control())
    print("At 68 good signs, a second class of at most 19 signs is excluded.")


if __name__ == "__main__":
    main()
