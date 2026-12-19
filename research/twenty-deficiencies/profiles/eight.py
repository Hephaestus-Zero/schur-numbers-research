#!/usr/bin/env python3
"""Test two eight-point slices of order 14 when the endpoints are 010.

The projection and the encoding are ordinary finite computations. Each
negative SAT result requires a DRAT replay. The case with smaller slice
bounds uses the periodicity argument in the accompanying note.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from check_profiles import eight, partners, profiles, require, words


def sign(x, n=182):
    return min(x % n, -x % n)


def steps(labels):
    return sum(1 << (d-1) for d in {sign(x, 14) for x in labels} if d)


def delta(points):
    return steps(x-y for x, y in combinations(points, 2))


def subsets(size):
    return {delta((0,)+s) for s in combinations(range(1, 14), size-1)}


# Bits 0..6 of a blocked mask stand for distances 1..7.
# Bits 0..13 of a centre mask stand for individual points 0..13.
# Each centre choice here is an allowed enlargement of the observed list.
FAMILIES = (
    (37, 90, [(p, q) for p in (8514, 320) for q in (128, 1168)], 6),
    (75, 60, [(p, q) for p in (0, 128, 1040, 1168) for q in (0, 320)
              if q or p >= 1000], 4),
)
FOUR_THREE = [(x, y) for x in sorted(subsets(4)) for y in sorted(subsets(3)) if not x & y]


@lru_cache(None)
def seven_possible(c, d):
    return any(not (x & c or y & d) or not (x & d or y & c) for x, y in FOUR_THREE)


def restrictions(w, colour):
    # Sites 13*j on the original word. Opposites use 42-j here.
    blocked = steps(j for j in range(1, 43) if w[j] == colour)
    good = []
    for i in range(1, 8):
        if sum(w[j] == colour == w[42-j] for j in range(i, 43, 14)) >= 2:
            good.extend([i, -i % 14])
    mask = sum(1 << i for i in set(good))
    return blocked, delta(set(good)), mask


def classify():
    counts = Counter()
    signatures = set()
    for w in words(last=1):
        c, dc, u = restrictions(w, 4)
        d, dd, v = restrictions(w, 8)
        zero = ((u | v) & ~(1 << 7)).bit_count()
        if not seven_possible(c | dd, d | dc):
            require(zero <= 4, "unexpected zero slice with joint bound six")
            counts["six"] += 1
            continue
        if zero == 0:
            counts["empty"] += 1
            continue
        signatures.add(tuple(sorted(((c, u), (d, v)))))
        for a, b, centers, cap in FAMILIES:
            if ((c & a == a and d & b == b and (u, v) in centers) or
                    (d & a == a and c & b == b and (v, u) in centers)):
                require(zero <= cap, "unexpected zero count")
                counts["covered"] += 1
                break
        else:
            raise ValueError(f"missing case {(c, d, u, v)}")
    require(counts == {"six": 51994, "empty": 680, "covered": 452}, "word census changed")
    require(len(signatures) == 28, "signature count changed")
    print("53,126 words. The remaining 452 words have 28 signatures.", flush=True)


def plans():
    classify()
    data = profiles(14, peak=8)
    # Regenerate the 60 ordered pairs in the small periodic case.
    eight()
    require(not list(partners(14, data, cap=7, origin=0)), "unexpected empty origin")
    for i, (c, d, centers, cap) in enumerate(FAMILIES):
        possible = [(a, b) for a, b, _ in partners(14, data, cap=7, origin=cap) if a[0] >= 8]
        for r in (2, 3, 5):
            rows = [(a, b) for a, b in possible if b[r-1] >= 8]
            require(len(rows) == ({2: 6439, 3: 199, 5: 375}, {2: 1275, 3: 0, 5: 25})[i][r],
                    "different population list")
            if rows:
                yield f"family-{i}-ratio-{r}", r, c, d, rows, centers



class Formula:
    def __init__(self):
        self.ids = {}
        self.clauses = []

    def var(self, *key):
        return self.ids.setdefault(key, len(self.ids)+1)

    def add(self, *lits):
        if not any(-x in lits for x in lits):
            self.clauses.append(tuple(dict.fromkeys(lits)))

    def at_most(self, xs, bound):
        if len(xs) <= bound:
            return
        group = len(self.ids)
        prev = []
        for i, x in enumerate(xs):
            row = [self.var("count", group, i, j) for j in range(min(i+1, bound))]
            self.add(-x, row[0])
            for j, v in enumerate(prev):
                self.add(-v, row[j])
                if j+1 == bound:
                    self.add(-x, -v)
                else:
                    self.add(-x, -v, row[j+1])
            prev = row

    def counts(self, xs, group):
        """Exact prefix counts. Return the predicates for at least 1..len(xs)."""
        prev = []
        for z, x in enumerate(xs):
            row = []
            for k in range(z+1):
                t = self.var("sum", group, z, k)
                row.append(t)
                # t iff a or (x and b), with missing a false and missing b true.
                a = prev[k] if k < z else None
                b = prev[k-1] if k else None
                if a:
                    self.add(-a, t)
                if b:
                    self.add(-x, -b, t)
                else:
                    self.add(-x, t)
                self.add(-t, x, *([a] if a else []))
                if b:
                    self.add(-t, b, *([a] if a else []))
            prev = row
        return prev

    def member(self, i, j):
        return self.var("g", i, j)

    def difference(self, i, j):
        return self.var("d", i, j)

    def global_clauses(self):
        g, d = self.member, self.difference
        labels, colours = range(1, 91), range(4)
        for j in labels:
            choices = [g(i, j) for i in range(5)]
            self.add(*choices)
            for a, b in combinations(choices, 2):
                self.add(-a, -b)
        self.at_most([g(4, j) for j in labels], 8)
        for i in colours:
            for j in labels:
                self.add(-g(i, j), -d(i, j))
            for a, b in combinations_with_replacement(labels, 2):
                for t in {sign(a+b), sign(a-b)} - {0}:
                    self.add(-g(i, a), -g(i, b), d(i, t))
                    if t != 91:
                        self.add(-g(i, a), -g(i, b), -g(i, t))
            # Even.from_differences
            self.add(*[-d(i, j) for j in range(2, 91, 2)])
        for j in range(1, 92):
            self.add(*[-d(i, j) for i in colours])
            if j == 91:
                continue
            # The five distinct points 0,j,2j,3j,4j cannot have all
            # their differences in three different difference sets.
            for other in colours:
                self.add(*[-d(i, sign(j*k)) for i in colours if i != other
                           for k in range(1, 5)])

    def slices(self, ratio, blocked_c, blocked_d, centers):
        g, d = self.member, self.difference
        for i, r in enumerate((1, ratio)):
            xs = [g(i, sign(x)) for x in range(r, 182, 13)]
            require(len(set(xs)) == 14, "unexpected collision in a nonzero coset")
            self.at_most([-x for x in xs], 6)
            for k in range(1, 8):
                self.add(d(i, 13*k))
        for i, mask in enumerate((blocked_c, blocked_d), 2):
            for k in range(1, 8):
                if mask & (1 << (k-1)):
                    self.add(-d(i, 13*k))
            for r in range(1, 7):
                self.at_most([g(i, sign(x)) for x in range(r, 182, 13)], 4)
        keep = []
        for z, pair in enumerate(centers):
            use = self.var("center", z)
            keep.append(use)
            for i, mask in enumerate(pair, 2):
                for h in range(1, 7):
                    x = g(i, 13*h)
                    self.add(-use, x if (mask >> h) & 1 else -x)
                # The centre mask also specifies whether 91 is good here.
                if mask & 128:
                    for h in range(1, 91):
                        q = 91-h
                        self.add(-use, -g(i, h), -g(i, q))
                        self.add(-use, -g(i, h), d(i, q))
                    self.add(-use, -d(i, 91))
        self.add(*keep)

    def populations(self, rows):
        require(rows, "empty population case")
        picks = []
        for i in (0, 1):
            choice = {p[i]: self.var("pick", i, p[i]) for p in rows}
            picks.append(choice)
            self.add(*choice.values())
            for r in range(1, 7):
                xs = [self.member(i, sign(x)) for x in range(r, 182, 13)]
                count = self.counts(xs, (i, r))
                which = [[] for _ in range(15)]
                for p, z in choice.items():
                    k = p[r-1]
                    which[k].append(z)
                    if k:
                        self.add(-z, count[k-1])
                    if k < 14:
                        self.add(-z, -count[k])
                for k in range(15):
                    self.add(*([-count[k-1]] if k else []),
                             *([count[k]] if k < 14 else []), *which[k])
                if not which[0]:
                    self.add(count[0])
                if len(which[0]) == len(choice):
                    self.add(-count[0])
        for i in (0, 1):
            allowed = {p: [] for p in picks[i]}
            for pair in rows:
                allowed[pair[i]].append(picks[1-i][pair[1-i]])
            for p, z in picks[i].items():
                self.add(-z, *allowed[p])

    def write(self, path):
        with path.open("w", encoding="ascii") as out:
            print("p cnf", len(self.ids), len(self.clauses), file=out)
            for c in self.clauses:
                print(*c, 0, file=out)


def build(plan, folder):
    name, ratio, c, d, rows, centers = plan
    formula = Formula()
    formula.global_clauses()
    formula.slices(ratio, c, d, centers)
    formula.populations(rows)
    cnf = folder / f"{name}.cnf"
    formula.write(cnf)
    return cnf



def cases():
    """Divide the largest case by the first population vector."""
    for plan in plans():
        name, r, c, d, rows, centers = plan
        if name != "family-0-ratio-2":
            yield plan
            continue
        keys = sorted({x for x, _ in rows})
        require(len(keys) == 161, "unexpected number of first populations")
        # Partition sizes only affect running time. One block is expensive
        # enough that it pays to assign a separate proof to each vector.
        seen = Counter()
        for i in range(0, len(keys), 15):
            stop = min(i+15, len(keys))
            width = 1 if i == 60 else 15
            for k in range(i, stop, width):
                block = set(keys[k:min(k+width, stop)])
                sub = [row for row in rows if row[0] in block]
                require(sub, "empty subproblem")
                seen.update(sub)
                yield f"{name}-start-{k}", r, c, d, sub, centers
        require(seen == Counter(rows), "missing or duplicated population pair")


def verify(cnf, proof, log):
    require(proof.is_file() and proof.stat().st_size > 0, f"missing proof for {cnf.stem}")
    p = subprocess.run(["drat-trim", str(cnf), str(proof)], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    log.write_bytes(p.stdout)
    require(p.returncode == 0 and b"s VERIFIED" in p.stdout.splitlines(),
            f"proof failed for {cnf.stem}")


def run(folder, jobs, solver):
    data = list(cases())
    require(len(data) == len({p[0] for p in data}) == 29, "incorrect proof partition")

    def solve(plan):
        cnf = build(plan, folder)
        proof = cnf.with_suffix(".drat")
        with cnf.with_suffix(".solver").open("wb") as out:
            status = subprocess.run([solver, str(cnf), str(proof)], stdout=out,
                                    stderr=subprocess.STDOUT)
        require(status.returncode == 20, f"{cnf.stem} was not excluded")
        verify(cnf, proof, cnf.with_suffix(".check"))
        print(f"{cnf.stem} verified on {len(plan[-2])} population pairs.", flush=True)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(solve, data))
    print("All 29 proofs passed. No two good colours reach eight in slices of order 14 "
          "when the endpoints are 010 and h <= 8.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    parser.add_argument("--solver", choices=("kissat", "cadical"), default="kissat")
    parser.add_argument("--keep", type=Path, help="new directory to retain clauses and proofs")
    args = parser.parse_args()
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
        run(args.keep.resolve(), args.jobs, args.solver)
    else:
        with TemporaryDirectory(prefix="order14-") as tmp:
            run(Path(tmp).resolve(), args.jobs, args.solver)


if __name__ == "__main__":
    main()
