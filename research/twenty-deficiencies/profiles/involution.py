#!/usr/bin/env python3
"""Exclude 12 or more points in a good intersection at shift 91.

Run from any directory. The finite computation requires Python and a
C++20 compiler with unsigned 128-bit integers, no external solver.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations, product
from math import gcd
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def require(value, reason):
    if not value:
        raise ValueError(reason)


def sign(x, m):
    return min(x % m, -x % m)


def supports(chosen=(1,), blocked=frozenset((1, 2, 45))):
    """Six signs with sum-free union modulo 91, including the sign of 1."""
    if len(chosen) == 6:
        yield chosen
        return
    for i in range(chosen[-1]+1, 46):
        if i not in blocked:
            new = {i, sign(2*i, 91), sign(46*i, 91)}
            for j in chosen:
                new.update((sign(i+j, 91), sign(i-j, 91)))
            yield from supports(chosen+(i,), blocked | new)


def canonical(p):
    # Each unit image containing the sign of 1 takes some unit of p to +/-1.
    # The two multipliers of opposite signs induce the same permutation.
    for i in p[1:]:
        if gcd(i, 91) == 1:
            u = pow(i, -1, 91)
            image = sorted(sign(u*j, 91) for j in p)
            if image[::-1] < list(reversed(p)):
                return False
    return True


def lifts(p):
    # Exchange the distinguished colours to realize 1, not its other lift.
    for bits in product((0, 91), repeat=5):
        yield (1,) + tuple(i+b for i, b in zip(p[1:], bits))


def capacity(x):
    """Maximum number of edges covered by eight distinct difference labels."""
    w = [0]*92
    for i in x:
        w[sign(2*i, 182)] += 1
    for a, b in combinations(x, 2):
        w[sign(a-b, 182)] += 2
        w[sign(a+b, 182)] += 2
    require(w[0] == w[91] == 0, "lift collision")
    return sum(sorted(w)[-8:])


def generate(path):
    raw = reduced = lifted = needed = 0
    digest = sha256()
    with path.open("wb") as output:
        for p in supports():
            raw += 1
            if not canonical(p):
                continue
            reduced += 1
            for x in lifts(p):
                lifted += 1
                if capacity(x) < 26:
                    continue
                row = (" ".join(map(str, x))+"\n").encode("ascii")
                output.write(row)
                digest.update(row)
                needed += 1
    print(f"{raw:,} supports, {reduced:,} orbits, {lifted:,} lifts, {needed:,} cases.",
          flush=True)
    require((raw, reduced, lifted, needed) == (166009, 34582, 1106624, 554204),
            "different support census")
    require(digest.hexdigest() == "e208d9901957a40ae7c5cba0abd88471697182110a249789cbaacf0501a461b6",
            "unexpected list of normalized lifts")
    return needed



def split(path, jobs, total):
    parts = [path.with_name(f"input-{i}.txt") for i in range(jobs)]
    streams = [p.open("wb") for p in parts]
    counts = [0]*jobs
    try:
        with path.open("rb") as data:
            for index, row in enumerate(data):
                i = index % jobs
                streams[i].write(row)
                counts[i] += 1
    finally:
        for stream in streams:
            stream.close()
    require(sum(counts) == total and min(counts) > 0, "missing rows in split")
    return list(zip(parts, counts))


def replay(exe, source, total, budget):
    """Retry every incomplete row on the full input, with no search limit."""
    stem = source.stem
    residual = source.with_name(f"{stem}-open.txt")
    report = source.with_name(f"{stem}.log")
    with source.open("rb") as data, residual.open("wb") as out, report.open("wb") as log:
        status = subprocess.run([str(exe), str(budget)], stdin=data, stdout=out, stderr=log)
    log = report.read_text(encoding="ascii")
    require(status.returncode in (0, 2), f"{stem} failed, {log[-400:]}")
    summary = log.splitlines()[-1].split()
    require(summary[::2] == ["total", "open", "partial", "leaves", "nodes"],
            f"invalid report for {stem}")
    count, pending, partial, leaves, nodes = map(int, summary[1::2])
    rows = residual.read_bytes().splitlines()
    require(count == total and min(pending, partial, leaves, nodes) >= 0, "invalid counts")
    require(len(rows) == pending and status.returncode == (2 if pending else 0),
            "wrong number of returned rows")
    if pending:
        require(budget > 0, f"unresolved lift in {stem}, first row {rows[0]!r}")
        want = set(rows)
        require(len(want) == pending and want <= set(source.read_bytes().splitlines()),
                "unexpected residual rows")
        print(f"{stem} retries {pending} full cases.", flush=True)
        extra = replay(exe, residual, pending, 0)
        partial += extra[1]
        leaves += extra[2]
        nodes += extra[3]
    return pending, partial, leaves, nodes


def run(directory, jobs):
    path = directory / "lifts.txt"
    exe = directory / "involution"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
                    str(HERE / "involution.cpp"), "-o", str(exe)], check=True)
    total = generate(path)
    parts = split(path, jobs, total)

    def solve(part):
        source, count = part
        row = replay(exe, source, count, 300000)
        print(f"{source.stem} passed on {count:,} cases.", flush=True)
        return row

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        reports = list(pool.map(solve, parts))
    result = tuple(map(sum, zip(*reports)))
    print("Retries, partial assignments, leaves and extension nodes", result, flush=True)
    print("All lifts excluded. The intersection at 91 has size at most 10 when h <= 8.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, choices=range(1, 17), default=1)
    parser.add_argument("--keep", type=Path, help="new directory for inputs and logs")
    args = parser.parse_args()
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
        run(args.keep.resolve(), args.jobs)
    else:
        with TemporaryDirectory(prefix="involution-") as tmp:
            run(Path(tmp).resolve(), args.jobs)


if __name__ == "__main__":
    main()
