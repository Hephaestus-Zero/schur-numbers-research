"""Reduce the 162-site multiplier test to the 161-site test for at most five splits."""

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from functools import reduce
from math import gcd
from operator import or_
from pathlib import Path

from replay import HERE, M, fold, replay, require


def oriented(package):
    source = (package / "five/filter.cpp").read_text()
    require(source.count("161") == 2 and source.count("i <= 80") == 1, "Filter version")
    changed = source.replace("161", "162").replace("i <= 80", "i <= 81")
    with tempfile.TemporaryDirectory() as tmp:
        cpp = Path(tmp) / "filter162.cpp"
        cpp.write_text(changed)
        binary = cpp.with_suffix("")
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                "-march=native",
                str(cpp),
                "-o",
                str(binary),
            ],
            check=True,
        )
        result = subprocess.run(
            [str(binary)], check=True, capture_output=True, text=True
        )
    print(result.stderr.strip(), flush=True)
    rows = [list(map(int, row.split())) for row in result.stdout.splitlines()]
    require(
        len(rows) == 31915 and sum(r[-1].bit_count() for r in rows) == 95939,
        "Filter count",
    )
    return rows


def extra_cases(package):
    for row in (HERE / "threshold.sha256").read_text().splitlines():
        expected, path = row.split()
        require(
            hashlib.sha256((package / path).read_bytes()).hexdigest() == expected, path
        )
    sys.path[:0] = [str(package / "src"), str(package / "five")]
    from aligned import exact
    from reduce import canonical, potential, pullbacks, sum_free, triangle
    from residual import partitions

    full, old = pullbacks()
    new = old.copy()
    slopes = [u for u in range(1, 274) if M // gcd(M, u) > 161]
    require(len(slopes) == 180 and all(M // gcd(M, u) > 162 for u in slopes), "Slopes")
    for i, u in enumerate(slopes):
        for a in range(1, 82):
            t = triangle(a * u, (162 - a) * u)
            new[t] = new.get(t, 0) | (1 << i)
    keys = set()
    count = 0
    for *ds, mask in oriented(package):
        for choice in range(32):
            if not (mask >> choice) & 1:
                continue
            # If the opposite endpoint also avoided L then flipping just
            # this one coordinate would give another valid selection.
            forced = {M} | {
                d if (choice >> j) & 1 else M - d
                for j, d in enumerate(ds)
                if not (mask >> (choice ^ (1 << j))) & 1
            }
            if not sum_free(forced):
                continue
            cand = potential(ds, choice)
            if all(new.get(t, 0) == old.get(t, 0) for t in cand):
                continue
            for ts in exact(cand, full, new):
                if reduce(or_, (old.get(t, 0) for t in ts), 0) != full:
                    keys.add(canonical(ts))
                    count += 1
    table = []
    for ts in sorted(keys):
        for groups in partitions(ts):
            core = tuple(tuple(sorted({fold(x) for x in g})) for g in groups if g)
            table.append((core, ()))
    print(
        count,
        "additional occurrences,",
        len(keys),
        "type sets,",
        len(table),
        "partitions",
        flush=True,
    )
    require(
        (count, len(keys), len(table)) == (4334, 386, 504), "Unexpected partition count"
    )
    return table


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    root = args.package.resolve()
    require(
        not replay(root, args.jobs, extra_cases(root)), "Additional cases left open"
    )
    print("All additional cases excluded.")
