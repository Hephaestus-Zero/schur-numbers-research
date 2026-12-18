"""Compare the 162-site support masks, type sets and graph inputs independently."""

import argparse
import os
import subprocess
import tempfile
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

from threshold import HERE, extra_cases, oriented, require


def triangles(group):
    """Read all triangles induced by one colour block on its signed lifts."""
    result = set()
    for a, b in combinations_with_replacement(group, 2):
        for z in (a + b, abs(a - b)):
            d = min(z, 546 - z)
            if d in group:
                result.add(tuple(sorted((a, b, d))))
    return result


def induced(groups):
    return tuple(sorted(set().union(*(triangles(g) for g in groups))))


def partitions(ts):
    """Try all assignments on the components and deduplicate colour names."""
    components = []
    for t in ts:
        new = set(t)
        for other in components.copy():
            if new & other:
                new |= other
                components.remove(other)
        components.append(new)
    n = len(components)
    require(1 <= n <= 5, "component count")
    seen = set()
    for assignment in product(range(n), repeat=n):
        if set(assignment) != set(range(max(assignment) + 1)):
            continue
        groups = [set() for _ in range(max(assignment) + 1)]
        for colour, component in zip(assignment, components, strict=True):
            groups[colour].update(component)
        if induced(groups) == ts:
            seen.add(tuple(sorted(tuple(sorted(group)) for group in groups)))
    require(seen, "no exact colour partitions")
    return seen


def independent_keys(rows):
    stream = "".join(" ".join(map(str, row)) + "\n" for row in rows)
    with tempfile.TemporaryDirectory() as tmp:
        binary = Path(tmp) / "check-162"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                "-march=native",
                str(HERE / "check-162.cpp"),
                "-o",
                str(binary),
            ],
            check=True,
        )
        output = subprocess.run(
            [str(binary)], input=stream, stdout=subprocess.PIPE, text=True, check=True
        ).stdout
    keys = set()
    for line in output.splitlines():
        size, *labels = map(int, line.split())
        require(3 * size == len(labels), "malformed type set")
        ts = tuple(tuple(labels[k : k + 3]) for k in range(0, len(labels), 3))
        require(ts and ts not in keys, "empty or repeated type set")
        keys.add(ts)
    require(len(keys) == 386, "type count")
    return keys


def audit(package):
    # extra_cases verifies the pinned sources before compiling the filter.
    # Run the filter again to compare every individual support mask.
    table = extra_cases(package)
    keys = independent_keys(oriented(package))
    actual = Counter((induced(groups), tuple(sorted(groups))) for groups, _ in table)
    expected = Counter((ts, groups) for ts in keys for groups in partitions(ts))
    require(expected == actual and sum(expected.values()) == 504, "graph inputs differ")
    print("Matched every support mask, all 386 canonical type sets and all 504 partitions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("package", type=Path)
    audit(parser.parse_args().package.resolve())
