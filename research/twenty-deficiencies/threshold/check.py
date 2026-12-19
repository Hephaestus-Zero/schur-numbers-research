#!/usr/bin/env python3
"""Generate the catalogue, verify the large complements and check every pair.

Run with --independent for a second catalogue search. Counts and digests
are regression checks only. None is read as a table of exclusions.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "residues"
sys.path.insert(0, str(BASE))
from catalogue import (PATTERNS, canonical, check_roots, least_overlap, lifts, mask,
                       outside_bound, parse_row, require, rotate)

DIGEST = "a9fba6c34ff6d37c4b9c93b4470362d9990b2be034ea590e800302f76431b09f"
SETS = {20: 6542961, 21: 1767132, 22: 419778, 23: 106422, 24: 64110, 25: 20358,
        26: 10308, 27: 2928, 28: 1587, 29: 252, 30: 180, 31: 6, 32: 3, 45: 1}
KEYS = ("first pairs room peaks extensions sizes partial cliques mod14 mod26 listed unions "
        "small expanded triple-nodes weights ambiguous branches depth unresolved").split()


def compile_program(source, directory):
    output = directory / source.stem
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
                    "-DINCLUDE_TWENTY", str(source), "-o", str(output)], check=True)
    return output


def generate(source, directory):
    exe = compile_program(source, directory)
    path = directory / (source.stem + ".txt")
    with path.open("wb") as out:
        subprocess.run([str(exe)], check=True, stdout=out)
    return path


def check_order(path, other=None):
    lines = sorted(path.read_bytes().splitlines(keepends=True))
    require(len(lines) == 1226832, "incomplete catalogue")
    if other is not None:
        require(lines == sorted(other.read_bytes().splitlines(keepends=True)),
                "catalogues disagree before unit reduction")
        print("The two catalogues agree before unit reduction.", flush=True)
    require(sha256(b"".join(lines)).hexdigest() == DIGEST, "catalogue digest changed")


def check_complements(stream):
    """Check all raw rows and both choices for the self-opposite point."""
    check_roots()
    seen, good = set(), set()
    for line in stream:
        word, sites = parse_row(line, minimum=20)
        require(word not in seen, "duplicate row")
        seen.add(word)
        # A set of at least 58 residues has at least 58 even after
        # dropping 91, because all other members arrive in sign pairs.
        if len(sites) < 58:
            continue
        for z in (sites, sites | {91}):
            bits = mask(z)
            if any(bits & rotate(bits, d) for d in z):
                continue
            if least_overlap(bits) >= 4:
                good.add(canonical(z))
    require(len(seen) == 1226832, "invalid row count")
    known = set()
    bounds = []
    for modulus, items, expected in PATTERNS:
        z = lifts(modulus, items)
        if len(z) < 58:
            continue
        known.add(canonical(z))
        price = outside_bound(modulus, items)
        require(price == expected and price < 40*(98-len(z)), "insufficient cover")
        bounds.append((len(z), price, 40*(98-len(z))))
    require(good == known and len(known) == 2, "uncovered large complement")
    return bounds


def parse_summary(data, target, shard, jobs):
    lines = data.splitlines()
    orbits = 2805 if target == 70 else 5768
    prefix = [f"first orbits {orbits}", *(f"sets {n} {k}" for n, k in SETS.items()),
              f"shard {shard} of {jobs} target {target}"]
    require(lines[:len(prefix)] == prefix, "wrong input size or shard")
    fields = [line.split() for line in lines[len(prefix):]]
    require(all(len(p) == 2 for p in fields) and [p[0] for p in fields] == KEYS,
            "truncated or unexpected report")
    row = {k: int(v) for k, v in fields}
    require(min(row.values()) >= 0 and row["unresolved"] == 0, "unfinished checks")
    require(row["first"] == len(range(shard, orbits, jobs)), "missing first orbit")
    require(row["partial"] == sum(row[k] for k in ("cliques", "mod14", "mod26", "listed", "small")),
            "lost size rows")
    require(row["expanded"] <= row["small"] and row["ambiguous"] <= row["branches"],
            "impossible summary")
    return row


def run(directory, target, jobs, independent):
    data = generate(BASE / "parity.cpp", directory)
    other = None
    if independent:
        other = generate(HERE.parent / "tests" / "check_residue_catalogue.cpp", directory)
    check_order(data, other)
    with data.open() as stream:
        print("Large complements (size, upper, required)", check_complements(stream), flush=True)
    exe = compile_program(HERE / "check.cpp", directory)

    def check_shard(i):
        path = directory / f"part-{i}.txt"
        with data.open("rb") as source, path.open("wb") as out:
            subprocess.run([str(exe), str(target), str(i), str(jobs)],
                           stdin=source, stdout=out, check=True)
        row = parse_summary(path.read_text(encoding="ascii"), target, i, jobs)
        print(f"Part {i + 1} of {jobs} passed.", flush=True)
        return row

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        parts = list(pool.map(check_shard, range(jobs)))
    result = {k: (max if k == "depth" else sum)(p[k] for p in parts) for k in KEYS}
    print(json.dumps(result, indent=2), flush=True)
    reference = HERE / f"expected-{target}.json"
    if reference.exists():
        require(result == json.loads(reference.read_text()), "unexpected final counts")
    print(f"All {target}-sign cases excluded. The computed noncentral deficit is at least "
          f"{91 - target} when neither 182 nor 364 has the colour of 546.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--signs", type=int, choices=(69, 70), default=70)
    p.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    p.add_argument("--independent", action="store_true")
    p.add_argument("--keep", type=Path, help="create a new directory to preserve all outputs")
    args = p.parse_args()
    if args.keep:
        args.keep.mkdir(exist_ok=False, parents=True)
        run(args.keep.resolve(), args.signs, args.jobs, args.independent)
    else:
        with TemporaryDirectory(prefix="schur-threshold-") as tmp:
            run(Path(tmp), args.signs, args.jobs, args.independent)


if __name__ == "__main__":
    main()
