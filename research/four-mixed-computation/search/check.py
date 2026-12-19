#!/usr/bin/env python3
"""Recompute the four-mark computation. Requires Python 3.10+ and a C++20 compiler.

Only the final report uses reference counts. They never guide a graph search.
With --inspect, validate existing logs without claiming to replay the proofs.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import combinations, zip_longest
import json
import os
from pathlib import Path
import subprocess
import tempfile

from supports import M, MID, Q, SEVEN, cores, fold, inputs, line, require, seven_images, signed, triangles

HERE = Path(__file__).resolve().parent
MODES = ("20", "21", "30", "31")
COUNTS = {"20": (107, 141192), "21": (248, 65200), "30": (47959, 47959),
          "31": (906884, 0)}
SWITCH = (SEVEN, (Q,))


def digest(path):
    h = sha256()
    with path.open("rb") as data:
        for block in iter(lambda: data.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def build(work):
    compiler = os.environ.get("CXX", "c++")
    for source in ("cores.cpp", "tens.cpp", "cyclic/cyclic.cpp"):
        exe = work / Path(source).stem
        subprocess.run([compiler, "-std=c++20", "-O3", "-Wall", "-Wextra", str(HERE / source),
                        "-o", str(exe)], check=True)


def execute(work, args, out, log, data=None):
    with (work / out).open("wb") as output, (work / log).open("wb") as report:
        command = [str(work / args[0]), *args[1:]]
        if data is None:
            subprocess.run(command, check=True, stdout=output, stderr=report)
        else:
            with (work / data).open("rb") as source:
                subprocess.run(command, check=True, stdin=source, stdout=output, stderr=report)


def run_mode(work, code):
    print(f"Computing cores {code}", flush=True)
    source = f"cores{code}"
    execute(work, ["cores", code], source, f"{source}.log")
    if code == "31":
        execute(work, ["tens"], "four.txt", "tens.log", source)
    else:
        with (work / f"cases{code}").open("w", encoding="ascii", newline="\n") as output:
            for i, j, classes in inputs(code, work / source):
                output.write(line(i, j, classes))
        print(f"Checking graph rows {code}", flush=True)
        execute(work, ["cyclic"], f"solve{code}", f"solve{code}.log", f"cases{code}")
    print(f"Finished mode {code}", flush=True)


def decode_result(row, i, j):
    where = f"row {i},{j}"
    fields = row.split()
    require(len(fields) == 7, f"malformed result for {where}")
    a, b, stage, calls, closures, maximum = map(int, fields[:6])
    require((a, b) == (i, j), f"wrong result key for {where}")
    require(0 <= stage <= 5 and min(calls, closures, maximum) >= 0, f"bad counts for {where}")
    require(fields[-1] == ("excluded" if stage else "open"), f"inconsistent status for {where}")
    require(maximum < M and (stage == 0 or maximum > 0), f"bad maximum for {where}")
    if stage in (1, 2, 3):
        require(calls == 0, f"unexpected branch calls for {where}")
    elif stage == 4:
        require(calls == 1, f"unexpected branch calls for {where}")
    elif stage == 5:
        require(calls > 1, f"missing branch calls for {where}")
    return stage


def check_graphs(work, code):
    """Validate the input and output streams against a fresh expansion."""
    reference = inputs(code, work / f"cores{code}")
    stages = Counter()
    needed = seven_images()
    hits = set()
    with (work / f"cases{code}").open(encoding="ascii") as source, \
            (work / f"solve{code}").open(encoding="ascii") as output:
        for rec, data, verdict in zip_longest(reference, source, output):
            require(rec is not None and data is not None and verdict is not None,
                    f"mode {code} has missing or extra lines")
            i, j, classes = rec
            require(data == line(i, j, classes), f"mode {code} corrupted graph input {i},{j}")
            stage = decode_result(verdict, i, j)
            if not stage:
                require(code == "30" and classes == SWITCH,
                        f"unresolved graph in mode {code} at {i},{j} with classes {classes}")
            if code == "20" and classes in needed:
                require(stage > 0, "unresolved replacement after endpoint switch")
                hits.add(classes)
            stages[stage] += 1
    require(sum(stages.values()) == COUNTS[code][1], f"mode {code} graph count changed")
    if code == "20":
        require(hits == needed, "missing order-seven replacement")
    if code == "30":
        require(stages[0] <= 1, "unexpected multiplicity for the switch")
    return {"graphs": sum(stages.values()), "stages": {str(i): stages[i] for i in range(6)},
            "input_sha256": digest(work / f"cases{code}"),
            "output_sha256": digest(work / f"solve{code}")}


def check_walk_row(record):
    """Check the actual cover and the two forced blue difference sets."""
    r, first, second = record.split("|")
    i, *red = map(int, r.split())
    require(i >= 0 and red == sorted(set(red)), "bad exceptional core key or order")
    require(all(1 <= a <= MID for a in red), "red step outside the circle")
    cover = {7, 28, 49, Q}
    require(cover.issubset(red), "missing step of the walk cover")
    outside = [d for d in signed(red) if fold(d) not in cover]
    require(all(fold(a - b) not in red for a, b in combinations(outside, 2)),
            "uncovered red link edge")
    seen = set(red)
    for raw in (first, second):
        blue = list(map(int, raw.split()))
        require(blue and blue == sorted(set(blue)), "bad blue certificate order or size")
        require(all(1 <= a <= MID for a in blue), "blue step outside the circle")
        require(seen.isdisjoint(blue), "overlapping certificates")
        require(not triangles(blue), "blue triangle in a certificate")
        seen.update(blue)
    return i, tuple(red)


def check_tens(work):
    header = (work / "tens.log").read_text(encoding="ascii").partition("\n")[0]
    require(header == "checked 906884 covers, 793489 with a red K4, 1249 allowing ten, "
            "zero allowing eleven, 4 needing the walk bound", "unexpected ten-set report")
    rows = {}
    for record in (work / "four.txt").read_text(encoding="ascii").splitlines():
        i, red = check_walk_row(record)
        require(i not in rows, "duplicate exceptional core")
        rows[i] = red
    require(len(rows) == 4, "unexpected number of exceptional cores")
    found = set()
    for i, red in enumerate(cores(work / "cores31")):
        if i in rows:
            require(red == rows[i], "incorrect exceptional core")
            found.add(i)
    require(found == set(rows), "unknown exceptional core")
    return {"red_K4": 793489, "ten_possible": 1249, "eleven_possible": 0,
            "walk_cases": len(rows), "walk_sha256": digest(work / "four.txt")}


def summary(work):
    report = {}
    for mode in MODES:
        path = work / f"cores{mode}"
        with path.open("rb") as data:
            n = sum(1 for _ in data)
        require(n == COUNTS[mode][0], f"mode {mode} red core count changed")
        row = {"cores": n, "cores_sha256": digest(path)}
        row.update(check_tens(work) if mode == "31" else check_graphs(work, mode))
        report[mode] = row
    return report


def compare(report):
    expected = json.loads((HERE / "expected.json").read_text(encoding="ascii"))
    if report != expected:
        differences = [f"{code}.{key}" for code, row in report.items()
                       for key, value in row.items() if expected.get(code, {}).get(key) != value]
        raise ValueError(f"report differs from the archived run at {differences}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    paths = parser.add_mutually_exclusive_group()
    paths.add_argument("--keep", type=Path, help="create a new directory for the replay artifacts")
    paths.add_argument("--inspect", type=Path, help="inspect existing files only, without a replay")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5),
                        help="independent modes to run concurrently")
    args = parser.parse_args()

    def run(work):
        build(work)
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(lambda code: run_mode(work, code), MODES))
        report = summary(work)
        print(json.dumps(report, indent=2))
        compare(report)
        print("All four modes passed the computational checks. The order-seven switch is covered.")

    if args.inspect is not None:
        report = summary(args.inspect)
        print(json.dumps(report, indent=2))
        compare(report)
        print("Logs match. No proof computation was rerun.")
    elif args.keep is not None:
        args.keep.mkdir(parents=True, exist_ok=False)
        run(args.keep.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="four-mixed-") as scratch:
            run(Path(scratch))


if __name__ == "__main__":
    main()
