#!/usr/bin/env python3
"""Check the six-cross receipt and optionally replay the ordinary restrictions."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parent
UNITS = tuple(u for u in range(1, 91) if gcd(u, 182) == 1)
SUFFIXES = ("cnf", "drat", "control", "sat")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fold(step):
    return min(step % 182, (-step) % 182)


def bans(labels):
    signed = labels | {-label for label in labels}
    return {fold(x + y) for x, y in product(signed, repeat=2)}


def read_receipt():
    source = (ROOT / "six-cross.out").read_bytes()
    require(sha256(source).hexdigest() ==
            "dbdb3956d3119a35b22ede07fecd97e1421e8f46f9fa53f1ea53c0b415397045",
            "enumeration output hash")
    expected_keys = set()
    mask_images = set()
    multiplicities = Counter()
    signatures = []
    for line in source.decode("ascii").splitlines():
        if not line.startswith("sig "):
            continue
        _, count, *columns = line.split()
        parts = tuple(set(map(int, column.rstrip(",").split(",")))
                      for column in columns)
        exceptional, c, d = parts
        gaps = exceptional | c | d
        require(all(1 <= gap <= 91 for gap in gaps), "label range")
        require(len(gaps) == sum(map(len, parts)), "label partition")
        require(91 not in c | d, "antipodal good label")
        mask = exceptional - {91}
        require(len(mask) in (5, 6) and sum(gap % 2 for gap in mask) <= 3,
                "availability and parity")
        c_bans, d_bans = bans(c), bans(d)
        require(not (c & c_bans or d & d_bans or gaps & c_bans & d_bans),
                "two-good restrictions")
        images = set()
        masks = set()
        for unit in UNITS:
            f, g, h = (frozenset(fold(unit * x) for x in part) for part in parts)
            images.add((f, frozenset((g, h))))
            masks.add(f - {91})
        require(images.isdisjoint(expected_keys), "repeated signature orbit")
        expected_keys.update(images)
        mask_images.add(min(tuple(sorted(image)) for image in masks))
        require(int(count) > 0, "multiplicity")
        multiplicities[len(mask)] += int(count)
        signatures.append(parts)
    require((len(UNITS), len(signatures), len(mask_images)) == (36, 34, 17),
            "signature totals")
    require(multiplicities == {5: 6, 6: 166}, "record multiplicities")

    receipt = (ROOT / "six-cross.sha256").read_bytes()
    require(sha256(receipt).hexdigest() ==
            "e015c0ec250ab90d9139beb30892cda707ab91745295e57674b25ac001db68c2",
            "original proof receipt hash")
    expected_names = [f"sig-{i:02}.{suffix}" for i in range(34) for suffix in SUFFIXES]
    hashes = {}
    for line, name in zip(receipt.decode("ascii").splitlines(), expected_names,
                          strict=True):
        digest, filename = line.split()
        require(filename == name and re.fullmatch("[0-9a-f]{64}", digest), "proof receipt row")
        hashes[filename] = digest
    return signatures, hashes


def formula(signature, control):
    next_variable = len(UNITS) + 1
    clauses = [tuple(range(1, next_variable))]
    for selector, unit in enumerate(UNITS, 1):
        exceptional, c, d = ({fold(unit * x) for x in part} for part in signature)
        gaps = exceptional | c | d
        palette = {gap: set(range(6 if control else 4)) for gap in gaps}
        for hue, good in ((2, c), (3, d)):
            for gap in gaps & bans(good):
                palette[gap].remove(hue)
        domains = {182: {0, 1}, 364: {0, 1}, 546: {0}}
        domains.update({x: palette[fold(x)] for x in range(1, 546) if fold(x) in gaps})
        sites = sorted(domains)
        variables = {}
        for z in sites:
            for hue in sorted(domains[z]):
                variables[z, hue] = next_variable
                next_variable += 1
            colours = [variables[z, hue] for hue in sorted(domains[z])]
            clauses.append((-selector, *colours))
            clauses.extend((-a, -b) for a, b in combinations(colours, 2))
            for x in sites:
                y = z - x
                if x > y:
                    break
                if y in domains:
                    for hue in sorted(domains[x] & domains[y] & domains[z]):
                        clauses.append((-variables[z, hue], -variables[x, hue], -variables[y, hue]))
        for gap in sorted(c | d):
            hue = 2 if gap in c else 3
            positive = [gap + j * 182 for j in range(3)]
            for x, y in combinations(positive, 2):
                for a, b in product((x, 546 - x), (y, 546 - y)):
                    clauses.append((-selector, variables[a, hue], variables[b, hue]))

    header = f"p cnf {next_variable - 1} {len(clauses)}\n"
    body = "".join(" ".join(map(str, clause)) + " 0\n" for clause in clauses)
    return (header + body).encode("ascii"), clauses


def replay(paths, control_clauses):
    cnf, proof, control, model = paths
    sat = subprocess.run(["cadical", "-q", control], capture_output=True, timeout=60)
    lines = sat.stdout.splitlines()
    require(sat.returncode == 10 and b"s SATISFIABLE" in lines, f"control {control.name}")
    truth = {int(x) for row in lines if row.startswith(b"v ")
             for x in row.split()[1:] if x != b"0"}
    require(not any(-x in truth for x in truth), f"contradictory model {control.name}")
    require(all(any(x in truth for x in clause) for clause in control_clauses),
            f"false clause in {control.name}")
    model.write_bytes(sat.stdout)

    unsat = subprocess.run(["cadical", "-q", cnf, proof], capture_output=True, timeout=60)
    require(unsat.returncode == 20 and b"s UNSATISFIABLE" in unsat.stdout.splitlines(),
            f"solver result {cnf.name}")
    checked = subprocess.run(["drat-trim", cnf, proof], capture_output=True, timeout=60)
    require(checked.returncode == 0 and b"s VERIFIED" in checked.stdout.splitlines(),
            f"proof check {cnf.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formulas", action="store_true", help="regenerate both formulas per signature")
    parser.add_argument("--replay", type=Path, metavar="DIRECTORY",
                        help="write and verify new proofs and control models in a new directory")
    args = parser.parse_args()
    signatures, hashes = read_receipt()
    print("34 signature orbits, 172 records by multiplicity, 17 mask orbits")
    if args.replay:
        args.replay.mkdir()
    if not (args.formulas or args.replay):
        return
    for i, signature in enumerate(signatures):
        names = [f"sig-{i:02}.{suffix}" for suffix in SUFFIXES]
        for relaxed, name in ((False, names[0]), (True, names[2])):
            data, clauses = formula(signature, relaxed)
            require(sha256(data).hexdigest() == hashes[name], f"formula hash {name}")
            if args.replay:
                (args.replay / name).write_bytes(data)
        if args.replay:
            replay([args.replay / name for name in names], clauses)
    print("68 original formula hashes verified")
    if args.replay:
        print("34 fresh DRAT proofs verified and 34 control models checked")


if __name__ == "__main__":
    main()
