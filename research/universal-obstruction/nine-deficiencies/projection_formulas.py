#!/usr/bin/env python3
"""Reconstruct the projected five-label DIMACS input directly from the census.

A, B are the translated pair. C, D are the remaining nonspecial hues.
Keep the original variable numbering for byte-for-byte comparison with
the inputs to the proof checker. A matching digest checks the encoding
used in a run. Soundness of the projection also needs the stated rules.
"""

from argparse import ArgumentParser
from functools import cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from runpy import run_path


ROOT = Path(__file__).resolve().parent
LEDGER = run_path(str(ROOT / "check.py"))
fold = LEDGER["fold"]
require = LEDGER["require"]
HUES = range(4)
NONCENTRAL = range(1, 91)
LABELS = range(1, 92)


def good(i, hue):
    return 4 * (i - 1) + hue + 1


def marker(i, hue):
    return 360 + 4 * (i - 1) + hue + 1


def deficient(i):
    return 724 + i


class Formula:
    def __init__(self, top=814, clauses=()):
        self.top = top
        self.clauses = set(clauses)

    def allocate(self, count):
        self.top += count
        return range(self.top - count + 1, self.top + 1)

    def add(self, *row):
        self.clauses.add(tuple(sorted(set(row))))

    def exactly_one(self, bits):
        self.add(*bits)
        for x, y in combinations(bits, 2):
            self.add(-x, -y)

    def at_most(self, bits, bound):
        # If j positions are set in a prefix, its j-th flag must hold.
        # A repeated variable counts once for each occurrence in the list.
        previous = ()
        for bit in bits:
            current = self.allocate(bound)
            self.add(-bit, current[0])
            for j, flag in enumerate(previous):
                self.add(-flag, current[j])
                self.add(-flag, -bit, *current[j+1:j+2])
            previous = current

    def at_least(self, bits, bound):
        # A claimed count must already hold, or use the last bit.
        previous = ()
        for bit in bits:
            current = self.allocate(min(bound, len(previous) + 1))
            for j, flag in enumerate(current):
                self.add(-flag, *previous[j:j+1], bit)
                if j:
                    self.add(-flag, *previous[j:j+1], previous[j-1])
            previous = current
        self.add(previous[-1])

    def dimacs(self):
        lines = [f"p cnf {self.top} {len(self.clauses)}\n"]
        for row in sorted(self.clauses):
            lines.append(" ".join(map(str, row)) + " 0\n")
        return "".join(lines).encode("ascii")


@cache
def common():
    f = Formula()
    for i in LABELS:
        f.exactly_one([marker(i, c) for c in HUES])
    for i in NONCENTRAL:
        f.exactly_one([deficient(i)] + [good(i, c) for c in HUES])
        for c in HUES:
            f.add(-good(i, c), marker(i, c))
    f.at_most([deficient(i) for i in NONCENTRAL], 9)
    f.at_most([deficient(i) for i in NONCENTRAL if i % 2], 3)
    # Folded sums and differences cover both signs, including doubling.
    for i in NONCENTRAL:
        for j in range(i, 91):
            for gap in {fold(i+j), j-i} - {0}:
                for c in HUES:
                    f.add(-good(i, c), -good(j, c), -marker(gap, c))
    return f.top, frozenset(f.clauses)


def shape_constraints(f, sites, words, gaps):
    translates = [tuple((x+t) % 182 for x in sites) for t in range(182)]
    eligible = [row for row in translates if all(y % 91 for y in row)]
    starts = [f.allocate(len(eligible)) for _ in range(2)]
    for c, choices in enumerate(starts):
        f.add(*choices)
        for j, (selected, row) in enumerate(zip(choices, eligible, strict=True)):
            for x in row:
                f.add(-selected, good(fold(x), c))
            for label in {fold(x+y) for x in row for y in row} - {0}:
                f.add(-selected, -marker(label, c))
            if c == 0:
                # Swap A with B to put the first translate before the second.
                for other in starts[1][:j+1]:
                    f.add(-selected, -other)
    for i in gaps:
        for c in (0, 1):
            f.add(-marker(i, c))
    for row in translates:
        for c in (2, 3):
            f.at_most([good(fold(y), c) for y in row if y % 91], 4)

    options = f.allocate(len(words))
    f.add(*options)
    for option, word in zip(options, words, strict=True):
        for i in gaps:
            digit = word[i-1]
            c = 3 if digit in "25" else 2
            if digit in "12":
                f.add(-option, good(i, c))
            else:
                f.add(-option, marker(i, c))
                if i != 91:
                    f.add(-option, deficient(i))
    return starts, options


def palettes(f, gaps):
    available = f.allocate(90)
    for i, flag in zip(NONCENTRAL, available, strict=True):
        f.add(-deficient(i), marker(i, 0), marker(i, 1), flag)
    f.at_most(available, 5)

    # A flagged hue is absent on every lift of the label.
    banned = {i: f.allocate(4) for i in LABELS}
    for i in gaps:
        f.add(banned[i][0])
        f.add(banned[i][1])
    for i in NONCENTRAL:
        for j in range(i, 91):
            for label in {fold(i+j), j-i} - {0}:
                for c in HUES:
                    f.add(-good(i, c), -good(j, c), banned[label][c])
    restricted = {i: f.allocate(4) for i in LABELS}
    for i in LABELS:
        for c in HUES:
            f.add(-banned[i][c], -marker(i, c))
            f.add(*(-banned[i][d] for d in HUES if d != c), restricted[i][c])
    # Include the antipode in the palette test but keep it out of the budget.
    for a, b in combinations(LABELS, 2):
        diagonals = {fold(a+b), b-a}
        for c in HUES:
            condition = [-restricted[i][c] for i in diagonals | {a, b}]
            for i in diagonals - {91}:
                f.add(*condition, deficient(i))


def build(sites, words, tighten=False):
    f = Formula(*common())
    gaps = {fold(x-y) for x, y in combinations(sites, 2)}
    starts, options = shape_constraints(f, sites, words, gaps)
    palettes(f, gaps)
    if tighten:
        for choices in [*starts, options]:
            f.exactly_one(choices)
        f.at_least([deficient(i) for i in NONCENTRAL], 9)
        for option, word in zip(options, words, strict=True):
            fixed = {i for i in gaps - {91} if word[i-1] in "45"}
            odd = sum(i % 2 for i in fixed)
            for i in set(NONCENTRAL) - gaps:
                if len(fixed) == 5:
                    f.add(-option, -deficient(i), marker(i, 0), marker(i, 1))
                if odd == 3 and i % 2:
                    f.add(-option, -deficient(i))
    return f


def main():
    parser = ArgumentParser(description=__doc__)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--sample", action="store_true",
                           help="check a proof and a timeout in each group")
    selection.add_argument("--key", help="check a single shape by unique key prefix")
    parser.add_argument("--out", type=Path, help="write the matched DIMACS files (requires --key)")
    args = parser.parse_args()
    if args.out and not args.key:
        parser.error("--out requires --key")
    panel = LEDGER["read_five_census"]()
    if args.key:
        matches = [k for k in panel if k.startswith(args.key)]
        require(len(matches) == 1, "expected a unique shape key")
    checked = 0
    for stem, total in (("projection-pilot", 48), ("fast", 1173), ("tighten-retry", 10)):
        name = ROOT / ("nine-five-" + stem)
        meta = {k: tuple(map(int, counts)) for k, *counts in
                map(str.split, name.with_suffix(".meta").read_text().splitlines())}
        rows = [s.split() for s in name.with_suffix(".out").read_text().splitlines()]
        require(len(meta) == len(rows) == total and set(meta) == {r[0] for r in rows},
                f"{stem} input keys")
        if args.sample:
            rows = [next(row for row in rows if row[1] == status)
                    for status in ("VERIFIED", "UNKNOWN")]
        if args.key:
            rows = [row for row in rows if row[0] == matches[0]]
        for key, _, expected, *_ in rows:
            sites, _, words = panel[key]
            f = build(sites, words, tighten=stem == "tighten-retry")
            require((len(words), f.top, len(f.clauses)) == meta[key], f"{stem} dimensions {key}")
            data = f.dimacs()
            require(sha256(data).hexdigest() == expected, f"{stem} DIMACS hash {key}")
            if args.out:
                args.out.mkdir(parents=True, exist_ok=True)
                with (args.out / f"{key}.{stem}.cnf").open("xb") as out:
                    out.write(data)
            checked += 1
        print(f"{stem}: verified {len(rows)} formula hashes", flush=True)
    require(checked, "no projection receipt for the supplied key")


if __name__ == "__main__":
    main()
