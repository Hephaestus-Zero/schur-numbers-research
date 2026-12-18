"""Reproduce the two tables of ClassicalSchur.CoverEight545.

Run uv run python hints.py to check the Lean file, or add --emit to write
the declarations to stdout. No external dependencies. The Lean checker
verifies the tables directly and does not trust this search.
"""
import argparse
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "independent-site-family/packing3072" / "products.txt"
LEAN = HERE.parents[1] / "lean/ClassicalSchur/CoverEight545.lean"
ROWS = (0, 1, 2, 4, 5, 35, 46, 89, 99, 101, 102, 136, 163, 291, 324,
        378, 846, 1049, 1195, 1229, 1230, 1231, 1880, 2516)
SITES = range(1, 274)
ALL = (1 << 274) - 2


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def word_rows(line):
    """The unequal-endpoint tie breaking in covers.cpp, indices 1..273."""
    domains = [0, *bytes.fromhex(line)]
    assert len(domains) == 546 and all(0 < d < 64 for d in domains[1:])
    word = [d & -d for d in domains]
    for i in range(1, 273):
        if word[i] == word[546 - i]:
            for j in (546 - i, i):
                other = domains[j] ^ word[j]
                if other:
                    word[j] = other & -other
                    break
    assert all(word[a] != word[b] or word[a] != word[a + b]
               for a in range(1, 546) for b in range(a, 546 - a))
    return [sum(1 << i for i in SITES if word[i] == word[546 - i] == 1 << c)
            for c in range(6)]


def tables():
    lines = SOURCE.read_text().splitlines()
    groups = [word_rows(lines[j]) for j in ROWS]
    rows = [r for group in groups for r in group]
    # For each word, omit one colour. A selected triple cannot miss
    # all five remaining rows since only four further picks are possible.
    missed = [ALL ^ (sum(group) ^ r) for group in groups for r in group]
    forbidden = [0] + [sum(1 << j for j, m in enumerate(missed) if m >> x & 1)
                       for x in SITES]

    @cache
    def third(x, y):
        valid = ALL
        for j in members(forbidden[x] & forbidden[y]):
            valid &= ~missed[j]
        return valid | (1 << x) | (1 << y)

    # Initially two distinct picks cannot both be wasted on any word.
    neighbors = [0] + [ALL ^ (1 << x) for x in SITES]
    for group in groups:
        wasted = ALL ^ sum(group)
        for x in members(wasted):
            neighbors[x] &= ~wasted

    def hits(mask):
        return all(mask & r for r in rows)

    for _ in range(10):
        for x in SITES:
            neighbors[x] |= 1 << x
        live = sum(1 << x for x in SITES if hits(neighbors[x]))
        neighbors = [n & live if live >> x & 1 else 0 for x, n in enumerate(neighbors)]

    # An edge survives a sweep only if each requirement has a compatible
    # third pick. Allow an endpoint itself to serve as the third pick.
    levels = [neighbors]
    for _ in range(2):
        previous = levels[-1]
        following = [0] + [1 << x for x in SITES]
        for x in SITES:
            for y in members(previous[x] & ~((1 << (x + 1)) - 1)):
                if hits(third(x, y) & previous[x] & previous[y]):
                    following[x] |= 1 << y
                    following[y] |= 1 << x
        levels.append(following)

    # Extract only the row choices reachable from pivot 48. Hints are
    # one-based so that zero means there is no recorded choice.
    hints = [0] * 274

    def record(x, y, j):
        assert x < y
        assert (hints[x] >> (8 * y)) & 255 in (0, j + 1)
        hints[x] |= (j + 1) << (8 * y)

    def explain(x, y, level):
        x, y = sorted((x, y))
        while level and not levels[level - 1][x] >> y & 1:
            level -= 1
        if level == 0:
            j = next(j for j, r in enumerate(rows) if not r & ((1 << x) | (1 << y)))
            assert not rows[j] & third(x, y)
            record(x, y, j)
            return
        previous = levels[level - 1]
        valid = third(x, y) & previous[x] & previous[y]
        j = min((j for j, r in enumerate(rows) if not r & valid),
                key=lambda j: (rows[j] & third(x, y)).bit_count())
        record(x, y, j)
        for z in members(rows[j] & third(x, y)):
            explain(y if previous[x] >> z & 1 else x, z, level - 1)

    for x in members(rows[48]):
        j = min((j for j, r in enumerate(rows) if not r & levels[2][x]),
                key=lambda j: ((rows[j] & levels[1][x]).bit_count(),
                               (rows[j] & levels[0][x]).bit_count()))
        record(0, x, j)
        for y in members(rows[j]):
            explain(x, y, 2)
    return forbidden, hints


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    source = LEAN.read_text() if not args.emit else ""
    for name, values in zip(("forbidden", "hints"), tables()):
        body = ",\n  ".join(map(hex, values))
        declaration = f"private def {name} : List ℕ := [\n  {body}]"
        if args.emit:
            print(declaration)
        elif declaration not in source:
            raise SystemExit(f"{name} table mismatch in {LEAN}")
        else:
            print(f"{name}: {len(values)} entries match")
