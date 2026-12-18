"""Test the two stronger conjectures of the universal-obstruction note on product families.

usage: uv run --no-project python -I audit_products.py PRODUCTFILE...

Each line of a product file is 545 hex bytes; byte i (position i) is a 6-bit mask of the
colours allowed there. Every choice of one allowed colour per position is a proper
545-colouring (verify_safe below checks this).

[216, 330] statement (exact test on a product). Colour c has a pair (a, 546-a), a in [216, 273],
in every choice of the product when some such a has both masks equal to {c}. If a colour has no such
a, choose at every a whose two masks both contain c a colour other than c at one of the two sites
that has an alternative; independence of the positions makes that choice legal, so the product
contains a colouring in which c has no complementary pair inside [216, 330]. That is a
counterexample to the statement, so this test is a refutation test, not only a check.

gap-291 statement (sufficient test on a product). Using only singleton positions, check for a gap t
with five colours holding exterior witnesses at sites <= 291. Passing proves the statement for every
choice in the product; failing proves nothing, since free positions may still supply witnesses.
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_words as a

N = 545
M = 546


def parse_products(path):
    rows = []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            row = bytes.fromhex(line)
            assert len(row) == N and all(0 < x < 64 for x in row)
            rows.append(list(row))
    return rows


def verify_safe(row):
    """True when no colour class (all allowed positions of that colour) contains x + y = z."""
    for c in range(6):
        mask = 0
        for i, m in enumerate(row, 1):
            if m >> c & 1:
                mask |= 1 << i
        rest = mask
        while rest:
            low = rest & -rest
            x = low.bit_length() - 1
            if (mask << x) & mask:
                return False
            rest ^= low
    return True


def lacking_colours_216_330(row):
    """colours c with no a in [216,273] such that both masks equal {c}."""
    forced = set()
    for x in range(216, 274):
        m1, m2 = row[x - 1], row[M - x - 1]
        if m1 == m2 and m1.bit_count() == 1:
            forced.add(m1.bit_length() - 1)
    return [c for c in range(6) if c not in forced]


def min_forced_pairs(row):
    """least over colours of the number of positions a in [216,273] with both masks equal {c}."""
    cnt = Counter()
    for x in range(216, 274):
        m1, m2 = row[x - 1], row[M - x - 1]
        if m1 == m2 and m1.bit_count() == 1:
            cnt[m1.bit_length() - 1] += 1
    return min(cnt.get(c, 0) for c in range(6))


def gap_291_pinned(row):
    c = [0] * (N + 1)
    for i, m in enumerate(row, 1):
        if m.bit_count() == 1:
            c[i] = m.bit_length()  # 1..6
    gaps = a.witness_gaps(c, 291, True)
    tc = Counter()
    for col, ts in gaps.items():
        if col == 0:
            continue
        for t in ts:
            tc[t] += 1
    return bool(tc) and max(tc.values()) >= 5


def main(paths):
    for path in paths:
        rows = parse_products(path)
        unsafe = sum(1 for r in rows if not verify_safe(r))
        lack = [i for i, r in enumerate(rows) if lacking_colours_216_330(r)]
        nogap = [i for i, r in enumerate(rows) if not gap_291_pinned(r)]
        print(path.split("/")[-1], "products", len(rows), "not-all-choices-proper", unsafe,
              "| [216,330] refutable products", len(lack), "| gap-291 pinned test fails", len(nogap))
        hist = Counter(min_forced_pairs(r) for r in rows)
        print("  least forced-pair count over colours, histogram:", sorted(hist.items()))
        if lack:
            print("  first refutable rows:", lack[:5], "colours lacking:", lacking_colours_216_330(rows[lack[0]]))
        if nogap:
            print("  first rows failing pinned gap test:", nogap[:5])


if __name__ == "__main__":
    main(sys.argv[1:])
