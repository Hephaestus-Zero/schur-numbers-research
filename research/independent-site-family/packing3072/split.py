"""Recursively separate all rows by agreement with a shared singleton."""
from pathlib import Path
from math import prod


def split(rows):
    if len(rows) == 1:
        return 0
    best = 0
    for c in range(6):
        z = 1 << c
        if not any(all(r[i] == z for r in rows) for i in range(545)):
            continue
        for i, col in enumerate(zip(*rows)):
            a = col.count(z)
            score = min(a, len(rows)-a)
            if score <= best or any(x & z and x != z for x in col):
                continue
            best = score
            key = (i, z)
    assert best, "no shared-anchor split"
    i, z = key
    left = [r for r in rows if r[i] == z]
    right = [r for r in rows if not r[i] & z]
    assert len(left) + len(right) == len(rows)
    return 1 + split(left) + split(right)


if __name__ == "__main__":
    rows = [bytes.fromhex(s) for s in Path(__file__).with_name("products.txt").read_text().splitlines()]
    for row in rows:
        assert len(row) == 545 and all(0 < x < 64 for x in row)
        for c in range(6):
            assert 1 << c in row
            sites = sum(1 << i for i,x in enumerate(row,1) if x & (1 << c))
            for i in range(1,546):
                if sites >> i & 1:
                    assert sites & (sites << i) == 0
    total = sum(prod(x.bit_count() for x in row) for row in rows)
    print(len(rows), split(rows), total, total / 2**98)
