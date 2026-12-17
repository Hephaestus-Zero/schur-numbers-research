#!/usr/bin/env python3
"""Independent audit for packed products of allowed masks on [1,545]."""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations, permutations
from math import prod
from pathlib import Path

N = 545
FULL = 63
SCALES = (26, 52, 104, 130, 208, 260)


def read_rows(path: Path) -> list[bytes]:
    rows = [bytes.fromhex(line) for line in path.read_text().splitlines()]
    assert rows and all(len(r) == N for r in rows)
    assert all(0 < m <= FULL for r in rows for m in r)
    assert len(set(rows)) == len(rows)
    return rows


def ordinary_triples(row: bytes) -> None:
    # Direct a,b,a+b test, with a=b included.
    for a in range(1, N + 1):
        ma = row[a - 1]
        for b in range(a, N - a + 1):
            assert not (ma & row[b - 1] & row[a + b - 1]), (a, b, a + b)


def volume(row: bytes) -> int:
    return prod(m.bit_count() for m in row)


def anchors(row: bytes) -> tuple[int, ...]:
    first = [-1] * 6
    for i, m in enumerate(row, 1):
        if m.bit_count() == 1:
            c = m.bit_length() - 1
            if first[c] < 0:
                first[c] = i
    assert all(i > 0 for i in first)
    return tuple(first)


def singleton_color(row: bytes, x: int) -> int | None:
    p = x % 546
    p = min(p, 546 - p)
    if p == 0:
        return None
    left, right = row[p - 1], row[545 - p]
    if left == right and left.bit_count() == 1:
        return left.bit_length() - 1
    return None


def selector(row: bytes) -> tuple[int, tuple[int, ...]] | None:
    for t in SCALES:
        slots = (91, t, 2 * t, 4 * t, 6 * t, 10 * t)
        cs = tuple(singleton_color(row, x) for x in slots)
        if None in cs or len(set(cs)) != 6:
            continue
        if singleton_color(row, 8 * t) != cs[2]:
            continue
        if singleton_color(row, 9 * t) != cs[3]:
            continue
        return t, tuple(int(c) for c in cs)
    return None


def blocker_counts(row: bytes, lo: int, hi: int) -> tuple[int, ...]:
    out = [0] * 6
    for x in range(lo, hi + 1):
        c = singleton_color(row, x)
        if c is not None:
            out[c] += 1
    return tuple(out)


def singleton_labels(row: bytes) -> bytes:
    return bytes(m.bit_length() - 1 if m.bit_count() == 1 else 255 for m in row)


def pair_disjoint(a: bytes, b: bytes, la: bytes, lb: bytes) -> tuple[str, tuple[int, ...]] | None:
    """Return direct same/different witness or all-map disjointness evidence."""
    fwd, rev = [-1] * 6, [-1] * 6
    first_a = [-1] * 6
    first_b = [-1] * 6
    for pos, (ca, cb) in enumerate(zip(la, lb), 1):
        if ca != 255 and cb != 255:
            if (fwd[ca] >= 0 and fwd[ca] != cb) or (rev[cb] >= 0 and rev[cb] != ca):
                # The two positions force same in one row, different in the other.
                old = first_a[ca] if fwd[ca] >= 0 and fwd[ca] != cb else first_b[cb]
                assert old is not None
                return "same-different", (old, pos)
            fwd[ca], rev[cb] = cb, ca
            if first_a[ca] < 0:
                first_a[ca] = pos
            if first_b[cb] < 0:
                first_b[cb] = pos

    compatible = []
    for p in permutations(range(6)):
        if all(fwd[c] < 0 or p[c] == fwd[c] for c in range(6)):
            compatible.append(p)
    assert compatible
    for p in compatible:
        for pos, (x, y) in enumerate(zip(a, b), 1):
            image = sum(1 << p[c] for c in range(6) if x >> c & 1)
            if not (image & y):
                break
        else:
            # This palette map permits a common coloring, so the rows overlap.
            return None
    return "palette-site", (len(compatible),)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    rows = read_rows(args.input)

    volumes = []
    selectors = Counter()
    full_min = [N + 1] * 6
    central_min = [N + 1] * 6
    for row in rows:
        ordinary_triples(row)
        volumes.append(volume(row))
        anchors(row)
        sel = selector(row)
        assert sel is not None, "missing six-pair selector"
        selectors[sel[0]] += 1
        full = blocker_counts(row, 1, 273)
        central = blocker_counts(row, 216, 273)
        assert all(full) and all(central)
        for c in range(6):
            full_min[c] = min(full_min[c], full[c])
            central_min[c] = min(central_min[c], central[c])

    same_diff = palette_site = 0
    labels = [singleton_labels(row) for row in rows]
    for i, j in combinations(range(len(rows)), 2):
        witness = pair_disjoint(rows[i], rows[j], labels[i], labels[j])
        assert witness is not None, f"overlapping partitions in rows {i},{j}"
        if witness[0] == "same-different":
            same_diff += 1
        else:
            palette_site += 1

    total = sum(volumes)
    print(f"rows={len(rows)} proper=all anchored=all")
    print(f"volume_min={min(volumes)} volume_max={max(volumes)} total={total}")
    print(f"selector_scales={dict(sorted(selectors.items()))}")
    print(f"forced_blocker_min_full={full_min}")
    print(f"forced_blocker_min_central_216_273={central_min}")
    print(f"pair_separations_same_different={same_diff} palette_site={palette_site}")


if __name__ == "__main__":
    main()
