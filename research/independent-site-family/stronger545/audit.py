#!/usr/bin/env python3
"""Audit strong-545 product rows and their quotient by color renaming."""
from __future__ import annotations

import argparse
import re
from itertools import combinations, permutations
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
N = 545
ALL = (1 << 6) - 1


def parse_products(path: Path) -> list[list[int]]:
    raw = [bytes.fromhex(line) for line in path.read_text().splitlines()]
    assert all(len(row) == N and all(0 < x <= ALL for x in row) for row in raw)
    return [list(row) for row in raw]


def verify_safe(row: list[int]) -> None:
    for c in range(6):
        sites = {i for i, m in enumerate(row, 1) if m >> c & 1}
        for a in sites:
            for b in sites:
                if b < a:
                    continue
                if a + b <= N:
                    assert a + b not in sites, (c + 1, a, b, a + b)


def singleton_sites(row: list[int]) -> dict[int, list[int]]:
    out = {c: [] for c in range(6)}
    for i, m in enumerate(row, 1):
        if m.bit_count() == 1:
            out[m.bit_length() - 1].append(i)
    return out


def pair_witness(a: list[int], b: list[int]):
    """Find same/different witness, or rule out every anchor-compatible palette map."""
    common = [i for i in range(N) if a[i].bit_count() == b[i].bit_count() == 1]
    ca = [a[i].bit_length() - 1 for i in common]
    cb = [b[i].bit_length() - 1 for i in common]
    for x, y in combinations(range(len(common)), 2):
        if (ca[x] == ca[y]) != (cb[x] == cb[y]):
            return ("relation", common[x] + 1, common[y] + 1)
    constraints = []
    for x, y in zip(a, b):
        if x.bit_count() == y.bit_count() == 1:
            constraints.append((x.bit_length() - 1, y.bit_length() - 1))
    checked = 0
    for p in permutations(range(6)):
        if any(p[x] != y for x, y in constraints):
            continue
        checked += 1
        for i, (x, y) in enumerate(zip(a, b), 1):
            image = sum(1 << p[c] for c in range(6) if x >> c & 1)
            if not image & y:
                break
        else:
            return None
    return ("palette", checked)


def compare_lean(rows: list[list[int]], path: Path) -> None:
    src = path.read_text()
    body = src.split("def masks (i : ℕ) : Fin 6 → ℕ :=", 1)[1].split("\ndef count", 1)[0]
    vals = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", body)]
    assert len(vals) == len(rows) * 6, (len(vals), len(rows))
    for r, row in enumerate(rows):
        masks = vals[6 * r:6 * r + 6]
        rebuilt = [sum(1 << c for c, bits in enumerate(masks) if bits >> i & 1)
                   for i in range(1, N + 1)]
        assert rebuilt == row, f"Lean table mismatch at product row {r}"


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("products", nargs="?", type=Path, default=HERE / "products.txt")
    parser.add_argument("--lean", type=Path,
                        default=HERE.parents[2] / "lean/ClassicalSchur/StrongData545.lean")
    args = parser.parse_args()
    rows = parse_products(args.products)
    assert len(rows) == 256, f"expected final 256 rows; got {len(rows)}"

    volumes = []
    for row in rows:
        verify_safe(row)
        volumes.append(prod(m.bit_count() for m in row))
        s = singleton_sites(row)
        assert all(s[c] for c in range(6)), "missing singleton anchor for a color"

    relation = palette = 0
    for i, j in combinations(range(len(rows)), 2):
        witness = pair_witness(rows[i], rows[j])
        assert witness is not None, f"no forced same/different witness for rows {i},{j}"
        if witness[0] == "relation":
            relation += 1
        else:
            palette += 1

    compare_lean(rows, args.lean)
    total = sum(volumes)
    assert total == 11117 * 2**83
    print(f"rows={len(rows)} safe=all nonempty_anchors=all direct_relations={relation} palette_obstructions={palette}")
    print(f"per_row_volume_min={min(volumes)} max={max(volumes)} total={total}")
    print(f"lean_table=matches ({len(rows)} rows x 6 colour masks)")


if __name__ == "__main__":
    main()
