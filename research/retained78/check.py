"""Independently replay recorded reserve witnesses and retained score bounds.

Run with uv run --offline --no-project python research/retained78/check.py.
Source datasets live in the sibling schur-numbers repository. This is an
executable audit, not a Lean proof and not a certificate of search coverage.
"""
from collections import Counter
from pathlib import Path

audit = Path('/Users/adam/projects/math-projects/schur-numbers/docs/audits/s6-early-witness-2026-12-17')
data = Path('research/retained78/witnesses.dat')
bit = lambda i: 1 << (i-1)
core = sum(bit(i) for i in (8, 10, 11, 12, 16, 33, 34, 37))
free = (1 << 39) - 1 - core - bit(26)
even = sum(bit(i) for i in range(2, 40, 2))
fold = lambda n: min(n, 78-n)
expand = lambda m: sum(1 << x for x in range(1, 78) if m & bit(fold(x)))
triangles = []
for x in range(78):
    for y in range(x+1, 78):
        for z in range(y+1, 78):
            labels = bit(fold(y-x)) | bit(fold(z-x)) | bit(fold(z-y))
            if labels & ~(core | bit(36)) == 0 or labels == bit(26):
                triangles.append((1 << x) | (1 << y) | (1 << z))
assert len(triangles) == 728
table = {}
for line in data.read_text().splitlines():
    fields = line.split()
    if len(fields) != 5 or not fields[0].isdigit():
        continue
    k, m, t, lo, hi = map(int, fields)
    w = lo | hi << 64
    v = expand(m | (core if k == 0 else 0)) | ((1 << 26) if k == 1 else 0)
    distance = m | (core if k == 0 else bit(26) if k == 1 else 0)
    assert not w & ~v and w.bit_count() >= t
    assert all(w & u != u for u in triangles)
    assert all(not ((w >> x & 1) and (w >> y & 1) and distance & bit(fold(y-x)))
               for x in range(1, 78) for y in range(x+1, 78))
    assert (k, m) not in table
    table[k, m] = 29 - t // 2
assert len(table) == 570
hist = Counter()
rows = set()
for line in (audit / 'large-retained78.txt').read_text().splitlines():
    c, e, *ds = map(int, line.split())
    assert len(ds) == 3 and all(ds)
    assert c | e | ds[0] | ds[1] | ds[2] == free
    assert sum(x.bit_count() for x in (c, e, *ds)) == free.bit_count()
    bc, be = table[0, c], table[1, e]
    bd = [table[2, d] for d in ds]
    val = 7*bc + 2*(bc//2) + 2*(13*be//7) + 13*sum(bd)
    assert all(22 <= b <= 27 for b in bd)
    assert sum(bool(x & even) for x in ds) >= 2
    assert val >= 1248
    refined = val - 5 - (2 if be == 27 else 0)
    assert refined < 1248
    hist[val, be, refined] += 1
    rows.add((c, e, *sorted(ds)))
assert len(rows) == 1404 == sum(hist.values())
print('reserve witnesses:', len(table), 'triangles:', len(triangles), 'retained rows:', len(rows))
for key, count in sorted(hist.items()):
    print('score, e budget, refined bound:', key, 'count:', count)
