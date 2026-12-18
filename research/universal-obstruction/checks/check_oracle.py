"""Validate the properness checker in audit_words.py (single-site mutations, direct triple count).

usage: uv run --no-project python -I check_oracle.py WORDFILE
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import audit_words as a
w = next(a.parse(sys.argv[1]))
c = [0] + [int(ch) for ch in w]
print("base proper:", a.proper(c))
print("all-ones proper:", a.proper([0] + [1] * 545))

def violates_at(d, i):
    """direct check: some monochromatic x + y = z (x = y allowed) with i among x, y, z."""
    col = d[i]
    for x in range(1, i):  # i = x + y
        if d[x] == col and d[i - x] == col:
            return True
    for y in range(1, 546 - i):  # i is a summand, z = i + y
        if d[y] == col and d[i + y] == col:
            return True
    return False


bad = tot = disagree = 0
for i in range(1, 546):
    for col in range(1, 7):
        if col == c[i]:
            continue
        d = list(c); d[i] = col
        tot += 1
        fast = not a.proper(d)
        direct = violates_at(d, i)  # the base word is proper, so a violation must involve site i
        bad += fast
        disagree += (fast != direct)
print("single-site mutations improper:", bad, "of", tot,
      "| disagreements between bitmask checker and direct per-site check:", disagree)
# brute-force oracle on the base word
cols = {}
for i in range(1, 546): cols.setdefault(c[i], []).append(i)
viol = sum(1 for col, xs in cols.items() for p in xs for q in xs if p <= q and p + q <= 545 and c[p + q] == col)
print("direct triple count (expect 0):", viol)
