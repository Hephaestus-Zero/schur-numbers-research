"""Histogram, over the public 545-word lists, of the least cutoff at which a word has
five distinct colours with exterior gap-t witnesses (all sites <= cutoff).

usage: uv run --no-project python -I cap_hist.py WORDFILE...
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from multiprocessing import Pool
import audit_words as a

def ok(c, cap):
    gaps = a.witness_gaps(c, cap, True)
    tc = Counter()
    for col, ts in gaps.items():
        for t in ts:
            tc[t] += 1
    return bool(tc) and max(tc.values()) >= 5

def mincap(w):
    c = [0] + [int(ch) for ch in w]
    lo, hi = 255, 291  # x>=255 needed for 546-x<=291; search smallest cap with ok
    if not ok(c, hi):
        return None
    lo = 273
    # smallest cap in [273, 291] (cap < 273 impossible: exterior pair needs 546-x<=cap and x<=cap)
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(c, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo

if __name__ == "__main__":
    ws = []
    for p in sys.argv[1:]:
        ws.extend(a.parse(p))
    with Pool(6) as pool:
        h = Counter(pool.imap_unordered(mincap, ws, chunksize=400))
    print(sorted(h.items(), key=lambda kv: (kv[0] is None, kv[0])))
