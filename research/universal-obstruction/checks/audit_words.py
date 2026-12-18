"""Independent audit checks on the public 545-word lists.

usage: audit_words.py WORDFILE...
Per word: proper?; every colour has a complementary pair?; every colour has a
pair inside [216,330]?; exists t with five distinct colours having exterior
gap-t witnesses with all sites <= 291?; consistency of the five-colour lemma.
"""
import sys
from collections import Counter
from multiprocessing import Pool

N = 545
M = 546


def parse(path):
    with open(path) as fh:
        for line in fh:
            if line.startswith("#") or not line.strip():
                continue
            yield line.strip()


def proper(c):
    masks = {}
    for i in range(1, N + 1):
        masks[c[i]] = masks.get(c[i], 0) | (1 << i)
    for col, m in masks.items():
        mm = m
        while mm:
            low = mm & -mm
            a = low.bit_length() - 1
            if (m << a) & m:
                return False
            mm ^= low
    return True


def pairs_per_colour(c):
    best = {}
    for a in range(1, 274):
        b = M - a
        if c[a] == c[b]:
            col = c[a]
            if col not in best or b < best[col]:
                best[col] = b
    return best


def witness_gaps(c, cap, exterior):
    out = {}
    sites = [i for i in range(1, cap + 1) if (not exterior) or i % 13 != 0]
    bycol = {}
    for i in sites:
        bycol.setdefault(c[i], []).append(i)
    for col, ys in bycol.items():
        yset = set(ys)
        ts = set()
        for x in ys:
            if M - x > cap or (M - x) not in yset:
                continue
            for y in ys:
                if y >= x:
                    break
                g = x - y
                ts.add(g if g <= 273 else M - g)
        if ts:
            out[col] = ts
    return out


def check(args):
    idx, w = args
    if len(w) != N or any(ch not in "123456" for ch in w):
        return ("malformed", idx)
    c = [0] + [int(ch) for ch in w]
    if not proper(c):
        return ("improper", idx)
    best = pairs_per_colour(c)
    nopair = len(best) < 6
    mb = max(best.values()) if not nopair else None
    gaps = witness_gaps(c, 291, True)
    tc = Counter()
    for col, ts in gaps.items():
        for t in ts:
            tc[t] += 1
    gap_ok = bool(tc) and max(tc.values()) >= 5
    viol = 0
    if idx % 40 == 0:  # consistency of the five-colour proof steps on every 40th word
        for col, ts in witness_gaps(c, 545, False).items():
            for t in ts:
                if c[t] == col or c[M - t] == col:
                    viol += 1
    return ("ok", idx, nopair, mb, gap_ok, viol)


def main(paths):
    items = []
    for p in paths:
        for w in parse(p):
            items.append((len(items), w))
    tot = len(items)
    res = Counter()
    worst_b = Counter()
    viol = 0
    sampled = 0
    with Pool(6) as pool:
        for r in pool.imap_unordered(check, items, chunksize=400):
            if r[0] != "ok":
                res[r[0]] += 1
                continue
            _, idx, nopair, mb, gap_ok, v = r
            if nopair:
                res["no_pair(extendable!)"] += 1
            else:
                worst_b[mb] += 1
                if mb > 330:
                    res["fail_[216,330]"] += 1
            if not gap_ok:
                res["fail_exterior_gap_291"] += 1
            viol += v
            if idx % 40 == 0:
                sampled += 1
    print("words", tot, dict(res))
    print("five-colour-lemma step violations (sampled words:", sampled, "):", viol)
    wb = sorted(worst_b.items())
    print("max over colours of the least larger endpoint: min/max", wb[0], wb[-1])
    print("top 5", wb[-5:])


if __name__ == "__main__":
    main(sys.argv[1:])
