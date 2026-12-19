#!/usr/bin/env python3
"""Solver-free check of a seven-last capacity certificate.

Run: python3 -I verify_cert.py cert.json

Recomputes every claim from the leaf's endpoint colours, the support and
properness of a colouring of [1, N] with c(N) = L. It uses no solver and
does not import the search. This is the specification for the Lean checker.

Facts used (N = 546, colours 0..4 non-L):
  label(t) = min(t, N - t); labels in S are split, others matched.
  impossible(u, b): sites u, N-u together with the known b-sites contain
    x + y = z (x, y, z <= N), so a matched u cannot have colour b.
  allowed(t, A): t can be a difference of an A-free set.
"""
import json
import math
import sys
from itertools import combinations

N = 546
S = (56, 182, 231, 238)
K = 5
RHO = (1, 2, 5, 16, 65, 326)
L = "L"


def label(t):
    t %= N
    return min(t, N - t)


class Leaf:
    def __init__(self, colours):
        self.col = {int(k): v for k, v in colours.items()}
        assert self.col[N] == L
        self.ends = sorted(t for s in S for t in (s, N - s))
        assert set(self.ends) | {N} == set(self.col), "known sites are the ends and N"
        for s in S:
            assert self.col[s] != self.col[N - s], f"label {s} is split"
        by = {}
        for y, b in self.col.items():
            by.setdefault(b, set()).add(y)
        for b, ys in by.items():
            assert not any(x + y in ys for x in ys for y in ys if x + y <= N), "known colours proper"

    def impossible(self, u, b):
        ys = {y for y, c in self.col.items() if c == b} | {u % N, N - u % N}
        return any(x + y in ys for x in ys for y in ys if x + y <= N)

    def pair(self, s):
        return {self.col[s], self.col[N - s]} - {L}

    def open_(self, s, A):
        return not (self.pair(s) & A)

    def allowed(self, t, A):
        t %= N
        if t == 0:
            return False
        s = label(t)
        if s in S:
            return self.open_(s, A)
        return any(not self.impossible(t, b) for b in range(K) if b not in A)

    def ends_of(self, b, A):
        return [t for t in self.ends if self.col[t] == b and self.open_(label(t), A)]

    def conflict_edges(self, b, A):
        E = self.ends_of(b, A)
        out = []
        for v in E:
            for z in E:
                if v + z > N:
                    u = v + z - N
                    if u in E or (label(u) not in S and not self.impossible(u, b)):
                        out.append((u, v))
        return E, out

    def shapes(self, A, view):
        res = [t for t in self.ends if label(t) in view]
        tri = set()
        for t1 in res:
            for t2 in res:
                if t1 == t2 or view[label(t1)] != view[label(t2)]:
                    continue
                C = view[label(t1)]
                t3 = (t2 - t1) % N
                if t3 == 0:
                    continue
                s3 = label(t3)
                if s3 in S:
                    if s3 not in view or view[s3] != C:
                        continue
                elif self.impossible(t3, C):
                    continue
                tri.add(frozenset((0, t1, t2)))
        return tri


def check_marks(leaf, A, e):
    r = K - len(A)
    view = {int(s): v for s, v in e["view"].items()}
    opens = [s for s in S if leaf.open_(s, A)]
    assert sorted(view) == sorted(opens), "view covers the open splits"
    assert all(view[s] in leaf.pair(s) for s in opens), "view colours are endpoint colours"
    tri = leaf.shapes(A, view)
    if not tri:
        return RHO[r]
    n, T0 = e["n"], set(e["T0"])
    g = N // n
    assert N % n == 0 and all(t % g == 0 for T in tri for t in T), "shapes lie in gZ_N"
    assert all(0 <= a < n for a in T0)
    for T in tri:
        base = [t // g for t in T]
        for a in range(n):
            assert not all((a + t) % n in T0 for t in base), "T0 avoids every shape translate"
    return RHO[r] * n // len(T0)


def check_pivot(leaf, A, e, F):
    rest = [b for b in range(K) if b not in A]
    base = 1 + sum(F[frozenset(A | {b})] for b in rest)
    RL = [t for t in leaf.ends if leaf.col[t] == L and leaf.open_(label(t), A)]
    R = set(e["RL"])
    assert set(RL) <= R
    for b in rest:
        C = set(e["covers"].get(str(b), []))
        _, edges = leaf.conflict_edges(b, A)
        assert all(u in C or v in C for u, v in edges), f"cover of colour {b}"
        R |= C
    used = set()
    for i, j in e["P"]:
        assert i in R and j in R and i != j and i not in used and j not in used
        assert not leaf.allowed(j - i, A), "packed pair has a forbidden difference"
        used |= {i, j}
    size = base + len(R) - len(e["P"])
    if e["equality"] is None:
        return size
    assert e["equality"] == "div"
    U = sorted(R - used)
    step = e["step"]
    assert all(t in U for t in step["sum"]) and sum(step["sum"]) % N == step["g"]
    g = step["g"]
    assert N % g == 0 and all(t % g == 0 for t in U)
    order = N // g
    assert size % order != 0, "equality would force a union of cosets"
    return size - 1


def check_leaf(name, d):
    leaf = Leaf(d["colours"])
    F = {frozenset(range(K)): 1}
    ent = d["entries"]
    for key in sorted(ent, key=lambda k: -len(k)):
        A = frozenset(int(ch) for ch in key)
        e = ent[key]
        got = check_marks(leaf, A, e) if e["rule"] == "marks" else check_pivot(leaf, A, e, F)
        assert got <= e["value"], f"{name} F({key}): derived {got} > claimed {e['value']}"
        F[A] = got
    caps = {}
    for dcol in range(K):
        E, edges = leaf.conflict_edges(dcol, frozenset())
        verts = sorted({x for ed in edges for x in ed})
        tau = next(k for k in range(len(verts) + 1)
                   if any(all(u in C or v in C for u, v in edges)
                          for C in map(set, combinations(verts, k))))
        caps[dcol] = F[frozenset([dcol])] + tau - len(E)
    matched = N - 1 - 2 * len(S)
    mids = [b for b in range(K) if not leaf.impossible(N // 2, b)]
    totals = {}
    for mid in mids:
        tot = 0
        for dcol in range(K):
            m = caps[dcol]
            if (m % 2) != (dcol == mid):
                m -= 1
            tot += max(m, 0)
        totals[mid] = tot
    ok = all(t < matched for t in totals.values())
    print(f"{name}: caps {caps} totals {totals} matched {matched} -> "
          f"{'CONTRADICTION' if ok else 'NO CONTRADICTION'}")
    return ok


def main():
    with open(sys.argv[1]) as f:
        cert = json.load(f)
    results = [check_leaf(name, d) for name, d in cert.items()]
    print("ALL LEAVES CONTRADICTED" if all(results) else "SOME LEAF SURVIVES")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
