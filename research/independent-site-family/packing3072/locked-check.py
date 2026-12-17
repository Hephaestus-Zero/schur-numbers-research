"""Independent 545-core audit. Extract cores by site tests, then sum out variables."""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

PRODUCTS = Path(__file__).with_name('products.txt')
N = 545
SITES = range(1, N + 1)
COLOURS = range(1, 7)


def blocked(a, rev, x):
    # Existing y and y+x, existing y and x-y, or existing 2x.
    return (a & (a >> x)) or (a & (rev >> (N - x))) or (a & (1 << (2*x)))


def classes(w):
    a = [0] * 7
    b = [0] * 7
    for i in SITES:
        if w[i]:
            a[w[i]] |= 1 << i
            b[w[i]] |= 1 << (N - i)
    return a, b


def core(row):
    assert len(row) == N and all(1 <= m <= 63 for m in row)
    w = [0] + [m.bit_length() if m.bit_count() == 1 else 0 for m in row]
    a, rev = classes(w)
    # Asynchronous reverse deletion. A deleted site cannot lie in any
    # self-supporting subset of the remaining sites by monotonicity.
    changed = True
    while changed:
        changed = False
        for i in reversed(SITES):
            c = w[i]
            if c and any(d != c and not blocked(a[d], rev[d], i) for d in COLOURS):
                a[c] ^= 1 << i
                rev[c] ^= 1 << (N-i)
                w[i] = 0
                changed = True
    rename = {0: 0}
    out = bytes(rename.setdefault(c, len(rename)) for c in w)
    assert len(rename) == 7
    return out


def separate(w, v):
    # At jointly pinned sites a renaming carrying w into v is necessary.
    constraints = {(a,b) for a,b in zip(w,v) if a and b}
    return all(any(p[a-1] != b for a,b in constraints) for p in permutations(COLOURS))


def domains(w):
    # Recompute directly from all ordinary triples, with zero for a hole.
    banned = [set() for _ in range(N+1)]
    for z in SITES:
        for x in range(1, z//2 + 1):
            y = z-x
            if w[x] and w[x] == w[y]:
                banned[z].add(w[x])
            if w[z] and (x == y or w[y] == w[z]):
                banned[x].add(w[z])
            if w[z] and w[x] == w[z]:
                banned[y].add(w[z])
    d = {i: tuple(c for c in COLOURS if c not in banned[i]) for i in SITES}
    assert all(d[i] and (not w[i] or d[i] == (w[i],)) for i in SITES)
    return d


def factors(d):
    tables = {}
    for z in SITES:
        for x in range(1, z//2 + 1):
            t = {x,z-x,z}
            if not set.intersection(*(set(d[i]) for i in t)):
                continue
            scope = tuple(sorted(i for i in t if len(d[i]) > 1))
            assert scope
            if scope not in tables:
                tables[scope] = dict.fromkeys(product(*(d[i] for i in scope)), 1)
            fixed = {d[i][0] for i in t if len(d[i]) == 1}
            for vals in tables[scope]:
                if len(fixed.union(vals)) == 1:
                    tables[scope][vals] = 0
    return list(tables.items())


def eliminate(d):
    tabs = factors(d)
    active = {i for i in SITES if len(d[i]) > 1}
    total = 1
    largest = 0
    while active:
        neighbours = {i:set() for i in active}
        for scope,_ in tabs:
            for i,j in combinations(scope,2):
                neighbours[i].add(j)
                neighbours[j].add(i)
        def score(i):
            return (sum(y not in neighbours[x] for x,y in combinations(neighbours[i],2)),
                    len(neighbours[i]), i)
        v = min(active, key=score)
        active.remove(v)
        # Join only nonzero tuples. Remaining factors on this bag can
        # rule out rows early, but their weights must not be counted yet.
        bag = neighbours[v] | {v}
        local = [(scope,tab) for scope,tab in tabs if bag.issuperset(scope)]
        order = []
        while bag:
            def priority(i):
                return sum(i in scope and set(scope) <= set(order+[i])
                           for scope,_ in local),len(neighbours[i]),-i
            i = max(bag,key=priority)
            order.append(i)
            bag.remove(i)
        checks = [[] for _ in order]
        for scope,tab in local:
            indices = tuple(order.index(i) for i in scope)
            checks[max(indices)].append((indices, tab, v in scope))
        rest = tuple(i for i in order if i != v)
        tabs = [(scope,tab) for scope,tab in tabs if v not in scope]
        reduced = Counter()
        vals = []
        j = order.index(v)
        def extend(weight):
            n = len(vals)
            if n == len(order):
                reduced[tuple(vals[:j]+vals[j+1:])] += weight
                return
            for c in d[order[n]]:
                vals.append(c)
                multiplier = 1
                for indices, tab, consume in checks[n]:
                    q = tab.get(tuple(vals[k] for k in indices),0)
                    if not q:
                        break
                    if consume:
                        multiplier *= q
                else:
                    extend(weight*multiplier)
                vals.pop()
        extend(1)
        largest = max(largest, len(reduced))
        if rest:
            tabs.append((rest,reduced))
        else:
            total *= reduced[()]
    assert not tabs
    return total,largest


def main():
    rows = [bytes.fromhex(s) for s in PRODUCTS.read_text().splitlines()]
    cores = Counter(map(core,rows))
    assert all(separate(w,v) for w,v in combinations(cores,2))
    print('products, cores, sizes',len(rows),len(cores),Counter(sum(map(bool,c)) for c in cores),flush=True)
    counts = [eliminate(domains(w)) for w in cores]
    print('largest table', max(k for _,k in counts))
    print('counts in first-occurrence order',*(n for n,_ in counts))
    print('sum',sum(n for n,_ in counts))


if __name__ == '__main__':
    main()
