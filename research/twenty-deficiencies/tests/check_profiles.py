"""Independent coset check by top-down bounds and bit sets of partners.

Python standard library only. The sumset sizes here use the divisor
formula for a cyclic group. The C++ search calculates them directly.
"""

from functools import lru_cache
from itertools import product, combinations


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def least_sum(n, x, y):
    if not x or not y:
        return 0
    return min(((x+d-1)//d + (y+d-1)//d - 1)*d for d in range(1, n+1) if n%d == 0)


def profiles(n, peak=9):
    m = 182//n
    index = range(1, m//2+1)

    def part(i):
        return min(i%m, -i%m)

    # The last index is assigned first. Use all ordered relations,
    # including those with an empty slice. A sumset of size zero never
    # rules out anything.
    relations = {i: [] for i in index}
    for i, j in product(range(m), repeat=2):
        triple = (part(i), part(j), part(i+j))
        if min(triple):
            relations[min(triple)].append(triple)
    row = [0] * (len(index)+1)

    def build(i, large):
        if i == 0:
            if not large:
                return
            if m == 14:
                # Some even difference must still be able to miss this class.
                room = any(all(row[part(j)] + row[part(j+r)] <= n for j in range(m))
                           for r in (2, 4, 6))
                if not room:
                    return
            yield tuple(row[1:])
            return
        start = 0 if large or i > 1 else peak
        for v in range(start, n+1):
            if i*2 == m and v%2:
                continue
            row[i] = v
            if v and any(least_sum(n, row[a], row[b]) + row[c] > n
                         for a, b, c in relations[i]):
                continue
            yield from build(i-1, large or v >= peak)

    return list(build(len(index), False))


def partners(n, data, holes=18, cap=7, origin=6):
    """Set bit j if row j is a possible second class. Budget counts holes."""
    m = 182//n
    columns = []
    # At zero there are at least n-6 holes. Elsewhere charge the cost
    # of all missing points, twice for two distinct opposite cosets.
    rest = holes-(n-origin)
    for i, col in enumerate(zip(*data), 1):
        bits = [0]*(n+1)
        for j, b in enumerate(col):
            bits[b] |= 1 << j
        if 2*i == m:
            cost = lambda x: max(1, n-6-x)
        else:
            cost = lambda x: 2*max(0, n-cap-x)
        limits = []
        for a in range(n+1):
            options = [0]*(rest+1)
            for b in range(n-a+1):
                need = cost(a+b)
                if bits[b] and need <= rest:
                    options[need] |= bits[b]
            limits.append([(need, mask) for need, mask in enumerate(options) if mask])
        columns.append(limits)
    all_rows = (1 << len(data)) - 1
    for row in data:
        states = {0: all_rows}
        for v, col in zip(row, columns):
            after = {}
            for used, candidates in states.items():
                for add, allowed in col[v]:
                    total = used+add
                    if total > rest:
                        break
                    valid = candidates & allowed
                    if valid:
                        after[total] = after.get(total, 0) | valid
            states = after
            if not states:
                break
        for cost, possible in states.items():
            while possible:
                yield row, data[(possible & -possible).bit_length()-1], n-origin+cost
                possible &= possible-1


def words(last=2):
    """Enumerate by propagating domains for the equations x+y=z."""
    links = [set() for _ in range(43)]
    doubles = [set() for _ in range(43)]
    for x in range(1, 43):
        for y in range(x, 43-x):
            z = x+y
            if x == y:
                doubles[x].add(z)
                doubles[z].add(x)
            else:
                for i, j, k in ((x, y, z), (y, x, z), (z, x, y)):
                    links[i].add((j, k))
                    links[i].add((k, j))

    colour = [0]*43

    def visit(domains, todo):
        if not todo:
            yield tuple(colour)
            return
        x = min(todo, key=lambda j: domains[j].bit_count())
        rest = todo-{x}
        choices = domains[x]
        while choices:
            c = choices & -choices
            choices ^= c
            colour[x] = c
            banned = doubles[x] | {z for y, z in links[x] if colour[y] == c}
            new = domains.copy()
            for z in banned:
                new[z] &= ~c
                if not new[z]:
                    break
            else:
                yield from visit(new, rest)
            colour[x] = 0

    available = [15]*43
    available[14], available[28], available[42] = 1, 2, last
    yield from visit(available, set(range(1, 43)))


@lru_cache(None)
def independent(forbidden):
    for k in range(5, 0, -1):
        for others in combinations(range(1, 14), k-1):
            if all((x-y)%14 not in forbidden for x, y in combinations((0,)+others, 2)):
                return k
    raise ValueError("missing singleton")


def progression():
    solutions = max_pair = max_origin = 0
    for w in words():
        solutions += 1
        require(all(w[x] != w[y] or w[x] != w[x+y]
                    for x in range(1, 22) for y in range(x, 43-x)), "monochromatic sum")
        pair = origin = 0
        for c in (4, 8):
            blocked = frozenset(s*i%14 for i in range(1, 43) if w[i] == c for s in (-1, 1))
            cap = independent(blocked)
            require(cap <= 4, "five in one slice")
            pair += cap
            for i in range(1, 7):
                if sum(w[x] == w[42-x] == c for x in (i, i+14, i+28)) >= 2:
                    origin += 2
        max_pair = max(max_pair, pair)
        max_origin = max(max_origin, origin)
    require((solutions, max_pair, max_origin) == (24310, 6, 4), "wrong word bounds")
    print(f"Checked {solutions} words. Joint cap {max_pair}, origin cap {max_origin}")


def period():
    # Check ordinary sumsets without the bit-rotation implementation.
    sets = [(0,)+x for x in combinations(range(1, 14), 3)]
    count = 0
    for x, y in product(sets, repeat=2):
        if len({(a+b)%14 for a, b in product(x, y)}) <= 6:
            count += 1
            require(all((u+7)%14 in v for v in (x, y) for u in v), "nonperiodic slice")
    require(count == 12, "period count")
    # No way to split three opposite pairs into two nonempty sets of
    # sizes at most four without repeating a nonzero difference.
    for triple in combinations(range(7), 3):
        points = set(triple) | {i+7 for i in triple}
        for k in (2, 3, 4):
            for x in combinations(points, k):
                y = points-set(x)
                d = {(u-v)%14 for u in x for v in x if u != v}
                require(any((u-v)%14 in d for u in y for v in y), "disjoint differences")


def eight():
    data = profiles(14, peak=8)
    require(len(data) == 15957, "eight-point profile count")
    rows = list(partners(14, data, cap=6, origin=4))
    require(len(rows) == 60, "wrong number of ordered pairs")

    def fixed(row, i):
        values = (0,)+row+row[::-1]
        return values[i] == 4 and any(values[j] == 4 and values[(i+j)%13] >= 8
                                      for j in range(13))

    for a, b, holes in rows:
        require(holes == 18 and any(fixed(a, i) and fixed(b, i) for i in range(1, 13)),
                "no tight periodic slice")
    print(f"All {len(rows)} ordered pairs require a periodic slice.")

def local_examples():
    # Without the other cosets these progressions admit both endpoint
    # choices in four colours. Test every sum, including each double.
    for target, word in (
        ("010", "023120323022012110332011010210233211220"),
        ("011", "210303011202031232311323212020201030321"),
        ("010", "202300323313203101121211100120131232330320"),
        ("011", "123331210132102033020023300101331012133321"),
    ):
        n = len(word)//3
        require(n in (13, 14) and len(word) == 3*n and set(word) == set("0123"),
                "bad progression")
        require(word[n-1::n] == target, "wrong endpoints")
        require(all(word[i-1] != word[j-1] or word[i+j-1] != word[i-1]
                    for i in range(1, 3*n) for j in range(1, 3*n+1-i)), "bad example")

def main():
    local_examples()
    progression()
    period()
    eight()

    for n, expected in [(13, 23304), (14, 9714)]:
        data = profiles(n)
        require(len(data) == len(set(data)) == expected, "wrong profile count")
        witness = next(partners(n, data), None)
        require(witness is None, f"unresolved at {n}, {witness}")
        # Check the budget threshold by exhibiting a surviving pair of
        # population vectors when two more holes are permitted.
        relaxed = next(partners(n, data, holes=20), None)
        require(relaxed and relaxed[2] == 20, "missing relaxed control")
        print(f"Order {n}, {len(data)} rows, no partner at 18 holes. At 20 holes {relaxed[:2]}")


if __name__ == "__main__":
    main()
