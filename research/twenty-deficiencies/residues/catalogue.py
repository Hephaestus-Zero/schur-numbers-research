"""Check the initial catalogue and the branch with at most 22 signs in B."""

from collections import Counter
from itertools import combinations
from math import gcd

N = 182
UNITS = tuple(u for u in range(1, 91) if gcd(u, N) == 1)
ALL = (1 << N) - 1

# The least possible gcd of an even sign chooses the root. Check that
# every even sign can be normalized to the corresponding root.
ROOTS = {2, 14, 26}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_roots():
    for x in range(2, 91, 2):
        g = gcd(x, N)
        require(g in ROOTS and any(u*x % N in (g, N-g) for u in UNITS), "missing root")


def mask(points):
    return sum(1 << x for x in set(points))


def rotate(word, d):
    return ((word << d) & ALL) | (word >> (N - d))


def least_overlap(word):
    """Minimum number of directed representations outside a symmetric set."""
    return min((word & rotate(word, d)).bit_count()
               for d in range(1, 92) if not (word >> d & 1))


def canonical(points):
    return min(tuple(sorted(u*x % N for x in points)) for u in UNITS)


def parse_row(row, minimum=21):
    n, *labels = map(int, row.split())
    require(n >= minimum and n == len(labels) and labels == sorted(set(labels)), "bad signed row")
    require(labels[0] >= 1 and labels[-1] <= 90, "bad sign representative")
    evens = [x for x in labels if x % 2 == 0]
    require(evens and min(gcd(x, N) for x in evens) in evens, "bad even root")
    sites = set(labels) | {N - x for x in labels}
    word = mask(sites)
    differences = 0
    for x in labels:
        differences |= rotate(word, x) | rotate(word, N-x)
    require(not word & differences, "a sum lies inside the set")
    # Adding ±d fails exactly when d is a difference, or 2d is present.
    # No nonzero element of the group has order three. Ignore 91 here.
    missing = ((1 << 91)-2) & ~(word | differences)
    while missing:
        x = (missing & -missing).bit_length()-1
        require(word >> (2*x) & 1, "non-maximal set")
        missing &= missing-1
    return word, sites


# Only used to describe and verify the short output of the search.
# No enumerator reads this list. The final column counts pairs outside
# the indicated set by using covers after two translates are removed.
PATTERNS = (
    (14, (2, 3, 7, 11, 12), 1240),
    (26, (2, 3, 7, 8, 13, 18, 19, 23, 24), 1336),
    (13, (2, 3, 10, 11), 1724),
    (26, (2, 3, 9, 10, 16, 17, 23, 24), 1836),
    (26, (2, 3, 7, 11, 15, 19, 23, 24), 1836),
)


def lifts(m, items):
    return {i for i in range(N) if i % m in items}


def verify(rows):
    """Check every raw row. Completeness requires running the enumerator."""
    check_roots()
    seen, good = set(), set()
    passing = Counter()
    for row in rows:
        word, sites = parse_row(row)
        require(word not in seen, "duplicate set")
        seen.add(word)
        if len(sites) < 54:
            continue
        # A set with four representations of every outside difference
        # remains maximal on ±1,...,±90 after dropping 91. Try both lifts.
        for z in (sites, sites | {91}):
            bits = mask(z)
            if any(bits & rotate(bits, x) for x in z):
                continue
            if least_overlap(bits) >= 4:
                good.add(canonical(z))
                passing[len(z)] += 1
    require(len(seen) == 353942, "unexpected maximal-set count")
    reference = {canonical(lifts(m, t)) for m, t, _ in PATTERNS}
    require(len(reference) == len(PATTERNS) and good == reference, "pattern coverage mismatch")
    return len(seen), dict(sorted(passing.items()))


def outside_bound(m, items):
    """Cover the complement of T union (T+s) by up to three translates."""
    shifts = [{(i+j) % m for i in items} for j in range(m)]
    group = set(range(m))
    costs = []
    for shift in shifts:
        outside = group - shifts[0] - shift
        for k in range(4):
            if any(outside <= set().union(*choice) for choice in combinations(shifts, k)):
                costs.append(4*k)
                break
        else:
            raise ValueError("incomplete cover")
    # The shift 0 has no intersection because B and C are disjoint.
    return N//m * sum(costs) - costs[0]


def check_sizes():
    """Here a, b and c are sign counts. Colour A has 2*a sites."""
    levels = []
    for a in range(24, 46):
        for b in range(1, 23):
            c = 71-a-b
            if b < c:
                continue
            require(c >= 1, "invalid third size")
            q, r = min(21, 364//b), min(21, 364//c)
            levels.append(2*(2*a-q-r)-40)
            require(2*a >= 54 and levels[-1] >= 4, "insufficient representation bound")
    report = []
    for m, items, expected in PATTERNS:
        z = len(lifts(m, items))
        max_pairs = outside_bound(m, items)
        require(max_pairs == expected, "unexpected outside bound")
        # Both outside counts are at most 44. Their sum is at least
        # 142-z. The product is least at an endpoint.
        min_pairs = 44*(142-z-44)
        require(max_pairs < min_pairs, "unresolved pattern")
        report.append((z, max_pairs, min_pairs))
    return len(levels), min(levels), report
