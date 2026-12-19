"""Form the other triangle cores and check the one possible endpoint switch.

Everything here is generated from the modulus, the marked labels and the
list of red cores. No Schur or Ramsey tables are inputs.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, product

M = 546
Q = 182
MID = M // 2
SEVEN = (78, 156, 234)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def fold(x):
    return min(x % M, -x % M)


def signed(core):
    return sorted(set(core) | {M - x for x in core})


def triangles(labels):
    return {(a, b, c) for a, b, c in combinations_with_replacement(sorted(labels), 3)
            if a + b == c or a + b + c == M}


def active(triples):
    return tuple(sorted({a for t in triples for a in t}))


def orientations(steps):
    """All exact cores for this directed block, before testing other colours."""
    required = set(map(fold, steps))
    allowed = {tuple(sorted((fold(a), fold(b), fold(a + b))))
               for a, b in combinations_with_replacement(steps, 2)}
    extra = sorted(set(active(allowed)) - required)
    for k in range(len(extra) + 1):
        for subset in combinations(extra, k):
            types = triangles(required.union(subset))
            if types <= allowed:
                yield active(types)


@cache
def joined():
    """The two marks in the second colour are Q and one more step."""
    outcomes = {core for z in range(1, M) if fold(z) not in (Q, MID)
                for core in orientations((Q, z))}
    # A full orbit containing the midpoint contradicts the greedy rule.
    # This is GreedyEndpoint.midpoint_impossible in the Lean sources.
    return sorted(core for core in outcomes if not {91, Q, MID} <= set(core))


@cache
def singleton():
    # A single noncentral mixed label z can give only (z,z,fold(2*z)).
    # A second triangle on the same labels would be an additional type.
    return [tuple(sorted({z, fold(2*z)})) for z in range(1, MID)
            if z != Q and len(triangles({z, fold(2*z)})) == 1]


def palettes(mode, red):
    """The supplied red core has already been taken to a canonical position.

    All other cores must be placed relative to it. In particular, there is
    no independent unit normalization of another colour in this function.
    """
    if mode == "30":
        yield red, (Q,)
    elif mode == "21":
        yield red, ()
        for core in singleton():
            if set(red).isdisjoint(core):
                yield red, core
    elif mode == "20":
        yield red, (Q,)
        for core in singleton():
            if Q not in core and set(red).isdisjoint(core):
                yield red, (Q,), core
        for core in joined():
            if set(red).isdisjoint(core):
                yield red, core
    else:
        raise ValueError(mode)


def line(i, j, classes):
    fields = [i, j]
    used = set()
    for core in (*classes, *([()] * (5 - len(classes)))):
        values = signed(core)
        require(used.isdisjoint(values), "overlapping colours")
        used.update(values)
        fields.extend([len(values), *values])
    require(Q in used and len(classes) <= 5, "invalid palette")
    return " ".join(map(str, fields)) + "\n"


def cores(path):
    prev = None
    with open(path, encoding="ascii") as data:
        for record in data:
            n, *labels = map(int, record.split())
            core = tuple(labels)
            require(len(labels) == n and labels == sorted(set(labels)), "bad core length or order")
            require(all(1 <= a <= MID for a in labels), "label outside 1..273")
            require(prev is None or prev < core, "duplicate or unsorted cores")
            yield core
            prev = core


def inputs(mode, path):
    for i, red in enumerate(cores(path)):
        require((Q in red) == (mode == "21"), "wrong central colour")
        require(active(triangles(red)) == red, "red core has an isolated label")
        for j, classes in enumerate(palettes(mode, red)):
            yield i, j, classes


def sum_free(sites):
    return all(x + y not in sites for x in sites for y in sites)


def seven_images():
    """Return all necessary replacement cases for the order-seven core.

    The core is invariant under every unit. The word itself is never rescaled.
    We even allow a mixed pair to be isolated and hence absent from the core.
    """
    points = set(signed(SEVEN))
    holes = set()
    for k in range(4):
        for subset in combinations(SEVEN, k):
            for omitted in product(*((x, M - x) for x in subset)):
                if sum_free(points.difference(omitted)) and sum_free({x for x in omitted if x < MID}):
                    holes.add(omitted)
    require(holes == {(468, 156, 312)}, "order-seven orientation check")
    # 156 has the terminal colour. As 156+156=312, the omitted site 312
    # has a different colour. Select it in place of 234. The remaining red
    # core contains (78,78,156), and deleting red cannot add red triangles.
    red = (78, 156)
    require(active(triangles(set(SEVEN) - {234})) == red, "order-seven red core")
    images = set()
    for q in (Q, M - Q):
        for blue in orientations((q, 312)):
            if set(red).isdisjoint(blue):
                images.add((red, blue))
        for other in orientations((312,)):
            if set(red + (Q,)).isdisjoint(other):
                images.add((red, (Q,)) if not other else (red, (Q,), other))
    require(images == {(red, (Q,)), (red, (52, 182, 234)), (red, (130, 182, 234))},
            "order-seven replacement list")
    return images
