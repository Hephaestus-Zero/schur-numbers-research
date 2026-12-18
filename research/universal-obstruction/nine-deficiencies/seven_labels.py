"""Replay the seven-label restriction using ordinary sums, including doubles."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd
from pathlib import Path

ROWS = (1, 2, 3, 4, 5, 8, 9)
DILATIONS = [d for d in range(1, 46) if gcd(d, 91) == 1]
L, E, C, D = (1, 2, 4, 8)


def hue(row):
    return D if row <= 3 else C


def restricted_words(d, order, omit=None, required=(9,)):
    """Generate solutions with the specified majorities, possibly with duplicates."""
    # Sites remain ordinary positive integers. Only residue labels are scaled.
    domains = {91: order, 182: E if order == L else L, 273: L}
    pairs = {}
    for r in ROWS:
        if r == omit:
            continue
        side = [(r * d) % 91 + 91 * j for j in range(3)]
        pairs[r] = [(x, 273 - x) for x in side]
        for x, y in pairs[r]:
            if x in domains or y in domains:
                raise ValueError("overlap between rows")
            domains[x] = domains[y] = L | E | hue(r)
    # If x is set to c, a pair (y,z) here forbids c at z when y also has c.
    # A double x+x=2x gives an unconditional exclusion for the other site.
    edges = {x: [] for x in domains}
    for x, y in combinations_with_replacement(sorted(domains), 2):
        z = x + y
        if z not in domains:
            continue
        if x == y:
            edges[x].append((x, z))
            edges[z].append((z, x))
        else:
            for a, b, t in ((x, y, z), (y, z, x), (z, x, y)):
                edges[a].extend(((b, t), (t, b)))

    def search(palette, pending):
        while pending:
            x = pending.pop()
            c = palette[x]
            for y, z in edges[x]:
                if palette[y] != c or not palette[z] & c:
                    continue
                palette[z] ^= c
                if not palette[z]:
                    return
                if palette[z].bit_count() == 1:
                    pending.append(z)
        free = [x for x, mask in palette.items() if mask.bit_count() > 1]
        if not free:
            yield palette
            return
        x = min(free, key=lambda t: (palette[t].bit_count(), -len(edges[t])))
        for c in (L, E, C, D):
            if palette[x] & c:
                yield from search(palette | {x: c}, [x])

    # At most one of the three pairs may fail in each required row.
    # A row with all three pairs matched can use any exceptional index.
    for choices in product(range(3), repeat=len(required)):
        trial = domains.copy()
        for r, skip in zip(required, choices, strict=True):
            for j, (x, y) in enumerate(pairs[r]):
                if j != skip:
                    trial[x] = trial[y] = hue(r)
        yield from search(trial, [x for x in trial if trial[x].bit_count() == 1])


def verify_word(d, order, word, omit=None):
    """Check a returned witness by scanning the interval in ordinary order."""
    if (word[91], word[182], word[273]) != (order, E if order == L else L, L):
        raise ValueError("wrong special sites")
    inv = pow(d, -1, 91)
    matched = Counter()
    occurrences = Counter()
    for x in range(1, 274):
        if x % 91 == 0:
            continue
        r = min(x * inv % 91, -x * inv % 91)
        selected = r in ROWS and r != omit
        if (x in word) != selected:
            raise ValueError("wrong domain")
        if not selected:
            continue
        if word[x] not in (L, E, hue(r)):
            raise ValueError("invalid palette")
        if word[x] == hue(r):
            occurrences[r] += 1
            if x < 273 - x and word[273 - x] == hue(r):
                matched[r] += 1
    if matched[9] < 2:
        raise ValueError("missing majority on row 9")
    for z, colour in word.items():
        for x in range(1, z // 2 + 1):
            if word.get(x) == word.get(z - x) == colour:
                raise ValueError("monochromatic sum")
    return matched, occurrences


def check():
    if len(DILATIONS) != 36:
        raise ValueError("wrong number of units modulo sign")
    counts = Counter()
    models = set()
    for order in (L, E):
        # Dropping the first row gives a positive control for both orders.
        for control in restricted_words(1, order, omit=1, required=(2, 8, 9)):
            matched, _ = verify_word(1, order, control, omit=1)
            if matched[2] >= 2 and matched[8] >= 2:
                break
        else:
            raise ValueError("missing positive control with all three majorities")
        for d in DILATIONS:
            seen = set()
            for word in restricted_words(d, order):
                key = tuple(sorted(word.items()))
                if key in seen:
                    continue
                seen.add(key)
                matched, occurrences = verify_word(d, order, word)
                if word.get(138) != L or word.get(226) != L:
                    raise ValueError("missing the two forced terminal sites")
                if matched[2] != 1 or occurrences[2] != 4 or matched[9] != 2:
                    raise ValueError("unexpected row 2 or row 9 behaviour")
                counts[d, order, matched[8]] += 1
                models.add(key)
    if counts != {(22, L, 0): 8, (22, L, 1): 12, (22, L, 2): 4}:
        raise ValueError(f"unexpected solutions with only row 9 good: {counts}")
    header, *rows = Path(__file__).with_name("row-nine.models").read_text().splitlines()
    sites = tuple(map(int, header.split()))
    recorded = {
        tuple(zip(sites, (1 << int(c) for c in row), strict=True))
        for row in rows
    }
    if len(rows) != 24 or recorded != models:
        raise ValueError("disagreement with the independent SAT enumeration")
    print("Row 9 majority alone: 24 partial words, all at d=22 with v(91)=L")
    print("Rows 2 and 9 good: no partial word in 72 cases")


if __name__ == "__main__":
    check()
