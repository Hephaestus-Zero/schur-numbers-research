"""Replay the finite orientation checks in PR #2 at head 9fa788f62e8f.

The six certificates are transcribed from Reflection546NoFive.lean. This
checker enumerates sums on the available sites directly, using only the
Python standard library.
"""

from itertools import product


MODULUS = 546
PULL_LIMIT = 161
PERIOD = 21
EXTRAS = ((39, 78, 234), (78, 156, 195), (117, 156, 234))
MULTIPLIERS = (1, 5, 11)

# Selected sites: (forced pair, multiplier, marked residues)
WITNESSES = {
    (182, 507, 78, 234): ((507, 234), 5, (0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14, 15)),
    (364, 507, 78, 234): ((507, 234), 5, (0, 1, 2, 4, 6, 8, 9, 10, 13, 14, 17, 18)),
    (182, 468, 156, 195): ((468, 195), 11, (0, 1, 3, 4, 5, 8, 9, 12, 13, 14, 16, 17)),
    (364, 468, 156, 195): ((468, 195), 11, (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)),
    (182, 429, 156, 234): ((429, 234), 11, (0, 1, 2, 5, 6, 7, 10, 11, 12, 15, 16, 17)),
    (364, 429, 156, 234): ((429, 234), 11, (0, 2, 4, 6, 8, 9, 10, 11, 13, 15, 17, 19)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def both(sites):
    return set(sites) | {MODULUS - site for site in sites}


def sum_free(sites):
    return all(x + y not in sites for x in sites for y in sites)


def available_sites(selected):
    holes = {MODULUS - site for site in selected}
    return [both((distance,)) - holes for distance in range(MODULUS)]


def pull_images(sites, multiplier):
    residues = [multiplier * i % MODULUS for i in range(PULL_LIMIT + 1)]
    require(0 not in residues[1:], f"Multiplier {multiplier} reaches zero")
    images = [sites[residue] for residue in residues]
    result = set()
    for a in range(1, PULL_LIMIT + 1):
        for b in range(a, PULL_LIMIT + 1 - a):
            image = images[a] | images[b] | images[a + b]
            if sum_free(image):
                result.add(frozenset(image))
    return result


def check_degree(selected, sites, pulls):
    pair, multiplier, marks = WITNESSES[selected]
    require(len(set(pair)) == 2 and set(pair) <= set(selected), f"Invalid pair for {selected}")
    images = pulls[multiplier]
    require(len(images) == 1 and set(pair) <= next(iter(images)), f"Invalid pull for {selected}")
    forced = tuple(sorted(next(iter(images))))
    red = both(pair)
    deletion = both(selected)
    require(len(deletion) == 8, f"Invalid deletion offsets for {selected}")

    hits = [
        {shift for shift in range(PERIOD) if (shift + site) % PERIOD in marks}
        for site in range(MODULUS)
    ]
    require(min(map(len, hits)) >= 12, f"Too few translates for {selected}")

    holes = deletion - set(selected)
    checked = 0
    permitted = 0
    for a in range(1, MODULUS):
        for b in range(1, MODULUS - a):
            c = MODULUS - a - b
            gaps = (a, b, c)
            checked += 1
            direct = sum_free(sites[a] | sites[b] | sites[c])
            hole_test = sum(gap in holes for gap in gaps) >= 2 or set(gaps) <= set(selected)
            require(direct == hole_test, f"Gap tests disagree for {selected} at {gaps}")
            if not direct:
                continue
            permitted += 1
            require(red.intersection(gaps) or a == b == c == 182, f"Missing red distance at {gaps}")
            require(deletion.intersection((a, a + b)), f"Missing incident deletion at {gaps}")
            require(not hits[0] & hits[a] & hits[a + b], f"Triangle candidate in translate at {gaps}")

    expected = 19 if selected[0] == 182 else 25
    require(checked == 148_240 and permitted == expected, f"Unexpected gap counts for {selected}")
    print(f"{selected} u={multiplier} forced={forced} gaps={permitted}/{checked}")


def check_joint(pulls, selected):
    left, right = {390, 468}, {234, 312, 390}
    require(all(left <= image for image in pulls[1]), f"Missing first forced set for {selected}")
    require(all(right <= image for image in pulls[5]), f"Missing second forced set for {selected}")
    require(left & right and not sum_free(left | right), f"No joint contradiction for {selected}")


def main():
    degree = set()
    direct = 0
    joint = 0
    for extras in EXTRAS:
        endpoint_pairs = [(label, MODULUS - label) for label in (182, *extras)]
        for selected in product(*endpoint_pairs):
            sites = available_sites(selected)
            pulls = {multiplier: pull_images(sites, multiplier) for multiplier in MULTIPLIERS}
            if any(not images for images in pulls.values()):
                direct += 1
            elif selected in WITNESSES:
                check_degree(selected, sites, pulls)
                degree.add(selected)
            else:
                check_joint(pulls, selected)
                joint += 1

    require(degree == WITNESSES.keys(), "The six degree witnesses did not all occur")
    require((direct, joint, len(degree)) == (40, 2, 6), "Unexpected orientation counts")
    print(f"Orientations: {direct} direct, {joint} joint, {len(degree)} degree")


if __name__ == "__main__":
    main()
