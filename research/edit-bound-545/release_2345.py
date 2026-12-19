"""Check the six pattern-4 domains for mask 2345 and optionally emit DIMACS."""

import argparse
import ast
import re
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from runpy import run_path

CHECKS = run_path(str(Path(__file__).with_name("release_counts.py")))
require = CHECKS["require"]
sum_free = CHECKS["sum_free"]
OLD = set(range(1, 546))
RELEASED = {2, 3, 4, 5}
SOURCE = Path("lean/ClassicalSchur/Release2345.lean")
COMMON = {7: 4, 34: 2, 98: 3, 205: 0, 281: 0, 378: 1, 380: 2}
CENSUS = ({}, COMMON | {265: 0, 388: 3, 448: 3}, COMMON | {512: 3})


def hull(pins):
    """Try the added site in every position of a Schur sum, including doubles."""
    return {x for x in OLD if sum_free(pins | {x})}


def domains(root, core):
    # Read the exact six lists used in the Lean theorem.
    text = (root / SOURCE).read_text(encoding="utf-8")
    match = re.search(r"def omitted\b[^!]+!(\[.*?\])\s*def left\b", text, re.DOTALL)
    require(match is not None, "missing omission lists")
    omitted = list(map(set, ast.literal_eval(match[1])))
    require(len(omitted) == 6 and all(len(o) == 4 for o in omitted), "bad omission lists")
    frozen = [{x for x in OLD if core[x-1] == label} for label in (2, 0)]
    h0, h1 = map(hull, frozen)
    require((len(h0), len(h1), len(h0 | h1)) == (96, 103, 189), "unexpected hulls")
    require(sum_free(h1), "hue 1 hull is not sum-free")
    require(all(any(546-x in p for x in p) for p in frozen), "unblocked frozen endpoint")
    require(all(o <= h0 and sum_free(h0 - o) for o in omitted), "bad hue 0 cut")
    sets = [(OLD - (h0 - o) - h1) | {546} for o in omitted]
    require(list(map(len, sets)) == [361, 361, 361, 359, 360, 360], "wrong residual sizes")
    inclusions = {(a, b) for a in range(6) for b in range(6) if sets[a] < sets[b]}
    require(inclusions == {(3, 4), (4, 1), (3, 1), (5, 2)}, "wrong domain inclusions")

    # Enumerate every possible intersection of the old hue 0 class with
    # the vertices occurring in a conflict inside its hull.
    edges = [{a, b, a+b} - frozen[0]
             for a, b in combinations_with_replacement(h0, 2) if a+b in h0]
    active = sorted(set().union(*edges))
    require(len(edges) == 9 and len(active) == 8, "unexpected conflict graph")
    require(all(len(e) == 2 for e in edges), "expected two nonfixed sites per sum")
    require(all(o <= set(active) for o in omitted), "nonlocal omission")
    states = 0
    for bits in product((0, 1), repeat=len(active)):
        zero = {x for x, b in zip(active, bits) if b}
        if any(e <= zero for e in edges):
            continue
        states += 1
        require(any(o.isdisjoint(zero) for o in omitted), "no compatible cover")
    require(states == 52, "unexpected number of independent sets")
    return sets


def example(core, original, edits):
    word = list(original)
    for x, d in edits.items():
        require(core[x-1] == 6 and word[x] != d, f"invalid edit at {x}")
        word[x] = d
    relabel = CHECKS["TARGET_TO_CORE"]
    require(all(core[x-1] in (6, relabel[word[x]]) for x in OLD), "wrong pins")
    classes = [{x for x in OLD if word[x] == d} for d in range(6)]
    require(all(map(sum_free, classes)), "improper witness")
    return word, classes


def maximal_domains(word):
    options, maximal = CHECKS["maximal_transfers"](word, RELEASED, range(6))
    sites = {x for x in OLD if word[x] in RELEASED}
    return options, {frozenset(sites - s | {546}) for s in maximal}


def check_examples(core, sets):
    original = CHECKS["complete"](core)
    common_moves = None
    for index, edits in enumerate(CENSUS):
        word, classes = example(core, original, edits)
        _, _, changes = CHECKS["check_release_counts"](word)
        # Direct sums independently recover all 91 directed changes.
        actual = {(x, d) for d, c in enumerate(classes) for x in hull(c) - c}
        require(actual == changes, "wrong single-site changes")
        moves = {(x, d) for x, d in actual if d < 2 <= word[x]}
        if common_moves is None:
            common_moves = moves
        require(moves == common_moves, "different 2345 changes")
        options, residuals = maximal_domains(word)
        require(len(options) == len(moves) == 15, "expected 15 distinct candidates")
        require(residuals == {frozenset(sets[index])}, "different threshold domain")

    # The count-free bound of three is attained at a single proper source.
    word, _ = example(core, original, {98: 3, 448: 3})
    _, residuals = maximal_domains(word)
    require(residuals == {frozenset(sets[i]) for i in (0, 3, 5)}, "missing maximum")

    # Two destinations for one candidate do not count as two movable sites.
    word, _ = example(core, original, {185: 1, 341: 2})
    options, residuals = maximal_domains(word)
    require(len(options) == 15 and sum(map(len, options.values())) == 16
            and set(options[341]) == {0, 1} and len(residuals) == 1, "bad overlap control")

    # The next larger threshold can fail, even with all six populations fixed.
    word, classes = example(core, original, {98: 3, 203: 0, 205: 0, 77: 1})
    require(tuple(map(len, classes)) == CHECKS["POPULATIONS"], "changed populations")
    options, residuals = maximal_domains(word)
    require(len(options) == 16 and len(residuals) > 1, "missing threshold counterexample")
    require(options[98] == options[281] == [0] and 183 in classes[0], "missing conflict")


def clauses(sites, k=4):
    """Site i (zero-based in sorted sites) has variables ki+1 through ki+k."""
    ids = {x: tuple(range(k*i+1, k*i+k+1)) for i, x in enumerate(sites)}
    for row in ids.values():
        yield row
        for p, q in combinations(row, 2):
            yield (-p, -q)
    # Relabel the four residual colours to put the endpoint in colour zero.
    yield (ids[max(sites)][0],)
    for x, y in combinations_with_replacement(sites, 2):
        if x + y in ids:
            for a, b, c in zip(ids[x], ids[y], ids[x+y]):
                yield (-a, -c) if x == y else (-a, -b, -c)


def tiny_checks():
    """Compare every Boolean assignment with direct colouring and sum checks."""
    for sites, k, expected in [([1, 2], 1, 0), ([1, 2, 3], 4, 12),
                               ([1, 3, 4], 4, 15), ([1, 2, 3, 4], 2, 1),
                               ([1, 2, 3, 4, 5], 2, 0)]:
        rows = list(clauses(sites, k))
        good = 0
        for bits in range(1 << (k * len(sites))):
            def value(i):
                return bool(bits & (1 << (i - 1)))

            accepted = all(any(value(abs(a)) == (a > 0) for a in row) for row in rows)
            groups = [{x for i, x in enumerate(sites) if value(i*k+d+1)} for d in range(k)]
            proper = (max(sites) in groups[0]
                      and all(sum(x in g for g in groups) == 1 for x in sites)
                      and all(x+y not in g for g in groups for x in g for y in g))
            require(accepted == proper, f"CNF mismatch on {sites}, {k} hues, bits {bits}")
            good += accepted
        require(good == expected, f"bad control on {sites}")


def check_formulas(sets, directory):
    if directory:
        directory.mkdir(parents=True, exist_ok=True)
    for k, domain in enumerate(sets):
        sites = sorted(domain)
        rows = list(clauses(sites))
        # Count triples independently by their sum, separating the doubles.
        pairs = [(x, z-x) for z in sites for x in range(1, z//2 + 1)
                 if x in domain and z-x in domain]
        doubles = sum(x == y for x, y in pairs)
        require(len(rows) == 7*len(sites) + 1 + 4*len(pairs), "wrong clause count")
        require(sum(len(r) == 2 for r in rows) == 6*len(sites) + 4*doubles,
                "wrong number of binary clauses")
        if directory:
            with (directory / f"2345-{k}.cnf").open("w", encoding="ascii") as out:
                print("c sites", *sites, file=out)
                print("p cnf", 4*len(sites), len(rows), file=out)
                for row in rows:
                    print(*row, 0, file=out)
        print(f"Domain {k} has {len(sites)} sites, {4*len(sites)} variables, "
              f"{len(rows)} clauses and {doubles} doubles.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="checkout containing the Lean sources")
    parser.add_argument("--cnf-dir", type=Path, help="write 2345-0.cnf through 2345-5.cnf")
    args = parser.parse_args()
    try:
        tiny_checks()
        root = args.root if args.root is not None else CHECKS["find_root"]()
        core = CHECKS["read_pattern"](root)
        sets = domains(root, core)
        check_examples(core, sets)
        check_formulas(sets, args.cnf_dir)
    except (OSError, ValueError, SyntaxError) as error:
        parser.error(str(error))
    print("52 independent states checked. Count controls yield 0, 1 and 2.")
    print("One source attains domains 0, 3 and 5. Colourability remains open.")


if __name__ == "__main__":
    main()
