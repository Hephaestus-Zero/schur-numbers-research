"""Check one synthetic completion of pattern 4 and enumerate its maximal transfers."""

import argparse
import re
from collections import Counter
from itertools import combinations, product
from pathlib import Path

SIZE = 545
HUES = range(6)
FREE = 6
PATTERNS = Path("lean/ClassicalSchur/LockedData545.lean")
EXAMPLE = Path("lean/ClassicalSchur/ReleaseExample545.lean")
TARGET_TO_CORE = (2, 0, 1, 3, 4, 5)
# Core hue digits at the free sites of pattern 4, in ascending site order.
FREE_CHOICES = (
    "110043345121411120210411251121111101444431011001442041313403"
    "114441444005400244115403121241450141041200541430011113414001"
    "02"
)
POPULATIONS = (81, 89, 124, 63, 116, 72)
# Released mask, old released sites, new directed site-hue pairs.
TARGET = (
    ("0135", 305, 19), ("0345", 332, 33), ("0235", 340, 28),
    ("1235", 348, 33), ("0134", 349, 25), ("1345", 340, 31),
    ("0123", 357, 26), ("0145", 358, 32), ("0125", 366, 28),
    ("2345", 375, 15), ("0234", 384, 21), ("1234", 392, 18),
    ("0245", 393, 23), ("0124", 410, 16), ("1245", 401, 16),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def find_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / PATTERNS).is_file():
            return parent
    raise ValueError("could not locate the public locked patterns; use --root")


def read_pattern(root):
    source = (root / PATTERNS).read_text(encoding="utf-8")
    block = re.search(
        r"^private def pattern4 : List Nat :=\s*(.*?)^private def pattern5\b",
        source, re.MULTILINE | re.DOTALL,
    )
    require(block is not None, "missing public pattern 4")
    basic_list = r"\[\s*[0-6](?:\s*,\s*[0-6])*\s*\]"
    require(
        re.fullmatch(rf"{basic_list}(?:\s*\+\+\s*{basic_list})*", block[1].strip()),
        "unexpected syntax in public pattern 4",
    )
    core = tuple(map(int, re.findall(r"[0-6]", block[1])))
    require(len(core) == SIZE, "pattern 4 must have 545 sites")
    return core


def complete(core):
    require(len(FREE_CHOICES) == core.count(FREE), "wrong number of free-site choices")
    require(all(d in "012345" for d in FREE_CHOICES), "invalid free-site hue")
    require(sorted(TARGET_TO_CORE) == list(HUES), "invalid hue relabelling")
    choices = iter(map(int, FREE_CHOICES))
    word = tuple(next(choices) if d == FREE else d for d in core)
    core_to_target = {d: h for h, d in enumerate(TARGET_TO_CORE)}
    # Use position zero as padding so indices are the mathematical sites.
    target_word = (-1, *(core_to_target[d] for d in word))
    require(
        all(d == FREE or TARGET_TO_CORE[target_word[x]] == d
            for x, d in enumerate(core, 1)),
        "word does not complete pattern 4",
    )
    return target_word


def check_lean_example(root, word):
    """Cross-check the separately encoded numerical witness in the Lean proof."""
    source = (root / EXAMPLE).read_text(encoding="utf-8")
    match = re.search(r"private def countWord := readWord\s+(0x[0-9a-f]+)\b", source)
    require(match is not None, "missing packed example in Lean")
    packed = sum(word[x] << (3 * x) for x in range(1, SIZE + 1))
    require(int(match[1], 16) == packed, "packed Lean example differs from the free-site choices")


def blocked_changes(word):
    """Verify properness and find assignments blocked by an ordinary sum."""
    blocked = set()
    for a in range(1, SIZE // 2 + 1):
        for b in range(a, SIZE + 1 - a):
            z = a + b
            ha, hb, hz = word[a], word[b], word[z]
            require(
                not ha == hb == hz,
                f"monochromatic sum {a} + {b} = {z}",
            )
            if ha == hb:
                blocked.add((z, ha))
            if a == b:
                blocked.add((a, hz))
            else:
                if ha == hz:
                    blocked.add((b, ha))
                if hb == hz:
                    blocked.add((a, hb))
    return blocked


def check_release_counts(word):
    populations = tuple(word.count(d) for d in HUES)
    require(populations == POPULATIONS, f"unexpected hue populations {populations}")
    blocked = blocked_changes(word)
    changes = {
        (x, d)
        for x in range(1, SIZE + 1)
        for d in HUES
        if d != word[x] and (x, d) not in blocked
    }
    require(len(changes) == 91, f"expected 91 directed changes, found {len(changes)}")

    require(len({x for x, _ in changes}) == 88, "expected 88 distinct movable sites")
    masks = ["".join(map(str, group)) for group in combinations(HUES, 4)]
    require(sorted(row[0] for row in TARGET) == masks, "expected each four-colour mask once")

    rows = []
    for mask, expected_sites, expected_pairs in TARGET:
        released = set(map(int, mask))
        old_sites = sum(d in released for d in word[1:])
        foreign = {(x, d) for x, d in changes if word[x] in released and d not in released}
        require(
            (old_sites, len(foreign)) == (expected_sites, expected_pairs),
            f"mask {mask}: got {(old_sites, len(foreign))}, "
            f"expected {(expected_sites, expected_pairs)}",
        )
        if mask == "2345":
            split = tuple(sum(d == hue for _, d in foreign) for hue in (0, 1))
            require(split == (6, 9), f"mask 2345: unexpected frozen hue split {split}")
        if mask == "0134":
            sites = {x for x, d in foreign if d == 5}
            require(sites == {395}, f"mask 0134: unexpected hue-5 sites {sorted(sites)}")
        rows.append((mask, old_sites, len(foreign)))
    require(sum(row[1] for row in rows) == 10 * SIZE, "bad released-site total")
    require(sum(row[2] for row in rows) == 4 * len(changes), "bad crossing total")
    return populations, rows, changes


def sum_free(sites):
    return all(x + y not in sites for x in sites for y in sites)


def maximal_transfers(word, released, hues):
    """Return individual options and maximal site sets with assignment counts.

    The proper source uses one-based indexing. Only the frozen classes grow.
    """
    old = {x for x, d in enumerate(word) if x and d in released}
    pins = {d: {x for x, e in enumerate(word) if x and e == d}
            for d in hues if d not in released}
    options = {}
    active = set()
    for d, fixed in pins.items():
        candidates = {x for x in old if sum_free(fixed | {x})}
        for x in candidates:
            options.setdefault(x, []).append(d)
        possible = fixed | candidates
        for x in possible:
            for y in possible:
                if x + y in possible:
                    active.update({x, y, x + y} - fixed)

    # An omitted candidate outside active could always be added in any of its
    # allowed hues. Enumerate every choice on active, including omission.
    sites = sorted(options)
    choices = [options[x] + ([None] if x in active else []) for x in sites]
    feasible = Counter()
    for labels in product(*choices):
        moves = {x: d for x, d in zip(sites, labels) if d is not None}
        if all(sum_free(fixed | {x for x, e in moves.items() if e == d})
               for d, fixed in pins.items()):
            feasible[frozenset(moves)] += 1

    # Any feasible larger set has a feasible one-site enlargement by restriction.
    # Group by site set first so that the enlargement may reassign old choices.
    maximal = {s: count for s, count in feasible.items()
               if all(s | {x} not in feasible for x in active - s)}
    return options, maximal


def small_checks():
    # In these controls we prescribe the single released hue at the endpoint.
    for digits, expected in [
        ("010202012", {(1, 3, 7): False, (1, 5): False, (5, 7): True}),
        ("0120110", {(1, 7): False, (4,): False}),
    ]:
        word = (-1, *map(int, digits))
        options, maximal = maximal_transfers(word, {0}, range(3))
        old = {x for x, d in enumerate(word) if d == 0}
        require(set(options) == old, f"missing candidates for {digits}")
        actual = {tuple(sorted(s)): sum_free((old - s) | {len(word)}) for s in maximal}
        require(actual == expected, f"unexpected residuals for {digits}: {actual}")
    # Sending 3 to hue 2 blocks 1. Reassigning 3 to hue 1 allows both.
    _, maximal = maximal_transfers((-1, 0, 1, 0, 2), {0}, range(3))
    require(maximal == {frozenset({1, 3}): 1}, "missed reassignment on enlargement")
    # An empty frozen hue makes 1, 3, 4 individually and pairwise admissible.
    # Taking all three would create 1 + 3 = 4. Doubles also exclude 1, 2 and 2, 4.
    _, maximal = maximal_transfers((-1, 0, 1, 1, 0), {0, 1}, range(3))
    require({tuple(sorted(s)) for s in maximal} == {(1, 3), (1, 4), (2, 3), (3, 4)},
            "missed a double or three-site obstruction")


def check_transfers(word, rows, changes):
    results = []
    for mask, _, pairs in rows:
        released = set(map(int, mask))
        options, maximal = maximal_transfers(word, released, HUES)
        observed = {(x, d) for x, ds in options.items() for d in ds}
        expected = {(x, d) for x, d in changes if word[x] in released and d not in released}
        require(observed == expected and len(observed) == pairs, f"option mismatch for {mask}")
        profile = sorted((len(s), count) for s, count in maximal.items())
        sizes = [size for size, _ in profile]
        counts = [count for _, count in profile]
        results.append((mask, len(options), sizes, counts))
    totals = (sum(n for _, n, _, _ in results),
              sum(len(s) for _, _, s, _ in results),
              sum(sum(c) for _, _, _, c in results),
              sum(s == [n] for _, n, s, _ in results),
              sum(len(set(s)) > 1 for _, _, s, _ in results))
    require(totals == (361, 28, 31, 8, 7), f"unexpected totals {totals}")
    discarded = sum(size < max(sizes) for _, _, sizes, _ in results for size in sizes)
    require(discarded == 10, f"unexpected number of smaller maximal sets {discarded}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, help="checkout containing the public Lean patterns")
    args = parser.parse_args()
    try:
        small_checks()
        root = args.root if args.root is not None else find_root()
        word = complete(read_pattern(root))
        check_lean_example(root, word)
        populations, rows, changes = check_release_counts(word)
        transfers = check_transfers(word, rows, changes)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print("Proper completion of public pattern 4. Hue populations", *populations)
    print("mask released-sites foreign-pairs candidate-sites maximal-sizes assignment-counts")
    for (_, old, pairs), (mask, n, sizes, counts) in zip(rows, transfers):
        print(mask, old, pairs, n, sizes, counts)
    print("2345 split 6/9. 0134 new hue-5 site 395.")
    print(len(changes), "changes across 88 sites. All candidates feasible in 8 masks.")
    print("28 maximal site sets, 31 assignments. Keeping just the largest omits 10 sets.")


if __name__ == "__main__":
    main()
