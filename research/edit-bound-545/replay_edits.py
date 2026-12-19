"""Check 23 × 6 raw packing trees against the public fixed sites.

Each row-hue.txt starts with site 546 in that hue. Arrivals are confirmed
site-hue pairs, newest first. A charge reserves one or two fixed sites and
forces at least one change there. The supports must be disjoint on each path.
A split instead tries every possible replacement hue at each departure site.
"""

import argparse
from collections import Counter
from pathlib import Path
import re

DATA = Path(__file__).resolve().parents[2] / "lean/ClassicalSchur/LockedData545.lean"
HUES = range(6)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_patterns(source):
    body, names = source.split("def cores : List (List Nat) :=")
    order = ",".join(f"pattern{i}" for i in range(1, 24))
    require("".join(names.split()) == f"[{order}]endClassicalSchur.Locked545",
            "unexpected core order")
    blocks = body.split("private def pattern")[1:]
    require(len(blocks) == 23, "expected 23 patterns")
    rows = []
    for i, block in enumerate(blocks, 1):
        label, digits = block.split(" : List Nat :=")
        require(label == str(i), "unexpected row number")
        for part in digits.split("++"):
            require(re.fullmatch(r"\s*\[\s*[0-6](?:\s*,\s*[0-6])*\s*\]\s*", part),
                    f"invalid pin list in row {i}")
        row = tuple(map(int, re.findall("[0-6]", digits)))
        require(len(row) == 545, f"incorrect length in row {i}")
        rows.append((-1, *row))  # site 1 is at index 1
    return rows


def parse(text):
    tokens = iter(text.replace("(", " ( ").replace(")", " ) ").split())

    def take():
        token = next(tokens, None)
        require(token is not None, "unexpected end of tree")
        return token

    def expect(s):
        token = take()
        require(token == s, f"expected {s}, found {token[:20]}")

    def number():
        token = take()
        require(re.fullmatch("[0-9]+", token), "expected decimal field")
        return int(token)

    def six():
        expect("(")
        expect("rsix")
        children = tuple(node() for _ in HUES)
        expect(")")
        return children

    def node():
        start = take()
        if start == ".done":
            return None
        require(start == "(", "expected .done or a parenthesized tree")
        tag = take()
        if tag == "rechain":
            n = number()
            token = take()
            require(re.fullmatch("0x[0-9A-Fa-f]+", token), "expected hex payload")
            bits = int(token, 16)
            require(bits.bit_length() <= 24 * n, "unused high payload bits")
            result = (tag, n, bits, node())
        elif tag == ".split":
            u, v, a = number(), number(), number()
            result = (tag, u, v, a, ((u, six()), (v, six())))
        elif tag == "rsingle":
            u, a = number(), number()
            result = (tag, u, u, a, ((u, six()),))
        else:
            raise ValueError(f"unknown constructor {tag[:20]}")
        expect(")")
        return result

    tree = node()
    require(next(tokens, None) is None, "trailing tokens")
    return tree


def schur(x, y, z):
    a, b, c = sorted((x, y, z))
    return a + b == c


def replay(tree, pins, endpoint, bound):
    stats, leaves = Counter(), Counter()

    def visit(node, arrivals, used, paid):
        def ref(index):
            if index >= len(arrivals):
                raise ValueError(f"arrival {index} out of range")
            return arrivals[index]

        def edge(u, v, t, j):
            require(1 <= u <= 545 and 1 <= v <= 545, "ordinary blocker out of range")
            require(pins[u] == pins[v] == j, "ordinary blocker lacks matching fixed pins")
            # A repeated target needs only u = 2t. The format may also reserve v.
            require(schur(u, v, t) or u == 2 * t, "no ordinary sum for blocker")

        while node is not None and node[0] == "rechain":
            _, n, bits, node = node
            stats["chains"] += 1
            # Read 10 + 10 + 4 bits per charge, low fields first.
            for _ in range(n):
                u, v, a = bits & 1023, (bits >> 10) & 1023, (bits >> 20) & 15
                bits >>= 24
                try:
                    t, j = ref(a)
                    require(1 <= u <= 545, "first pin out of range")
                    lost = {u}
                    if v == 0:  # Charge the arrival itself.
                        require(u == t and pins[u] in HUES and pins[u] != j,
                                "direct target is not a changed pin")
                        mode = "direct"
                    elif v <= 545:
                        edge(u, v, t, j)
                        lost.add(v)
                        mode = "double" if len(lost) == 1 else "pair"
                    else:
                        # A second arrival fixes the hue. Only u is charged.
                        s, k = ref(v - 546)
                        require(pins[u] == j == k, "cross-charge hue mismatch")
                        require(schur(s, t, u), "no sum through both arrivals")
                        mode = "cross"
                    require(used.isdisjoint(lost), "reused charged support")
                except ValueError as error:
                    context = f"{arrivals} charge {paid + 1} {(u, v, a)}"
                    raise ValueError(f"{context}: {error}") from error
                used.update(lost)
                paid += 1
                stats[mode] += 1

        if node is None:
            require(paid >= bound, f"{arrivals}: only {paid} charges, need {bound}")
            leaves[paid] += 1
            return

        tag, u, v, a, sides = node
        try:
            t, j = ref(a)
            edge(u, v, t, j)
        except ValueError as error:
            raise ValueError(f"{arrivals} split {(u, v, a)}: {error}") from error
        stats[tag] += 1
        # At least one endpoint leaves hue j. A split never consumes a pin.
        for x, children in sides:  # rsingle has two identical sides, visited once.
            for k in HUES:
                if k != j:
                    visit(children[k], ((x, k), *arrivals), used.copy(), paid)

    visit(tree, ((546, endpoint),), set(), 0)
    require(sum(leaves.values()) == 1 + 9 * stats[".split"] + 4 * stats["rsingle"],
            "incomplete branch coverage")
    return stats, leaves


def controls():
    pins = [0] * 546
    pins[2], pins[3] = 1, 6

    def check(text, bound=1):
        return replay(parse(text), pins, 0, bound)[1]

    # First 1 + 545 = 546, then 273 + 273 = 546.
    check("(rechain 2 0x44511088401 .done)", 2)
    direct = "(rechain 1 0x111 .done) "  # 273 departs from hue 0
    single = f"(rsingle 273 0 (rsix .done {direct * 5}))"
    require(check(single) == {1: 5}, "incorrect single-site split")
    # In the branch with site 1 in hue 1, charge site 2 using 1 + 1 = 2.
    cross = "(rechain 1 0x88802 .done)"
    left = "(rechain 1 0x1 .done) " * 4
    right = "(rechain 1 0x221 .done) " * 5
    split = f"(.split 1 545 0 (rsix .done {cross} {left}) (rsix .done {right}))"
    require(check(split) == {1: 10}, "incorrect two-site split")
    for bad in [
        split.replace(cross, ".done"),          # one short path
        split.replace("0x88802", "0x88c02"),  # mismatched arrival hues
        split.replace("0x88802", "0x89002"),  # missing arrival
        single.replace(direct, "", 1),         # missing branch
        direct,                                # 273 has no known departure at the root
        "(rechain 1 0x87c03 .done)",           # free site 3
        "(rechain 1 0x88001 .done)",           # 1 + 544 misses the endpoint
        "(rechain 2 0x88401088401 .done)",     # reused support
    ]:
        try:
            check(bad)
        except ValueError:
            continue
        raise ValueError(f"negative control accepted: {bad}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="raw files 1-0.txt through 23-5.txt")
    parser.add_argument("--bound", type=int, default=60, help="minimum charges per path")
    parser.add_argument("--pins", type=Path, default=DATA, help="public LockedData545.lean")
    args = parser.parse_args()
    totals, leaves = Counter(), Counter()
    path = args.pins
    try:
        require(args.bound >= 0, "bound must be nonnegative")
        controls()
        rows = read_patterns(path.read_text(encoding="utf-8"))
        for i, pins in enumerate(rows, 1):
            for j in HUES:
                path = args.directory / f"{i}-{j}.txt"
                tree = parse(path.read_text(encoding="ascii"))
                stats, counts = replay(tree, pins, j, args.bound)
                totals.update(stats)
                leaves.update(counts)
    except (OSError, ValueError, RecursionError) as error:
        parser.error(f"{path}: {error}")
    print(f"Verified 138 trees at bound {args.bound}")
    print("Active nodes and charge modes", dict(sorted(totals.items())))
    print("Leaves by charge count", dict(sorted(leaves.items())))


if __name__ == "__main__":
    main()
