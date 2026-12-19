"""Replay prefix and sparse-support refutations using ordinary Schur triples.

Each site's support multiplicity is at most its row's load. More than
(edits - 1) * load supports ensure that fewer than edits changes leave
some support untouched.
"""

import argparse
from collections import Counter
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[2]
PATTERNS = ROOT / "lean/ClassicalSchur/LockedData545.lean"
PRODUCTS = ROOT / "research/independent-site-family/packing3072/products.txt"
KEYS = tuple(map(str, range(1, 24)))
COLOURS = range(6)
BITS = tuple(1 << hue for hue in COLOURS)
ALL_COLOURS = sum(BITS)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(items):
    obj = {}
    for key, value in items:
        require(key not in obj, f"duplicate JSON key {key!r}")
        obj[key] = value
    return obj


def fields(obj, expected, label):
    require(isinstance(obj, dict) and obj.keys() == set(expected), f"{label}: wrong fields")


def integer(value, lo, hi, label):
    require(type(value) is int and lo <= value <= hi, f"{label}: expected integer in {lo}..{hi}")
    return value


def patterns():
    source = PATTERNS.read_text(encoding="utf-8")
    head, sep, tail = source.partition("\ndef cores : List (List Nat) :=\n")
    require(sep, "missing Lean core list")
    order = "".join(tail.split("end ClassicalSchur.Locked545", 1)[0].split())
    require(order == "[" + ",".join(f"pattern{i}" for i in KEYS) + "]", "wrong Lean core list")
    chunks = re.split(r"^private def pattern(\d+) : List Nat :=\n", head, flags=re.M)
    require(tuple(chunks[1::2]) == KEYS, "expected 23 ordered Lean patterns")
    result = {}
    block = r"\[\s*[0-6](?:\s*,\s*[0-6])*\s*\]"
    for key, text in zip(KEYS, chunks[2::2], strict=True):
        require(re.fullmatch(rf"{block}(?:\s*\+\+\s*{block})*", text.strip()),
                f"pattern {key}: malformed Lean pattern")
        word = bytes(map(int, re.findall(r"[0-6]", text)))
        require(len(word) == 545 and set(COLOURS) <= set(word), f"pattern {key}: invalid pin data")
        result[key] = bytes([6]) + word
    require(len(set(result.values())) == 23, "expected 23 distinct Lean patterns")
    return result


def proper(word):
    n = len(word) - 1
    return all(word[x] != word[y] or word[x] != word[x + y]
               for x in range(1, n // 2 + 1) for y in range(x, n + 1 - x))


def controls_for_545(words):
    # The public products supply proposed witnesses. Verify them directly against
    # the Lean pins and every Schur sum.
    pending = {key: tuple(word.index(c) for c in COLOURS) for key, word in words.items()}
    pinned = {key: tuple((i, c) for i, c in enumerate(word) if c < 6)
              for key, word in words.items()}
    controls = {}
    with PRODUCTS.open(encoding="ascii") as stream:
        for line in stream:
            for row in line.split():
                domains = bytes.fromhex(row)
                require(len(domains) == 545 and all(1 <= d <= ALL_COLOURS for d in domains),
                        "malformed public product")
                sample = [-1] + [(d & -d).bit_length() - 1 for d in domains]
                matched = []
                for key, anchors in pending.items():
                    labels = tuple(sample[i] for i in anchors)
                    if len(set(labels)) != 6 or any(sample[i] != labels[c] for i, c in pinned[key]):
                        continue
                    witness = [-1] + [labels.index(c) for c in sample[1:]]
                    if proper(witness):
                        controls[key] = witness
                        matched.append(key)
                for key in matched:
                    del pending[key]
                if not pending:
                    return controls
    raise ValueError(f"missing proper 545 controls for patterns {', '.join(pending)}")


class Propagation:
    def __init__(self, length):
        self.length = length
        self.doubles = [[] for _ in range(length + 1)]
        self.triples = [[] for _ in range(length + 1)]
        for x in range(1, length // 2 + 1):
            self.doubles[x].append(2 * x)
            self.doubles[2 * x].append(x)
            for y in range(x + 1, length + 1 - x):
                z = x + y
                self.triples[x].append((y, z))
                self.triples[y].append((x, z))
                self.triples[z].append((x, y))

    def close(self, domains, pending):
        # A double has two distinct sites. A triple with two fixed equal hues
        # removes that hue from its third site. Newly fixed sites go on the queue.
        for x in pending:
            bit = domains[x]
            for y in self.doubles[x]:
                old = domains[y]
                if old & bit:
                    new = old ^ bit
                    if not new:
                        return None
                    domains[y] = new
                    if not new & (new - 1):
                        pending.append(y)
            for y, z in self.triples[x]:
                if domains[y] != bit:
                    if domains[z] != bit:
                        continue
                    z = y
                old = domains[z]
                if old & bit:
                    new = old ^ bit
                    if not new:
                        return None
                    domains[z] = new
                    if not new & (new - 1):
                        pending.append(z)
        return domains

    def seed(self, word, pins):
        domains = [0] + [ALL_COLOURS] * self.length
        for site in pins:
            domains[site] = BITS[word[site]]
        return self.close(domains, list(pins))

    def branch(self, domains, site, bit):
        child = domains.copy()
        child[site] = bit
        return self.close(child, [site])


def positive(control, domains, label):
    require(domains is not None, f"{label}: contradiction through 545")
    require(all(domains[i] & BITS[control[i]] for i in range(1, 546)),
            f"{label}: propagation removed a colour from the proper 545 control")


def pivot_tree(oracle, domains, hints, label):
    used = leaves = 0

    def visit(state):
        nonlocal used, leaves
        if state is None:
            leaves += 1
            return
        require(used < len(hints), f"{label}: missing pivot at open node {used + 1}")
        site = hints[used]
        used += 1
        available = state[site]
        require(available.bit_count() >= 2, f"{label}: pivot {used} at fixed site {site}")
        for bit in BITS:
            if available & bit:
                visit(oracle.branch(state, site, bit))

    visit(domains)
    require(used == len(hints), f"{label}: {len(hints) - used} unused pivot hints")
    return used, leaves


def family_supports(family, words):
    fields(family, ("edits", "cutoff", "patterns"), "family")
    cutoff = integer(family["cutoff"], 1, 545, "family cutoff")
    edits = integer(family["edits"], 1, cutoff, "forced minimum edits")
    rows = family["patterns"]
    fields(rows, KEYS, f"{edits}-edit family patterns")
    banks = {}
    for key, word in words.items():
        row = rows[key]
        label = f"{edits}-edit family, pattern {key}"
        fields(row, ("load", "cores"), label)
        cores = row["cores"]
        require(isinstance(cores, list) and cores, f"{label}: expected a nonempty support bank")
        load = integer(row["load"], 1, len(cores), f"{label} load")
        require(len(cores) > (edits - 1) * load,
                f"{label}: too few supports for the claimed load and minimum edits")
        seen = set()
        multiplicity = Counter()
        for core in cores:
            require(isinstance(core, list) and core, f"{label}: expected a nonempty support")
            sites = tuple(sorted(integer(i, 1, cutoff, f"{label} site") for i in core))
            require(len(set(sites)) == len(sites), f"{label}: repeated site in support")
            require(sites not in seen, f"{label}: duplicate support")
            require(all(word[i] < 6 for i in sites), f"{label}: support uses an unpinned site")
            seen.add(sites)
            multiplicity.update(sites)
        require(max(multiplicity.values()) <= load, f"{label}: support multiplicity exceeds load")
        banks[key] = sorted(seen)
    return edits, cutoff, banks


def compare_shortcuts(oracle, words):
    """Guard against confusing the older product's pins with pattern 23."""
    source = (PATTERNS.parent / "Product2517Certificate.lean").read_text(encoding="utf-8")
    line = next((s for s in source.splitlines() if s.startswith("def product2517Pins ")), "")
    products = PRODUCTS.read_text(encoding="ascii").splitlines()
    require(len(products) == 3072, "unexpected product count")
    row = bytes.fromhex(products[2516])
    require(len(row) == 545 and all(0 < b < 64 for b in row), "malformed product 2517")
    pins = {i: c for c in COLOURS for i, b in enumerate(row[:158], 1) if b == BITS[c]}
    expected = "[" + ", ".join(f"({i}, {c})" for i, c in pins.items()) + "]"
    require(len(pins) == 140 and max(pins) == 158, "changed product pins")
    require(line.partition(":=")[2].strip() == expected, "product 2517 disagrees with Lean pins")
    word = words["23"]
    require(sorted(i for i in pins if word[i] == 6) == [81, 138], "changed free sites")
    prefix = [i for i in range(1, 159) if word[i] < 6]
    root = oracle.seed(word, prefix)
    require(root is not None and root[286] & BITS[2]
            and oracle.branch(root, 286, BITS[2]) is not None,
            "expected pattern 23 to survive the single split at 286")
    for length, expected in ((171, {"23"}), (172, set())):
        survivors = set()
        for key, word in words.items():
            fixed = [i for i in range(1, length + 1) if word[i] < 6]
            if oracle.seed(word, fixed) is not None:
                survivors.add(key)
        require(survivors == expected, f"unexpected propagation result at {length}")
    print("Checked product 2517 pins, pattern 23 branch and the unbranched 171/172 controls")


def replay(data):
    fields(data, ("cutoff", "pivots", "families"), "receipt")
    cutoff = integer(data["cutoff"], 1, 545, "prefix cutoff")
    hints = data["pivots"]
    require(isinstance(hints, dict) and set(hints) <= set(KEYS), "invalid pivot pattern keys")
    for key, pivots in hints.items():
        require(isinstance(pivots, list), f"pattern {key}: expected a pivot list")
        for pivot in pivots:
            integer(pivot, 1, 546, f"pattern {key} pivot")
    require(isinstance(data["families"], list) and data["families"], "expected support families")

    words = patterns()
    families = [family_supports(family, words) for family in data["families"]]
    require(cutoff == 100 and [(e, n) for e, n, _ in families] ==
            [(2, 178), (3, 210), (4, 255), (5, 272)], "unexpected prefix bounds")
    controls = controls_for_545(words)
    old, new = Propagation(545), Propagation(546)
    compare_shortcuts(new, words)
    double_check = Propagation(2)
    require(double_check.seed([6, 0, 0], (1, 2)) is None
            and double_check.seed([6, 0, 6], (1,))[2] == ALL_COLOURS ^ BITS[0]
            and double_check.seed([6, 6, 0], (2,))[1] == ALL_COLOURS ^ BITS[0],
            "failed elementary double checks")

    cuts = leaves = 0
    for key, word in words.items():
        label = f"pattern {key}, cutoff {cutoff}"
        pins = tuple(i for i in range(1, cutoff + 1) if word[i] < 6)
        positive(controls[key], old.seed(word, pins), label)
        n, k = pivot_tree(new, new.seed(word, pins), hints.get(key, ()), label)
        cuts += n
        leaves += k
    print(f"Cutoff {cutoff}: 23 refutations, {cuts} pivots, {leaves} conflicting leaves")

    for edits, cutoff, banks in families:
        total = 0
        for key, supports in banks.items():
            word = words[key]
            for i, pins in enumerate(supports, 1):
                label = f"{edits}-edit family, pattern {key}, support {i}"
                positive(controls[key], old.seed(word, pins), label)
                require(new.seed(word, pins) is None, f"{label}: no contradiction through 546")
                total += 1
        print(f"Cutoff {cutoff}, at least {edits} edits: {total} support refutations over 23 patterns")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.receipt.read_text(encoding="utf-8"), object_pairs_hook=unique_object)
        replay(data)
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
