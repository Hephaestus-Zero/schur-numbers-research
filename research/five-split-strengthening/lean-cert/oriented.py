"""Replay endpoint orientation filters on the folded three-split catalogue.

Run from the repository root:
    uv run --no-project --offline python -B \
        research/five-split-strengthening/lean-cert/oriented.py

EMPIRICALLY VERIFIED on the 36,585 original supports:
    Baseline                            42,998 core orbits, 88 exceptions
    Some pair                           39,794 core orbits, 88 exceptions
    Every pair                          39,730 core orbits, 88 exceptions
    Every pair and terminal sums        39,642 core orbits,  0 exceptions
    Every pair and block sums           39,730 core orbits, 88 exceptions
    Every pair and both sum checks      39,641 core orbits,  0 exceptions
    Both sum checks and two-split test  39,585 core orbits,  0 exceptions

The ordinary sum filters check the low endpoints whose high endpoint is
chosen, and each chosen block with its matched endpoints.
"""

import csv
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

SOURCE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SOURCE))
from cores import M, UNITS, extras, fold, image, partitions, supports, thirds

FILTERS = (
    "baseline", "some pair", "every pair", "every pair and terminal sums",
    "every pair and block sums", "every pair and both sum checks",
)


def ordinary_sum_free(labels):
    return all(a + b not in labels for a, b in combinations_with_replacement(labels, 2))


def unit_images(support, labels):
    # A unit fixing the folded support labels can permute its extra labels.
    # Transport all units, including those that repeat the support.
    for u in UNITS:
        target = tuple(fold(u * y) for y in support)
        images = {fold(u * x): bit for x, bit in labels.items()}
        yield target, images


def signatures(support, blocks, labels, transports):
    """Return allowed extras as one mask per block for each shared orientation."""
    pair_data = [
        [
            (i, j, labels.get(fold(support[i] + support[j]), 0)
                | labels.get(fold(support[i] - support[j]), 0))
            for i, j in combinations_with_replacement(block, 2)
        ]
        for block in blocks
    ]
    weak, strong, terminal, local, joint = set(), set(), set(), set(), set()
    for actual, image_bits in transports:
        for high in product((False, True), repeat=len(support)):
            endpoints = tuple(M - y if h else y for y, h in zip(actual, high))
            terminal_ok = ordinary_sum_free({y for y, h in zip(actual, high) if h})
            blocks_ok = True
            weak_masks, strong_masks, local_masks = [], [], []
            for block, pairs in zip(blocks, pair_data):
                allowed, rejected, ordinary = 0, 0, 0
                for i, j, candidates in pairs:
                    p, q = endpoints[i], endpoints[j]
                    total = p + q
                    witness = image_bits.get(fold(total - M), 0) if total > M else 0
                    assert witness & ~candidates == 0
                    allowed |= witness
                    rejected |= candidates & ~witness
                    ordinary |= image_bits.get(fold(p - q), 0)
                    if total < M:
                        ordinary |= image_bits.get(fold(total), 0)
                weak_masks.append(allowed)
                strong_masks.append(allowed & ~rejected)
                local_masks.append(allowed & ~rejected & ~ordinary)
                blocks_ok &= ordinary_sum_free({endpoints[i] for i in block})
            weak.add(tuple(weak_masks))
            strong.add(tuple(strong_masks))
            if terminal_ok:
                terminal.add(tuple(strong_masks))
            if blocks_ok:
                local.add(tuple(local_masks))
                if terminal_ok:
                    joint.add(tuple(local_masks))
    return weak, strong, terminal, local, joint


def maximal(masks):
    """Remove masks whose extras are also permitted by another orientation."""
    ordered = sorted(masks, key=lambda row: -sum(mask.bit_count() for mask in row))
    result = []
    for row in ordered:
        if not fits(row, result):
            result.append(row)
    return result


def fits(bits, masks):
    return any(all(e & ~m == 0 for e, m in zip(bits, row)) for row in masks)


def enumerate_cores():
    accepted = {}
    support_count = 0
    actual_supports = set()
    for s in supports():
        support_count += 1
        labels = {x: 1 << i for i, x in enumerate(sorted(thirds(s) - set(s)))}
        transports = list(unit_images(s, labels))
        actual_supports.update(tuple(sorted(actual)) for actual, _ in transports)
        for part in partitions(s):
            blocks = [tuple(i for i, y in enumerate(s) if y in p) for p in part]
            masks = [maximal(group) for group in signatures(s, blocks, labels, transports)]
            options = [
                [(core, sum(labels.get(x, 0) for x in core)) for core in extras(p, s)]
                for p in part
            ]
            for entries in product(*options):
                cores, bits = zip(*entries)
                if len(set().union(*cores)) != sum(map(len, cores)):
                    continue
                key = tuple(sorted(core for core in cores if core))
                flags = accepted.get(key, 1)
                for i, group in enumerate(masks, start=1):
                    if flags & 1 << i == 0 and fits(bits, group):
                        flags |= 1 << i
                accepted[key] = flags
    assert support_count == 659
    assert len(actual_supports) == 36585
    assert len(accepted) == 57819
    return accepted


def catalogue(accepted):
    # Merge flags across all representative-labelled occurrences of an orbit.
    # Plausibility only needs one occurrence, so take the union of flags.
    seen, result = set(), {}
    for core in sorted(accepted):
        if core in seen:
            continue
        images = {tuple(sorted(image(group, u) for group in core)) for u in UNITS}
        seen.update(images & accepted.keys())
        flags = 0
        for row in images:
            flags |= accepted.get(row, 0)
        result[core] = flags
    assert len(result) == 42998
    return result


def read_exceptions():
    with (SOURCE / "exceptions.csv").open(encoding="utf-8", newline="") as source:
        return {
            tuple(sorted(tuple(map(int, group.split()))
                         for group in record["nonempty_colour_cores"].split("|"))):
            int(record["case"])
            for record in csv.DictReader(source)
        }


def excludes_two(core):
    """Check that every {182, k} leaves a triangle with two labels outside it."""
    possible = set(range(1, M // 2)) - {M // 3}
    for group in core:
        for y, z in combinations_with_replacement(group, 2):
            if M // 3 in (y, z):
                continue
            if fold(y + z) in group or fold(y - z) in group:
                # To hit all such pairs, k must occur in every one of them.
                possible.intersection_update((y, z))
                if not possible:
                    return True
    return False


def main():
    cases = catalogue(enumerate_cores())
    exceptions = read_exceptions()
    assert len(exceptions) == 88 and exceptions.keys() <= cases.keys()
    results = {
        name: {core for core, flags in cases.items() if flags & 1 << i}
        for i, name in enumerate(FILTERS)
    }
    results["both sum checks and two-split exclusion"] = {
        core for core in results[FILTERS[-1]] if excludes_two(core)
    }
    for name, surviving in results.items():
        remaining = sorted(exceptions[core] for core in surviving & exceptions.keys())
        print(f"{name}: {len(surviving)} core orbits, {len(remaining)} exceptions",
              flush=True)
        if 0 < len(remaining) < len(exceptions):
            print("  exception case indices:", *remaining)


if __name__ == "__main__":
    main()
