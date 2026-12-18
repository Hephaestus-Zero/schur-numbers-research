"""Independent exact-type coverage audit for the published five-split join.

See INDEPENDENT.md for inputs, commands, checks and scope. This script uses only
the standard library and never executes any code from the evidence archive.
"""

import argparse
import csv
import io
import tarfile
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path

M = 546
COMMIT = "164eb8b51208766d977239b4d5362db397e995bb"
ARCHIVE_SHA = "35429e1ffb9a0480798889e7ee83c9df28c9d8e26174582ab531cdb487bd755f"
SNAPSHOT_SHA = "3c3ab06bfa9263b051d9537d9cf4495ad0a1e598e12975a691d33cc165468248"
JOIN_SHA = "6ca8bde4edbc3392e25036432c4149ca7c47424c381d6d848a7e73b5883f16d0"
TABLES = ("five.csv", "mixed.csv", "residual.csv")


def load_archive(path):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == ARCHIVE_SHA, f"Wrong archive digest for {path}"
    root = f"schur-numbers-research-{COMMIT}/research/schur-546/"
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        lines = archive.extractfile(root + "SHA256SUMS").read().decode().splitlines()
        manifest = {name: digest for digest, name in (line.split() for line in lines)}
        rows = {}
        for name in ("bridge.csv", "map.csv", *TABLES):
            member = "evidence/" + name
            content = archive.extractfile(root + member).read()
            assert sha256(content).hexdigest() == manifest[member], name
            rows[name] = list(csv.DictReader(io.StringIO(content.decode("ascii"))))
        return rows


def ints(x):
    return tuple(map(int, x.split()))


def key(r):
    return ints(r["support"]), ints(r["terminal_positions"])


def sum_free(s):
    return all(a + b not in s for a in s for b in s)


def fold(a):
    return min(a % M, -a % M)


def evidence(raw):
    valid = defaultdict(set)
    counts = Counter()
    for table in TABLES:
        ids = defaultdict(list)
        for r in raw[table]:
            e = int(r.get("id", r.get("type_set")))
            ids[e].append(r)
        assert sorted(ids) == list(range(1, len(ids) + 1))
        for e, rs in ids.items():
            if table == "residual.csv":
                assert sorted(int(r["partition"]) for r in rs) == list(
                    range(1, len(rs) + 1)
                )
                assert len({r["triangle_types"] for r in rs}) == 1
            else:
                assert len(rs) == 1
            if all(r["result"] == "excluded" for r in rs):
                valid[table].add(e)
                counts[table, e] = len(rs)
    return valid, counts


def audit_map(raw):
    """Check placement coordinates, record references and all listed outcomes."""
    statuses = {key(r): r["status"] for r in raw["bridge.csv"]}
    placements = {
        key(r): (ints(r["selected_sites"]), r["table"], ints(r["record_ids"]))
        for r in raw["map.csv"]
    }
    assert (
        len(statuses)
        == len(raw["bridge.csv"])
        == len(raw["map.csv"])
        == len(placements)
        == 43255
        and placements.keys() == statuses.keys()
    )
    ok, sizes = evidence(raw)
    assert {f: len(k) for f, k in ok.items()} == {
        "five.csv": 6399,
        "mixed.csv": 583,
        "residual.csv": 577,
    }
    assert Counter(r["result"] for r in raw["five.csv"]) == {
        "excluded": 6399,
        "open": 28,
    }
    # S is the increasing support, T the sorted terminal sites and Z the
    # chosen endpoints in S-order. Z need not be numerically increasing.
    for (S, T), (Z, f, record_ids) in placements.items():
        assert (
            len(S) == len(set(S)) == 5
            and 182 in S
            and tuple(sorted(S)) == S
            and 1 <= S[0] <= S[-1] < 273
        )
        assert (
            len(T) == len(set(T))
            and tuple(sorted(T)) == T
            and T[-1] == M
            and T[0] >= 1
            and all(fold(t) in S for t in T[:-1])
            and sum_free(T)
        )
        assert all(
            fold(z) == d and z not in T and 1 <= z < M
            for z, d in zip(Z, S, strict=True)
        )
        assert (
            record_ids
            and tuple(sorted(set(record_ids))) == record_ids
            and set(record_ids) <= ok[f]
        )
        if len(T) == 6:
            assert set(T) == {M, *[M - z for z in Z]} and statuses[S, T] == "maximal"
    return placements, statuses, sizes


def check_published(path, placements, statuses):
    data = path.read_bytes()
    counts = {}
    for row in csv.DictReader(io.StringIO(data.decode("ascii"))):
        k = key(row)
        assert k not in counts and len(k[1]) == 6 and k in placements, k
        assert statuses[k] == row["bridge_status"] == "maximal", k
        assert placements[k] == (
            ints(row["selected_sites"]),
            row["table"],
            ints(row["record_ids"]),
        ), k
        counts[k] = int(row["endpoint_partition_count"])
    assert (
        len(counts) == 1019
        and sum(counts.values()) == 2727
        and min(counts.values()) > 0
    )
    assert Counter(gcd(*S) for S, T in counts) == {1: 420, 7: 419, 13: 180}
    assert sha256(data).hexdigest() == JOIN_SHA, (
        f"Unexpected published join digest for {path}"
    )
    return counts


def check_snapshot(path, published, placements):
    """Check endpoints and each literal individually, then compare multiplicities."""
    data = path.read_bytes()
    assert sha256(data).hexdigest() == SNAPSHOT_SHA, f"Wrong snapshot digest for {path}"
    by_ID = {}
    clauses = terms = 0
    distinct = set()
    for line in data.decode().splitlines():
        ii, *cols = line.split()
        S = tuple(map(int, cols[:5]))
        c = cols[5]
        assert len(c) == 10 and set(c) <= set("012345")
        assert all((c[i] == "5") != (c[i + 1] == "5") for i in range(0, 10, 2))
        assert (S, c) not in distinct
        distinct.add((S, c))
        sites = defaultdict(set)
        sites[5].add(M)
        for d, lo, hi in zip(S, c[::2], c[1::2], strict=True):
            sites[int(lo)].add(d)
            sites[int(hi)].add(M - d)
        assert all(sum_free(values) for values in sites.values())
        it = iter(map(int, cols[6:]))
        n = next(it)
        assert n >= 0
        clauses += n
        for _ in range(n):
            count = next(it)
            assert count > 0
            terms += count
            literals = [(next(it), next(it)) for _ in range(count)]
            assert len(set(literals)) == count
            for x, b in literals:
                assert 1 <= x <= 273 and x not in S and x % gcd(*S) == 0
                assert 0 <= b < 5 and b in sites and sum_free(sites[b] | {x, M - x})
        assert list(it) == []
        T = tuple(
            sorted([M] + [d if c[2 * j] == "5" else M - d for j, d in enumerate(S)])
        )
        assert set(T) == sites[5]
        assert int(ii) not in by_ID and (S, T) in published
        Z, _, _ = placements[S, T]
        assert Z == tuple(M - d if c[2 * j] == "5" else d for j, d in enumerate(S))
        by_ID[int(ii)] = S, T

    assert Counter(by_ID.values()) == published
    assert (clauses, terms) == (15106, 22314)
    print(
        f"Private snapshot matched all {len(by_ID):,} partitions, {clauses:,} clauses and {terms:,} literal occurrences"
    )


def negative_controls(keys, placements, sizes):
    records = {(placements[k][1], i) for k in keys for i in placements[k][2]}
    assert len(records) == 5571 and sum(sizes[k] for k in records) == 5592
    assert sum(len(placements[k][2]) for k in keys) == 24115
    assert sum(len(placements[k][2]) > 1 for k in keys) == 1009
    # Negative controls. Losing the terminal placement or table also loses information.
    wrong = {(S, tuple(sorted([M - t for t in T[:-1]] + [M]))) for S, T in keys}
    assert len(wrong) == len(keys) and wrong.isdisjoint(placements)
    assert all(tuple(sorted(placements[k][0])) != placements[k][0] for k in keys)
    assert Counter(Counter(S for S, T in keys).values()) == {1: 717, 2: 146, 3: 2, 4: 1}
    assert len({i for table, i in records}) == 5103
    print("Negative controls passed", flush=True)


def triple(i, j, k):
    return tuple(sorted((i, j, k)))


def from_signs(a, b):
    return triple(fold(a), fold(b), fold(a - b))


def multiplier_hits():
    # Every pair of distinct nonzero vertices on (u, 2u, ..., 161u).
    hits = defaultdict(int)
    us = [u for u in range(1, M) if M // gcd(u, M) > 161]
    assert len(us) == 360
    all_hits = (1 << len(us)) - 1
    for j, u in enumerate(us):
        bit = 1 << j
        for x, y in combinations(range(u, 162 * u, u), 2):
            hits[from_signs(x, y)] |= bit
    return hits, all_hits


def merge(parts, block):
    """Merge a block with every intersecting part of a disjoint family."""
    keep = []
    block = set(block)
    for p in parts:
        if block.isdisjoint(p):
            keep.append(p)
        else:
            block.update(p)
    return keep + [block]


def exact(S, Z, hits, all_hits):
    """Enumerate every subset passing the projection's necessary tests."""
    # Taking both signs of each split as neighbours of 0 includes repeated split labels.
    signs = [z for d in S for z in (d, -d)]
    candidates = {from_signs(a, b) for a, b in combinations(signs, 2)}
    endpoints = {d: {z} for d, z in zip(S, Z, strict=True)}

    def sites(t):
        return frozenset().union(*(endpoints.get(d, {d, M - d}) for d in t))

    possibilities = {t: sites(t) for t in candidates if sum_free(sites(t))}
    # For every multiplier, require one of the matching types. Force singletons.
    mask = 0
    forced = {(182, 182, 182)}
    for t in possibilities:
        mask |= hits[t]
    assert mask == all_hits and forced <= possibilities.keys()
    for t in possibilities:
        others = 0
        for v in possibilities:
            if t != v:
                others |= hits[v]
        if others != all_hits:
            forced.add(t)
    free = sorted(possibilities.keys() - forced)
    for choices in product((0, 1), repeat=len(free)):
        ts = forced | {t for t, b in zip(free, choices) if b}
        mask = 0
        for t in ts:
            mask |= hits[t]
        if mask != all_hits:
            continue
        components = []
        for t in ts:
            components = merge(components, possibilities[t])
        if not all(map(sum_free, components)):
            continue
        # An omitted type wholly inside a forced colour class is monochromatic.
        if any(
            possibilities[t] <= p for p in components for t in possibilities.keys() - ts
        ):
            continue
        yield tuple(sorted(ts))


@cache
def permutations(n):
    return [
        (u, [min(u * x % n, -u * x % n) for x in range(n // 2 + 1)])
        for u in range(1, n)
        if gcd(n, u) == 1
    ]


@cache
def canonical(n, ts, shifts, dbl):
    """Apply the same row unit to every unsigned label and every signed shift."""

    def image(u, perm):
        return (
            n,
            tuple(sorted(triple(perm[a], perm[b], perm[c]) for a, b, c in ts)),
            tuple(sorted(u * i % n for i in shifts)),
            dbl,
        )

    return min(image(u, perm) for u, perm in permutations(n))


def decompose(S, ts):
    """Choose the evidence family and derive its record key from raw types."""
    gs = [g for g in (7, 13) if sum(d % g == 0 for d in S) >= 4]
    assert len(gs) <= 1
    if not gs:
        return "residual.csv", canonical(M, ts, (), 0)
    g = gs[0]
    (x,) = [d for d in S if d % g] or [None]
    inside = []
    shifts = []
    dbl = 0
    for t in ts:
        if all(d % g == 0 for d in t):
            inside.append(tuple(d // g for d in t))
        elif t.count(x) == 2:
            assert t == triple(x, x, fold(2 * x))
            dbl = 1
        else:
            # A crossing with one off-row split x uses one of the two signed
            # shifts over h. Its third label determines which sign occurs.
            (h,) = [d for d in t if d % g == 0]
            assert t.count(x) == 1 and h in S
            (signed,) = [i for i in (h, -h) if t == triple(x, h, fold(x + i))]
            shifts.append((signed % M) // g)
    assert len({fold(i * g) for i in shifts}) == len(shifts)
    return ("mixed.csv" if x else "five.csv"), canonical(
        M // g, tuple(inside), tuple(sorted(shifts)), dbl
    )


def parse(s):
    return tuple(sorted(tuple(map(int, v.split(","))) for v in s.split()))


def partition(blocks):
    return tuple(sorted(tuple(sorted(b)) for b in blocks if b))


def all_partitions(ts):
    """Try each partition of the forced components into at most five colours."""
    components = []
    for t in ts:
        components = merge(components, t)

    def recurse(i, groups):
        if i == len(components):
            # Recompute all monochromatic types on the required differences.
            actual = set()
            for b in groups:
                signs = [z for d in b for z in (d, -d)]
                actual.update(
                    from_signs(a, c)
                    for a, c in combinations(signs, 2)
                    if fold(a - c) in b
                )
            if actual == set(ts):
                yield partition(groups)
            return
        block = components[i]
        if len(groups) < 5:
            yield from recurse(i + 1, groups + [block])
        for j in range(len(groups)):
            yield from recurse(
                i + 1, groups[:j] + [groups[j] | block] + groups[j + 1 :]
            )

    yield from recurse(0, [])


def index_records(raw):
    index = {}
    parts = defaultdict(list)
    for f in TABLES:
        for r in raw[f]:
            ts = parse(r.get("triangle_types", r.get("internal")))
            idx = int(r.get("id", r.get("type_set")))
            if f == "residual.csv":
                parts[ts].append(
                    partition(
                        [
                            tuple(map(int, b.split(",")))
                            for b in r["required_labels_by_colour"].split("|")
                            if b
                        ]
                    )
                )
            key = (
                f,
                canonical(
                    int(r.get("order", M)),
                    ts,
                    ints(r.get("shifts", "")),
                    int(r.get("double", 0)),
                ),
            )
            previous = index.setdefault(key, idx)
            assert previous == idx, (f, idx, previous)
    assert len(parts) == 577 and sum(map(len, parts.values())) == 840
    for ts, actual in parts.items():
        assert sorted(all_partitions(ts)) == sorted(actual), ts
    print(
        "Matched",
        len(parts),
        "residual type sets and",
        sum(map(len, parts.values())),
        "partitions",
        flush=True,
    )
    return index


def check_exact(keys, placements, index):
    hits, all_hits = multiplier_hits()
    counts = Counter()
    for S, T in sorted(keys):
        Z, table, ids = placements[S, T]
        expected = set()
        for ts in exact(S, Z, hits, all_hits):
            counts[table] += 1
            graph = decompose(S, ts)
            assert graph[0] == table, (S, T, table, graph)
            expected.add(index[graph])
        assert tuple(sorted(expected)) == ids, (S, T, expected, ids)
    assert counts == {"five.csv": 8353, "mixed.csv": 17488, "residual.csv": 387}
    print(
        f"Exact sets before grouping by units: {sum(counts.values()):,}", dict(counts)
    )
    print(
        f"Matched every ID list for {len(keys):,} placements on {len({s for s, t in keys}):,} supports"
    )


def main():
    if not __debug__:
        raise SystemExit(
            "Run with assertions enabled. Remove -O and unset PYTHONOPTIMIZE."
        )
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="GitHub source archive at 164eb8b")
    parser.add_argument(
        "--snapshot", type=Path, help="also check the private after-focus.cl file"
    )
    args = parser.parse_args()
    raw = load_archive(args.archive)
    placements, statuses, sizes = audit_map(raw)
    published = check_published(
        Path(__file__).with_name("join.csv"), placements, statuses
    )
    if args.snapshot is not None:
        check_snapshot(args.snapshot, published, placements)
    negative_controls(set(published), placements, sizes)
    index = index_records(raw)
    check_exact(published, placements, index)


if __name__ == "__main__":
    main()
