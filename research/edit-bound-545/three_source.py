"""Check 23 × 20 three-source cases and optionally verify the LRAT proofs.

The default checks all formula hashes, witnesses and the exact receipt. Use
--solve for fresh proofs, or --replay DIR to check the recorded binary traces.
"""

from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import re
import runpy


HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1] / "lean/ClassicalSchur/LockedData545.lean"
RECEIPT = "d4ef7f072353d189083e0f8f30d5dfde91885fad9afab73184a3b627c225424d"
PALETTE = range(6)
# Lexicographic order of the forced sites in the one colourable relaxation.
CONTROL = (
    "13310000033300000113300113311331100033000331001111011313001003330"
    "03131001313310311313333031000131110011113033100001331310103300000"
)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def patterns():
    """Cross-check the printed Lean data with the locked products. Test one
    actual proper completion per pattern, choosing the least hue at each site.
    """
    source = SOURCE.read_text()
    body, tail = source.split("def cores : List (List Nat) :=")
    names = tail.split("end ClassicalSchur.Locked545")[0].split()
    order = "".join(names)
    require(order == "[" + ",".join(f"pattern{i}" for i in range(1, 24)) + "]",
            "unexpected core order")
    blocks = body.split("private def pattern")[1:]
    require(len(blocks) == 23, "wrong core count")
    cores = []
    for i, block in enumerate(blocks, 1):
        label, terms = block.split(" : List Nat :=")
        require(label == str(i), "unexpected pattern order")
        groups = terms.split("++")
        require(all(re.fullmatch(r"\s*\[\s*[0-6](?:,\s*[0-6])*\s*\]\s*", g)
                    for g in groups), f"unexpected pattern syntax {i}")
        core = bytes(map(int, re.findall(r"[0-6]", terms)))
        require(len(core) == 545, f"wrong length for pattern {i}")
        cores.append(core)

    scan = runpy.run_path(str(HERE / "scan.py"))
    products = scan["PRODUCTS"].read_text().split()
    seen = set()
    for row, raw in zip(products, scan["patterns"](), strict=True):
        if raw in seen:
            continue
        core = bytes(6 if c == 46 else c - 48 for c in raw)
        require(core == cores[len(seen)], "Lean and generated cores differ")
        seen.add(raw)
        first = [(mask & -mask).bit_length() - 1 for mask in bytes.fromhex(row)]
        labels = [first[core.index(c)] for c in PALETTE]
        require(sorted(labels) == list(PALETTE), "incomplete relabelling")
        w = [None] + [labels.index(c) for c in first]
        require(all(c == 6 or w[i] == c for i, c in enumerate(core, 1)),
                "wrong pins")
        require(all(w[a] != w[b] or w[a] != w[a + b]
                    for a in range(1, 273) for b in range(a, 546 - a)),
                "improper 545 control")
        yield len(seen), core, w
    require(len(seen) == 23, "missing patterns")


def blockers(fixed, x):
    """A disjoint family of pinned supports forbidding x in one hue."""
    if x in fixed:
        return []
    chosen = []
    if 2 * x in fixed:
        chosen.append((2 * x,))
    if x % 2 == 0 and x // 2 in fixed:
        chosen.append((x // 2,))
    used = {i for i, in chosen}
    for i in sorted(fixed, reverse=True):
        j = abs(i - x)
        if j < i and j in fixed and i not in used and j not in used:
            chosen.append((j, i))
            used.update((i, j))
    return chosen


def supports(core):
    out = {}
    for c in PALETTE:
        fixed = {i for i, b in enumerate(core, 1) if b == c}
        for x in range(1, 547):
            rows = blockers(fixed, x)
            flat = [i for row in rows for i in row]
            require(len(set(flat)) == len(flat) and set(flat) <= fixed and x not in flat,
                    "overlapping or invalid supports")
            for row in rows:
                a, b = row[0], row[-1]
                require(x == a + b or x + a == b or a == b == 2 * x,
                        "support lacks an additive triple")
            out[x, c] = rows
    return out


def cases(index, palette, families):
    name = f"{index:02}-" + "".join(map(str, palette))
    outside = set(PALETTE) - set(palette)
    sites = [x for x in range(1, 547)
             if all(len(families[x, c]) >= 3 for c in outside)]
    require(sites[-1] == 546, "missing endpoint")
    if name != "03-013":
        yield name, sites
        return

    # The base set alone works as a positive control, even at length 546.
    model = dict(zip(sites, map(int, CONTROL), strict=True))
    require(set(model.values()) <= set(palette) and
            all(model[a] != model[b] or model[a] != model.get(a + b)
                for a in sites for b in sites), "invalid relaxed model")

    # Both added sites must take hue 4 if no outside hue loses three pins.
    used = set()
    for x in (9, 125):
        require(x not in sites and outside == {2, 4, 5}, "wrong exceptional row")
        require(all(len(families[x, c]) >= 3 for c in (2, 5)), "weak outside hue")
        pairs = families[x, 4]
        require(len(pairs) == 2, "wrong number of exceptional supports")
        for pair in pairs:
            require(used.isdisjoint(pair), "exceptional supports overlap")
            used.update(pair)
        yield f"{name}+{x}", sorted(sites + [x])


def formula(sites, palette, w):
    """At least one hue at each site. Picking any true hue preserves all bans."""
    ids = {(i, c): 3 * j + k for j, i in enumerate(sites)
           for k, c in enumerate(palette, 1)}
    rows = [tuple(ids[i, c] for c in palette) for i in sites]
    present = set(sites)
    for a in sites:
        for b in sites:
            if b < a:
                continue
            if a + b > 546:
                break
            if a + b in present:
                triple = (a, a + b) if a == b else (a, b, a + b)
                rows.extend(tuple(-ids[i, c] for i in triple) for c in palette)

    # Remove the endpoint and its incident clauses. Each actual word must
    # supply a satisfying assignment on all remaining sites.
    true = {ids[i, w[i]] for i in sites if i < 546}
    require(all(any((abs(x) in true) == (x > 0) for x in row)
                for row in rows if all(abs(x) <= len(ids) - 3 for x in row)),
            "545 control failed")
    data = (f"p cnf {len(ids)} {len(rows)}\n"
            + "".join(" ".join(map(str, row)) + " 0\n" for row in rows))
    return len(rows), data.encode("ascii")


def verify(key, data, proof_hash, directory):
    with TemporaryDirectory() as folder:
        cnf = Path(folder) / f"{key}.cnf"
        cnf.write_bytes(data)
        if directory is None:
            proof = cnf.with_suffix(".lrat")
            result = run(["cadical", "-q", "--lrat", str(cnf), str(proof)],
                         capture_output=True, timeout=300)
            require(result.returncode == 20, f"solver failed for {key}")
        else:
            proof = directory / f"{key}.lrat"
            require(sha256(proof.read_bytes()).hexdigest() == proof_hash,
                    f"wrong trace for {key}")
        result = run(["cake_lpr", "--CML_HEAP_SIZE=2048", str(cnf), str(proof)],
                     capture_output=True, timeout=300)
        require(result.returncode == 0 and result.stdout.splitlines() == [b"s VERIFIED UNSAT"]
                and not result.stderr.strip(), f"LRAT check failed for {key}")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled for scan.py")
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--solve", action="store_true", help="generate and check fresh LRAT")
    group.add_argument("--replay", type=Path, metavar="DIR", help="verify stored LRAT files")
    args = parser.parse_args()
    receipt = (HERE / "three-source.receipt").read_bytes()
    require(sha256(receipt).hexdigest() == RECEIPT, "receipt digest mismatch")
    pending = {}
    for line in receipt.decode("ascii").splitlines():
        key, size, count, cnf_hash, proof_hash = line.split()
        require(key not in pending and re.fullmatch("[0-9a-f]{64}", proof_hash),
                "duplicate row or malformed proof hash")
        pending[key] = int(size), int(count), cnf_hash, proof_hash

    total = 0
    for index, core, w in patterns():
        families = supports(core)
        for palette in combinations(PALETTE, 3):
            for key, sites in cases(index, palette, families):
                count, data = formula(sites, palette, w)
                size, n, digest, proof = pending.pop(key)
                require((size, n, digest) == (len(sites), count, sha256(data).hexdigest()),
                        f"formula mismatch for {key}")
                if args.solve or args.replay is not None:
                    verify(key, data, proof, args.replay)
                total += 1
    require(total == 461 and not pending, "wrong case coverage")
    print("23 patterns, 460 palettes, 461 formula hashes and length-545 controls checked")
    print("The 130-site model passes. The added sites have disjoint joint supports.")
    if args.solve or args.replay is not None:
        print(f"{total} LRAT proofs verified")


if __name__ == "__main__":
    main()
