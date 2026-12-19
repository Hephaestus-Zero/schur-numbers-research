"""Check 23 × 20 three-source cases and optionally verify the LRAT proofs.

The default checks disjoint blockers. Pass --losses for explicit loss sets.
Both modes check formula hashes, controls and the receipt. Use --solve
for fresh proofs, or --replay DIR to check the recorded binary traces.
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
LOSS_RECEIPT = "5df4e9b1428a407f724002d8318e8d7d97805a6fa8329780771ce95573db5432"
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


def cases(index, palette, families, losses=False):
    name = f"{index:02}-" + "".join(map(str, palette))
    outside = set(PALETTE) - set(palette)
    if losses:
        sites = [x for x in range(1, 547) if all(families[x, c] for c in outside)]
        require(sites[-1] == 546, "missing endpoint")
        yield name, sites
        return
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


def palette_rows(sites, palette):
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

    return ids, rows


def formula(sites, palette, w):
    ids, rows = palette_rows(sites, palette)
    # Remove the endpoint and its incident clauses. Each actual word must
    # supply a satisfying assignment on all remaining sites.
    true = {ids[i, w[i]] for i in sites if i < 546}
    require(all(any((abs(x) in true) == (x > 0) for x in row)
                for row in rows if all(abs(x) <= len(ids) - 3 for x in row)),
            "545 control failed")
    return dimacs(ids, rows)


def dimacs(ids, rows):
    data = (f"p cnf {len(ids)} {len(rows)}\n"
            + "".join(" ".join(map(str, row)) + " 0\n" for row in rows))
    return len(rows), data.encode("ascii")


def loss_budget(flags, limit, new, rows):
    """One-way prefix counts. Reaching limit+1 implies a contradiction."""
    previous = {}
    for i, flag in flags:
        current = {k: new(("count", i, k)) for k in range(1, limit + 1)}
        rows.append((-flag, current[1]))
        for k, v in previous.items():
            rows.append((-v, current[k]))
            rows.append((-v, -flag, current[k + 1]) if k < limit else (-v, -flag))
        previous = current


def loss_formula(sites, palette, w, core, families):
    """LossObstruction with q=4. Allow up to three lost pins per outside hue."""
    ids, basic = palette_rows(sites, palette)

    def new(key):
        require(key not in ids, f"duplicate variable {key}")
        ids[key] = len(ids) + 1
        return ids[key]

    outside = sorted(set(PALETTE) - set(palette))
    lost = {i: new(("lost", i)) for i, c in enumerate(core, 1) if c in outside}
    rows = []
    for x, positive in zip(sites, basic[:len(sites)], strict=True):
        escapes = []
        for c in outside:
            blockers_c = families[x, c]
            if len(blockers_c) >= 4:
                continue
            escape = new(("escape", x, c))
            escapes.append(escape)
            # Taking this outside colour requires a lost pin in every support.
            for support in blockers_c:
                rows.append((-escape,) + tuple(lost[i] for i in support))
        rows.append(positive + tuple(escapes))
    rows.extend(basic[len(sites):])

    control = {ids[x, w[x]] for x in sites if x < 546}
    for c in outside:
        flags = [(i, v) for i, v in lost.items() if core[i - 1] == c]
        loss_budget(flags, 3, new, rows)
        # Saturate every counter in a genuine endpoint-deleted control.
        control.update(v for i, v in flags[:3])
        for j, (i, _) in enumerate(flags, 1):
            control.update(ids["count", i, k] for k in range(1, min(j, 3) + 1))

    require(all(("escape", 546, c) not in ids for c in outside),
            "unexpected escape at 546")
    terminal = {ids[546, c] for c in palette}
    require(all(any((abs(x) in control) == (x > 0) for x in row)
                for row in rows if terminal.isdisjoint(map(abs, row))),
            "loss counter or length-545 control failed")
    return dimacs(ids, rows)


def check_five_control(core):
    """Test the loss-set premise at q=5 using all possible fixed blockers."""
    removed = {1: {66, 73, 480, 492}, 2: {92, 99, 165, 172}, 4: {14, 39, 87, 364}}
    forced = set(range(1, 547))
    for c, losses in removed.items():
        pins = {i for i, b in enumerate(core, 1) if b == c}
        require(len(losses) == 4 and losses <= pins, "incorrect four-pin control")
        kept = pins - losses
        # If x occurs twice in x+x=2x, only 2x needs to be pinned.
        blocked = {u // 2 for u in kept if u % 2 == 0}
        blocked.update(u + v for u in kept for v in kept)
        blocked.update(u - v for u in kept for v in kept if u > v)
        forced.intersection_update(blocked)

    word = (
        "5533330000500333333350550533033000500050033333350050053353"
        "0550550353505353500003305050330505033000335505503530000330"
        "30333055055035300005355333050505005053305053553350050005333"
    )
    require(len(forced) == 175 and 546 in forced, "incorrect forced sites")
    model = dict(zip(sorted(forced), map(int, word), strict=True))
    require(set(model.values()) <= {0, 3, 5} and
            all(model[a] != model[b] or model[a] != model.get(a + b)
                for a in forced for b in forced), "invalid five-loss control")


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
    parser.add_argument("--losses", action="store_true",
                        help="check the stronger four-loss test")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--solve", action="store_true", help="generate and check fresh LRAT")
    group.add_argument("--replay", type=Path, metavar="DIR", help="verify stored LRAT files")
    args = parser.parse_args()
    filename = "source-losses.receipt" if args.losses else "three-source.receipt"
    receipt = (HERE / filename).read_bytes()
    digest = LOSS_RECEIPT if args.losses else RECEIPT
    require(sha256(receipt).hexdigest() == digest, "receipt digest mismatch")
    pending = {}
    for line in receipt.decode("ascii").splitlines():
        key, size, count, cnf_hash, proof_hash = line.split()
        require(key not in pending and re.fullmatch("[0-9a-f]{64}", proof_hash),
                "duplicate row or malformed proof hash")
        pending[key] = int(size), int(count), cnf_hash, proof_hash

    total = 0
    for index, core, w in patterns():
        families = supports(core)
        if args.losses and index == 3:
            check_five_control(core)
        for palette in combinations(PALETTE, 3):
            for key, sites in cases(index, palette, families, args.losses):
                if args.losses:
                    count, data = loss_formula(sites, palette, w, core, families)
                else:
                    count, data = formula(sites, palette, w)
                size, n, digest, proof = pending.pop(key)
                require((size, n, digest) == (len(sites), count, sha256(data).hexdigest()),
                        f"formula mismatch for {key}")
                if args.solve or args.replay is not None:
                    verify(key, data, proof, args.replay)
                total += 1
    require(total == (460 if args.losses else 461) and not pending, "wrong case coverage")
    print(f"23 patterns, 460 palettes, {total} formula hashes and length-545 controls checked")
    if args.losses:
        print("The 175-site model passes with four lost pins per outside colour.")
    else:
        print("The 130-site model passes. The two added sites have disjoint supports.")
    if args.solve or args.replay is not None:
        print(f"{total} LRAT proofs verified")


if __name__ == "__main__":
    main()
