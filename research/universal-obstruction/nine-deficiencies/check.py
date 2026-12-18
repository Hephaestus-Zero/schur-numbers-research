#!/usr/bin/env python3
"""Check the archived panel and classify the shapes covered by the receipts."""

from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
from re import fullmatch


ROOT = Path(__file__).resolve().parent
MODULUS = 182
ANTIPODE = MODULUS // 2
UNITS = tuple(u for u in range(1, MODULUS) if gcd(u, MODULUS) == 1)


def require(condition, description):
    if not condition:
        raise SystemExit(f"Ledger check failed: {description}")


def is_digest(value):
    return fullmatch(r"[0-9a-f]{64}", value) is not None


def read_hashes(name):
    hashes = {}
    for line in (ROOT / name).read_text().splitlines():
        digest, artifact = line.split()
        require(is_digest(digest), f"invalid hash in {name}")
        require(artifact not in hashes, f"duplicate artifact in {name}")
        hashes[artifact] = digest
    return hashes


def read_individual_keys(name):
    keys = []
    for line in (ROOT / name).read_text().splitlines():
        fields = line.split()
        require(len(fields) == 5, f"individual receipt field count in {name}")
        require(all(map(is_digest, fields)), f"individual receipt digests in {name}")
        keys.append(fields[0])
    require(keys and len(keys) == len(set(keys)), f"distinct individual keys in {name}")
    return keys


def read_shape_key(name):
    artifacts = [Path(path) for path in read_hashes(name)]
    extensions = {".cnf", ".control", ".sat", ".drat"}
    proof_files = [path for path in artifacts if path.suffix in extensions]
    require(
        len(proof_files) == len(extensions) and {path.suffix for path in proof_files} == extensions,
        f"complete shape receipt in {name}",
    )
    stems = {path.with_suffix("") for path in proof_files}
    require(len(stems) == 1, f"common shape key in {name}")
    key = stems.pop().name
    require(is_digest(key), f"shape digest in {name}")
    return key


def read_order26_progression(panel_rows):
    row, shard_receipt, _, *results = (ROOT / "nine-order26-ap.replay").read_text().splitlines()
    key, records, assignments, *coordinates = row.split()
    require(row in panel_rows and records == assignments == "7", "order-26 progression panel row")
    require(shard_receipt == "shards verified 7", "order-26 progression source record count")
    words = []
    for result in results:
        word, *fields = result.split()
        maximal_c, maximal_d, unions, minimum, after_total, after_parity = map(int, fields)
        require(
            len(word) == 10 and set(word) <= set("1245") and sum(c in "45" for c in word) == 4,
            "order-26 progression gap assignment",
        )
        require(
            0 < unions <= maximal_c * maximal_d and 0 <= after_total <= unions
            and (minimum > 5) == (after_total == 0) and after_parity == 0,
            "order-26 progression exclusion summary",
        )
        words.append(word)
    require(
        len(words) == 7 and words == sorted(set(words)),
        "seven distinct progression assignments",
    )
    # The panel hashes 91 labels. The ten entries here are at labels 7, 14, ..., 70.
    expanded = ["".join("000000" + c for c in word) + "0" * 21 for word in words]
    body = " ".join(coordinates) + "\n" + "\n".join(expanded)
    require(sha256(body.encode()).hexdigest() == key, "order-26 progression assignment digest")
    return key


def normalize(sites):
    # The least sorted representative starts at zero, so translate an
    # occupied site to zero before each multiplication. Units include -1.
    return min(
        tuple(sorted((u * (x - origin)) % MODULUS for x in sites))
        for origin in sites
        for u in UNITS
    )


def is_window_shape(sites, step):
    # Reduction modulo 91 identifies the two sites in each antipodal column.
    # Test every unit and each start that would include the first column.
    offsets = tuple(step * i for i in range(6))
    for u in UNITS:
        columns = {(u * x) % ANTIPODE for x in sites}
        anchor = (u * sites[0]) % ANTIPODE
        for offset in offsets:
            start = anchor - offset
            if all((column - start) % ANTIPODE in offsets for column in columns):
                return True
    return False


def fibre_spacing(sites):
    # A difference coprime to 26 can be mapped to 1 by a unit.
    # GCD 2 is the separate spacing-two case.
    columns = {x % 26 for x in sites}
    if len(columns) == 2:
        first, second = columns
        return gcd(second - first, 26)
    return None


def mask_orbits(size):
    """Average the numbers of fixed masks with at most three odd labels."""
    total = 0
    for unit in UNITS:
        # A fixed mask is a union of cycles on unsigned noncentral labels.
        unseen = set(range(1, ANTIPODE))
        choices = {(0, 0): 1}
        while unseen:
            start = min(unseen)
            label = start
            length = 0
            while label in unseen:
                unseen.remove(label)
                length += 1
                r = unit * label % MODULUS
                label = min(r, MODULUS - r)
            require(label == start, "unit permutation on labels")
            for (used, odd), count in list(choices.items()):
                # Every unit is odd, so a cycle has constant parity.
                key = used + length, odd + (start % 2) * length
                if key[0] <= size and key[1] <= 3:
                    choices[key] = choices.get(key, 0) + count
        total += sum(choices.get((size, odd), 0) for odd in range(4))
    require(total % len(UNITS) == 0, "integral orbit count")
    return total // len(UNITS)


def check_five_labels(cosets):
    require(
        set(read_hashes("five-complete.sha256")) ==
        {f"five-complete.{tag}" for tag in ("shards", "census", "patterns", "diagonal")},
        "five-label census receipts",
    )
    *rows, summary = (ROOT / "five-diagonal-closed.out").read_text().splitlines()
    require(summary == "summary 1317 50 30039 382", "five-label summary")
    shapes, keys = set(), set()
    rejected = 0
    for row in rows:
        tag, key, records, assignments, *coordinates = row.split()
        sites = tuple(map(int, coordinates))
        require(tag == "shape" and is_digest(key) and key not in keys, "diagonal shape key")
        require(len(sites) == len(set(sites)) == 11, "eleven sites in each diagonal row")
        require(sites == normalize(sites) and sites not in shapes, "unique normalized shape")
        require(0 < int(assignments) <= int(records), "diagonal assignment count")
        keys.add(key)
        shapes.add(sites)
        rejected += int(assignments)
    require(len(shapes) == 50 and rejected == 80, "fully rejected shapes and assignments")
    # A shape hash also commits to assignment words. Compare sites across censuses.
    all_cosets = {
        normalize(sites)
        for order in (13, 14)
        for sites in combinations(range(0, MODULUS, MODULUS // order), 11)
    }
    require(all_cosets == cosets and len(cosets) == 7, "order-13 and order-14 shapes")
    require(shapes.isdisjoint(cosets), "diagonal shapes disjoint from coset shapes")
    covered = len(shapes | cosets)
    print(f"Five labels: {covered} initial diagonal and coset exclusions")
    hit_keys = check_seven_hits(keys)
    check_projection(keys, hit_keys)


def fold(x):
    return min(x % MODULUS, -x % MODULUS)


def check_seven_hits(diagonal_keys):
    """Validate the recorded words without assuming that their list is exhaustive."""
    dilations = {d for d in range(1, 46) if gcd(d, 91) == 1}
    require(
        set(read_hashes("five-blocks-close.sha256")) == {
            f"case-{order}-{d:02}.{ext}"
            for order in (0, 1) for d in dilations for ext in ("cnf", "drat")
        },
        "72 formula and proof receipts",
    )
    keys, degrees = set(), Counter()
    for row in (ROOT / "five-blocks-close.hits").read_text().splitlines():
        key, word, degree, step, flip = row.split()
        require(is_digest(key) and key not in keys | diagonal_keys, "fresh shape key")
        require(len(word) == 91 and set(word) <= set("01245"), "gap alphabet")
        keys.add(key)
        degrees[int(degree)] += 1
        d = int(step)
        require(d in dilations and flip in ("0", "1"), "unit and exchange")
        gaps = {i for i, c in enumerate(word, 1) if c != "0"}
        require(gcd(MODULUS, *gaps) == 2, "order-91 difference subgroup")
        good, banned = gap_rules(word)
        c, other = good[int(flip)], good[1 - int(flip)]
        require({fold(16*d), fold(18*d)} <= c and fold(4*d) in other, "three good rows")
        for i, rows in enumerate(((1, 2, 3), (4, 5, 8, 9))):
            require({fold(2*d*j) for j in rows} <= banned[i ^ int(flip)], "seven palettes")
    require(degrees == {6: 18, 7: 32, 8: 3}, "recorded maximum degrees")
    print(f"Seven-label test: {len(keys)} recorded exclusions, disjoint from the diagonal test")
    return keys


def gap_rules(word):
    """The two good classes and the gaps where each class is forbidden."""
    gaps = {i for i, c in enumerate(word, 1) if c != "0"}
    good = [{i for i, c in enumerate(word, 1) if c == hue} for hue in "12"]
    banned = [gaps & {fold(a + sign*b) for a in hue for b in hue for sign in (-1, 1)}
              for hue in good]
    return good, banned


def diagonal_rejects(word, banned):
    for restricted in banned:
        for a, b in combinations(sorted(restricted), 2):
            u, v = fold(a+b), b-a
            if u in restricted and v in restricted and (word[u-1] in "12" or word[v-1] in "12"):
                return True
    return False


def seven_witness(good, banned):
    """Return the first applicable grade, folded step and hue exchange."""
    candidates = []
    for flip in (0, 1):
        for r in range(1, ANTIPODE):
            if fold(2*r) not in good[1-flip] or fold(9*r) not in good[flip]:
                continue
            if not all(fold(i*r) in banned[flip] for i in (1, 2, 3)):
                continue
            if not all(fold(i*r) in banned[1-flip] for i in (4, 5, 8, 9)):
                continue
            if fold(8*r) in good[flip]:
                grade = 0 if gcd(r, MODULUS) == 2 else 1
            else:
                grade = 2
            candidates.append((grade, r, flip))
    return min(candidates, default=None)


def check_extension():
    rows = (ROOT / "five-blocks-close.hits").read_text().splitlines()
    original = {tuple(row.split()[:2]) for row in rows}
    hits = {}
    for row in (ROOT / "six-label-next.hits").read_text().splitlines():
        key, word, grade, step, flip = row.split()
        require(is_digest(key) and (key, word) not in hits, "unique graded assignment")
        require(len(word) == 91 and set(word) <= set("01245"), "extended gap alphabet")
        witness = (int(grade), int(step), int(flip))
        good, banned = gap_rules(word)
        require(not diagonal_rejects(word, banned), "diagonal overlap")
        require(seven_witness(good, banned) == witness, "first applicable seven-label test")
        hits[key, word] = witness[0]
    require(Counter(hits.values()) == {0: 53, 1: 42, 2: 10}, "seven-label grades")
    require({kw for kw, g in hits.items() if g == 0} == original, "original 53 assignments")
    keys = {k for k, _ in hits}
    require(len(keys) == 95, "distinct shapes touched by the seven-label rule")
    print(f"All steps: {len(hits)} assignment exclusions on {len(keys)} shape keys")
    return keys


def read_checkpoint(name, diagonal, pilot, fast, counts):
    ordinary, projected, shared = counts
    lines = (ROOT / name).read_text().splitlines()
    require(lines[0] == "pilot ('UNKNOWN', 9) ('VERIFIED', 39)", "pilot header")
    require(lines[1] == f"fast ('VERIFIED', {fast})", "first-pass header")
    summary = lines[2].split()
    evidence = {}
    for line in lines[3:]:
        key, *methods = line.split()
        require(is_digest(key) and key not in evidence, "unique checkpoint key")
        evidence[key] = tuple(methods)
    require(
        Counter(evidence.values()) == {
            ("diagonal",): 50, ("coset",): 7, ("actual",): ordinary,
            ("pilot",): projected, ("actual", "pilot"): shared, ("fast",): fast,
        },
        "disjoint method counts",
    )
    require({k for k, m in evidence.items() if "diagonal" in m} == diagonal, "diagonal keys")
    require(
        {k for k, m in evidence.items() if "pilot" in m} ==
        {k for k, status in pilot.items() if status == "VERIFIED"},
        "verified pilot keys",
    )
    overlap = sum(len(methods) - 1 for methods in evidence.values())
    covered = len(evidence)
    require(
        summary == ["checked", str(covered), "open", str(1317 - covered), "overlap", str(overlap)],
        "projection checkpoint totals",
    )
    require(list(evidence) == sorted(evidence), "sorted checkpoint")
    require(all(k not in pilot for k, m in evidence.items() if "fast" in m), "pilot partition")
    return evidence


def check_lifts(evidence):
    digests = read_hashes("nine-five-lifts.sha256")
    census = read_hashes("five-complete.sha256")
    for f in ("five-complete.census", "five-complete.patterns", "five-complete.diagonal"):
        require(digests[f] == census[f], "lift census hashes")
    for local, original in (("closed", "exact.closed"), ("open.tsv", "exact.open.tsv")):
        digest = sha256((ROOT / f"nine-five-lifts.{local}").read_bytes()).hexdigest()
        require(digests[f"actual-lifts-full/{original}"] == digest, "lift key list hashes")

    exact = (ROOT / "nine-five-lifts.closed").read_text().split()
    extra = (ROOT / "nine-five-lifts.interval.closed").read_text().split()
    require(len(exact) == 51 and len(extra) == 2, "exact and interval lift counts")
    actual = {k for k, methods in evidence.items() if "actual" in methods}
    require(set(exact + extra) == actual and len(actual) == 53, "distinct ordinary lifts")
    pending = {}
    for line in (ROOT / "nine-five-lifts.open.tsv").read_text().splitlines():
        key, pairs = line.split()
        require(is_digest(key) and key not in pending, "unique unresolved exact lift")
        pending[key] = pairs.split(",")
        require(set(pending[key]) <= {"1-2", "1-3", "2-3"}, "distinct exterior rows")
        require(len(pending[key]) == len(set(pending[key])), "distinct pending cases")
    require(len(pending) == 4 and not set(exact) & pending.keys(), "55 post-diagonal keys")
    require(sum(map(len, pending.values())) == 11, "319 of 330 exact cases recorded")
    require(set(extra) <= pending.keys(), "interval closures refine the exact cases")
    left = pending.keys() - set(extra)
    require(not left & evidence.keys(), "two open shapes at the 1001 checkpoint")
    expected = {(k[:12], p) for k in left for p in pending[k]}
    recorded = []
    for row in (ROOT / "nine-five-lifts.final-receipt").read_text().splitlines():
        if " UNKNOWN " in row:
            match = fullmatch(r"actual-lifts-full/exact-reduced/([a-f0-9]{12})\.out:"
                              r"joint-([123]-[123]) UNKNOWN [0-9.]+s -", row)
            require(match is not None, "valid timeout receipt")
            recorded.append(match.groups())
    require(len(recorded) == len(expected) == 5 and set(recorded) == expected,
            "five unresolved exact cases after the interval check")


def check_projection(diagonal, hit_keys):
    """Count each key once, preserving multiple reasons for an exclusion."""
    keys = (ROOT / "nine-five-projection-pilot.keys").read_text().splitlines()
    require(len(keys) == len(set(keys)) == 48, "pilot keys")
    pilot = {}
    for row in (ROOT / "nine-five-projection-pilot.out").read_text().splitlines():
        key, status, *digests = row.split()
        require(is_digest(key) and key not in pilot, "unique pilot receipt")
        require(len(digests) == {"VERIFIED": 2, "UNKNOWN": 1}.get(status), "pilot status")
        require(all(map(is_digest, digests)), "pilot formula and proof digests")
        pilot[key] = status
    require(set(keys) == pilot.keys(), "all pilot cases have receipts")
    require(Counter(pilot.values()) == {"VERIFIED": 39, "UNKNOWN": 9}, "pilot outcomes")

    first = read_checkpoint("nine-five-projection-checkpoint.out", diagonal, pilot, 192,
                            (32, 29, 10))
    evidence = read_checkpoint("nine-five-projection-1001.out", diagonal, pilot, 864,
                               (41, 27, 12))
    require(all(set(methods) <= set(evidence.get(k, ())) for k, methods in first.items()),
            "no lost exclusions across checkpoints")
    check_lifts(evidence)
    require(Counter(evidence.get(k) for k, s in pilot.items() if s == "UNKNOWN") ==
            {None: 7, ("actual",): 2}, "two pilot timeouts covered by independent lifts")
    require(Counter(first.get(k) for k in hit_keys) == {("pilot",): 3, ("fast",): 1, None: 49},
            "earlier overlap with the original assignment hits")
    extended = check_extension()
    require(Counter(evidence.get(k) for k in extended) == {("pilot",): 5, ("fast",): 19, None: 71},
            "overlap with the extended assignment hits")
    key = "813993233b60db70b526063b711ac7395567d2d198665165a4a35d9052167edf"
    require(key in extended and evidence[key] == ("fast",), "reported whole shape already counted")
    print(f"Five labels: {len(evidence)} of 1317 shapes covered, {1317 - len(evidence)} open")


def check_displacements():
    expected = {1, 2, 7, 13, 14, 26, 91}
    orbits = {g: {g*u % MODULUS for u in UNITS} for g in expected}
    require(all(t in orbits[gcd(t, MODULUS)] for t in range(1, MODULUS)),
            "seven displacement representatives under multiplication by units")
    require(sum(map(len, orbits.values())) == MODULUS - 1, "disjoint displacement orbits")
    rows = (ROOT / "nine-five-displacement-pilot.out").read_text().splitlines()
    keys = set()
    for row in rows:
        key, result, digest = row.split()
        require(is_digest(key) and is_digest(digest) and result == "UNKNOWN", "displacement pilot")
        keys.add(key)
    require(len(rows) == len(keys) == 7, "seven distinct displacement timeouts")
    require(mask_orbits(6) == 11_448_477, "six-label masks")
    print("Six labels: 7 displacement cases, all unresolved by the pilot")


def check():
    hashes = read_hashes("source.sha256")
    individual_receipts = sorted(name for name in hashes if name.endswith(".individual.replay"))
    shape_receipts = sorted(name for name in hashes if name.endswith(".shape.sha256"))
    copies = (
        "nine-four.panel", "prefix11.replay", "nine-window.sha256",
        "nine-fibres.sha256", "nine-order26.replay", "nine-order26-ap.replay",
        "five-complete.sha256", "five-diagonal-closed.out",
        "five-blocks-close.hits", "five-blocks-close.sha256", "row-nine.models",
        "nine-five-projection-checkpoint.out", "nine-five-projection-pilot.keys",
        "nine-five-projection-pilot.out",
        "nine-five-projection-1001.out", "six-label-next.hits",
        "nine-five-lifts.closed", "nine-five-lifts.interval.closed",
        "nine-five-lifts.open.tsv", "nine-five-lifts.final-receipt",
        "nine-five-lifts.sha256", "nine-five-displacement-pilot.out",
        *individual_receipts, *shape_receipts,
    )
    for name in copies:
        digest = sha256((ROOT / name).read_bytes()).hexdigest()
        require(digest == hashes.get(name), f"snapshot hash for {name}")

    header, *rows = (ROOT / "nine-four.panel").read_text().splitlines()
    fields = header.split()
    summary = dict(zip(fields[::2], fields[1::2], strict=True))
    require(summary["size"] == "11" and summary["shards"] == "128", "panel scope")
    require(len(rows) == int(summary["shapes"]) == 48, "panel shape count")
    require(
        all(summary[name] == "0" for name in ("order13", "order14", "order26", "paired")),
        "panel collection filters",
    )

    panel = {}
    record_total = 0
    by_order = {13: set(), 14: set(), 26: set()}
    by_spacing = {1: set(), 2: set()}
    windows = {1: set(), 7: set()}
    last_sites = ()
    for row in rows:
        key, records, assignments, *coordinates = row.split()
        require(is_digest(key) and key not in panel, "unique shape key")
        sites = tuple(map(int, coordinates))
        require(len(set(sites)) == len(sites) == 11, f"eleven distinct sites for {key}")
        require(all(0 <= x < MODULUS for x in sites), f"coordinate range for {key}")
        require(sites == normalize(sites) and sites > last_sites, f"normalization for {key}")
        require(0 < int(assignments) <= int(records), f"assignment count for {key}")
        panel[key] = sites
        last_sites = sites
        record_total += int(records)

        for order, keys in by_order.items():
            index = MODULUS // order
            if len({x % index for x in sites}) == 1:
                keys.add(key)
        for step, keys in windows.items():
            if is_window_shape(sites, step):
                standard_window = {i * step + lift for i in range(6) for lift in (0, ANTIPODE)}
                require(set(sites) <= standard_window, f"recorded window position for {key}")
                keys.add(key)
        if key in windows[1]:
            require(int(assignments) == 28, f"unit-step window assignment count for {key}")
            require(len({x % 7 for x in sites}) == 6, f"unit-step window residues for {key}")
        if key in windows[7]:
            require(int(assignments) == 8, f"order-26 window assignment count for {key}")
            require(key in by_order[26], f"order-26 window is contained in a coset for {key}")
        spacing = fibre_spacing(sites)
        if spacing in by_spacing:
            require({x % 26 for x in sites} == {0, spacing}, f"recorded fibre position for {key}")
            by_spacing[spacing].add(key)

    require(
        record_total == int(summary["records"]) == int(summary["other"]) == 2293,
        "panel record total",
    )
    require([len(keys) for keys in by_order.values()] == [1, 6, 5], "subgroup shape counts")
    require([len(keys) for keys in by_spacing.values()] == [6, 6], "fibre shape counts")
    require(
        len(windows[1]) == 3 and
        {key[:8] for key in windows[1]} == {"30e700aa", "6cf415ee", "32754472"},
        "unit-step window shape keys",
    )
    require(len(windows[7]) == 3, "order-26 window shape count")
    order26_rows = [row for row in rows if row.split()[0] in windows[7]]
    require(
        (ROOT / "nine-order26.replay").read_text().splitlines() == order26_rows,
        "order-26 replay rows match the panel",
    )
    require(set(read_hashes("nine-window.sha256")) == {
        "window.words", "window/window.cnf", "window/window.control",
        "window/window.drat", "window/test.sat",
    }, "window receipt artifacts")
    fibre_hashes = read_hashes("nine-fibres.sha256")
    fibre_artifacts = {
        spacing: {
            f"fibres/spacing{spacing}.{kind}"
            for kind in ("words", "cnf", "control", "sat", "drat")
        }
        for spacing in by_spacing
    }
    checked_spacings = {
        spacing: artifacts for spacing, artifacts in fibre_artifacts.items()
        if artifacts <= fibre_hashes.keys()
    }
    require(
        checked_spacings and set(fibre_hashes) == set().union(*checked_spacings.values()),
        "complete fibre receipt artifacts",
    )

    individual_keys = read_individual_keys("prefix11.replay")
    require(individual_keys == list(panel)[:11], "individual receipts match first eleven shapes")

    groups = {
        "order-13 coset": by_order[13],
        "order-14 coset": by_order[14],
        "unit-step antipodal window": windows[1],
        "order-26 antipodal window": windows[7],
        "order-26 progression": {read_order26_progression(rows)},
        "first individual replay batch": set(individual_keys),
    }
    for spacing in checked_spacings:
        groups[f"order-seven fibres at spacing {spacing}"] = by_spacing[spacing]
    for name in individual_receipts:
        groups[name] = set(read_individual_keys(name))
    for name in shape_receipts:
        groups[name] = {read_shape_key(name)}
    require(
        all(a.isdisjoint(b) for a, b in combinations(groups.values(), 2)),
        "disjoint covered groups",
    )
    covered = set.union(*groups.values())
    other_order26 = by_order[26] - by_order[13] - windows[7]
    require(
        other_order26 == groups["order-26 progression"]
        and {panel[key] for key in other_order26} == {tuple(range(0, 71, 7))},
        "order-26 progression geometry",
    )
    require(covered == panel.keys(), "complete panel coverage")
    require(mask_orbits(4) == 67_155, "four-label masks")
    require(mask_orbits(5) == 1_001_856, "five-label masks")
    print(f"{record_total} records, {len(panel)} normalized shapes")
    for label, keys in groups.items():
        print(f"{len(keys):2}  {label}")
    print(f"{len(covered)} of {len(panel)} covered in the audit")
    check_five_labels({panel[key] for key in by_order[13] | by_order[14]})
    check_displacements()


if __name__ == "__main__":
    check()
