"""Join the pinned private representative snapshot to Eşer's pinned evidence."""

import argparse
from collections import Counter, defaultdict
import csv
from hashlib import file_digest, sha256
import json
from math import gcd
from pathlib import Path
import tarfile


N = 546
COMMIT = "164eb8b51208766d977239b4d5362db397e995bb"
ARCHIVE_SHA = "35429e1ffb9a0480798889e7ee83c9df28c9d8e26174582ab531cdb487bd755f"
SNAPSHOT_SHA = "3c3ab06bfa9263b051d9537d9cf4495ad0a1e598e12975a691d33cc165468248"
MEMBER_SHAS = {
    "map.csv": "dda0ab8272124e094f70e1e5dd97de8bf32a2ccac39be8179e04cc1acf2e8162",
    "bridge.csv": "7940c098271df3389d1dd157890e2a7e449e5a320f4e77b0899b7826e96f63e7",
    "five.csv": "51dc778ded1c801da8f49e5181a22e6bf93b668b77e8eff692e84c67669bfaf2",
    "mixed.csv": "8741d4f1286d498bf96de9f48e67a50897de25079e262d236a02e396b2d29d42",
    "residual.csv": "ed1269a0f165c1bdf269855ecf5b9c274e936610a17e0bcb4134ba0797460528",
}
RECORD_FIELDS = {"five.csv": "id", "mixed.csv": "id", "residual.csv": "type_set"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def checked_bytes(data, expected_sha, label):
    check(sha256(data).hexdigest() == expected_sha, f"SHA-256 mismatch: {label}")
    return data.decode("ascii")


def ints(field):
    return tuple(map(int, field.split()))


def field(numbers):
    return " ".join(map(str, numbers))


def read_snapshot(path):
    source = checked_bytes(path.read_bytes(), SNAPSHOT_SHA, path)
    partition_ids = set()
    keys = Counter()
    for line in source.splitlines():
        partition, *split, hues = line.split()[:7]
        partition = int(partition)
        check(partition not in partition_ids, f"Repeated private partition {partition}")
        partition_ids.add(partition)
        support = tuple(map(int, split))
        check(len(support) == 5 and support == tuple(sorted(set(support)))
              and 0 < support[0] < support[-1] < N // 2 and 182 in support,
              f"Invalid support in partition {partition}")
        check(len(hues) == 10 and set(hues) <= set("012345"),
              f"Invalid endpoint hues in partition {partition}")
        terminal = [N]
        for i, x in enumerate(support):
            low, high = hues[2 * i:2 * i + 2]
            check((low == "5") != (high == "5"),
                  f"Expected one terminal-colour site per split in partition {partition}")
            terminal.append(x if low == "5" else N - x)
        sites = set(terminal)
        check(all(x + y not in sites for x in sites for y in sites),
              f"Terminal sites are not sum-free in partition {partition}")
        keys[support, tuple(sorted(terminal))] += 1

    check(len(partition_ids) == 2727 and len(keys) == 1019
          and len({support for support, _ in keys}) == 866,
          "Unexpected private panel sizes")
    return keys


def load_evidence(path):
    with path.open("rb") as archive:
        check(file_digest(archive, "sha256").hexdigest() == ARCHIVE_SHA,
              f"SHA-256 mismatch: {path}")
        archive.seek(0)
        with tarfile.open(fileobj=archive, mode="r:gz") as bundle:
            root = f"schur-numbers-research-{COMMIT}/research/schur-546/evidence"
            evidence = {}
            for name, digest in MEMBER_SHAS.items():
                with bundle.extractfile(f"{root}/{name}") as member:
                    content = checked_bytes(member.read(), digest, name)
                evidence[name] = list(csv.DictReader(content.splitlines()))
    return evidence


def index_placements(rows):
    by_key = {}
    for row in rows:
        key = ints(row["support"]), ints(row["terminal_positions"])
        check(key not in by_key, f"Repeated public placement {key}")
        by_key[key] = row
    return by_key


def index_records(evidence):
    by_table = {}
    for table, record_field in RECORD_FIELDS.items():
        records = defaultdict(list)
        for row in evidence[table]:
            records[int(row[record_field])].append(row)
        for record, rows in records.items():
            if table == "residual.csv":
                partitions = sorted(int(row["partition"]) for row in rows)
                check(partitions == list(range(1, len(rows) + 1)),
                      f"Invalid partition indices for {table} record {record}")
            else:
                check(len(rows) == 1, f"Repeated {table} record {record}")
        by_table[table] = records
    return by_table


def join(snapshot, evidence):
    placements = index_placements(evidence["map.csv"])
    bridge = index_placements(evidence["bridge.csv"])
    check(len(placements) == 43255 and placements.keys() == bridge.keys(),
          "Map and bridge placement indices disagree")
    missing = snapshot.keys() - placements.keys()
    check(not missing, f"{len(missing)} private keys missing from the separate-test map")
    records = index_records(evidence)
    joined = []
    used = defaultdict(set)
    summary = {table: Counter() for table in RECORD_FIELDS}
    for key, partition_count in sorted(snapshot.items()):
        support, terminal = key
        row = placements[key]
        status = bridge[key]["status"]
        check(status == "maximal", f"Unexpected simultaneous-test status {status} for {key}")
        selected = ints(row["selected_sites"])
        expected = tuple(N - x if x in terminal else x for x in support)
        check(selected == expected, f"Map selection disagrees with forced selection for {key}")
        table = row["table"]
        ids = ints(row["record_ids"])
        check(ids and ids == tuple(sorted(set(ids))), f"Invalid record list for {key}")
        for record in ids:
            cases = records[table].get(record)
            check(cases and all(case["result"] == "excluded" for case in cases),
                  f"Missing or open evidence for {table} record {record}")
        used[table].update(ids)
        joined.append({
            "support": field(support),
            "terminal_positions": field(terminal),
            "endpoint_partition_count": partition_count,
            "selected_sites": field(selected),
            "bridge_status": status,
            "table": table,
            "record_ids": field(ids),
        })
        summary[table]["placements"] += 1
        summary[table]["endpoint_partitions"] += partition_count
        summary[table]["record_links"] += len(ids)

    for table in RECORD_FIELDS:
        summary[table]["distinct_record_ids"] = len(used[table])
        summary[table]["distinct_evidence_rows"] = sum(len(records[table][i]) for i in used[table])
    return joined, summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="Private after-focus.cl snapshot")
    parser.add_argument("archive", type=Path, help="Pinned GitHub source tar.gz")
    parser.add_argument("output", type=Path, help="Path for the placement-level CSV")
    args = parser.parse_args()
    snapshot = read_snapshot(args.snapshot)
    joined, summary = join(snapshot, load_evidence(args.archive))
    with args.output.open("w", encoding="ascii", newline="") as output:
        writer = csv.DictWriter(output, fieldnames=list(joined[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(joined)
    receipt = {
        "endpoint_partitions": snapshot.total(),
        "placements": len(snapshot),
        "supports": len({support for support, _ in snapshot}),
        "placement_gcd": Counter(gcd(*support) for support, _ in snapshot),
        "bridge_status": Counter(row["bridge_status"] for row in joined),
        "exclusions": summary,
        "csv_sha256": sha256(args.output.read_bytes()).hexdigest(),
    }
    print(json.dumps(receipt, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
