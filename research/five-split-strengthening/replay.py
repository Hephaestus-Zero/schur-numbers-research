"""Run Eşer's two full-group checkers on the S(5)-free core list."""

import argparse
import csv
import hashlib
import io
import os
import subprocess
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from cores import M, cases, fold

HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def record(i, core, signed):
    data = [i, 0]
    for block in core + ((),) * (5 - len(core)):
        if signed:
            block = sorted(set(block) | {M - x for x in block})
        data.extend([len(block), *block])
    return " ".join(map(str, data)) + "\n"


def run(binary, signed, batch):
    stream = "".join(record(i, c, signed) for i, (c, ds) in batch)
    lines = subprocess.run(
        [str(binary)], input=stream, text=True, check=True, capture_output=True
    ).stdout.splitlines()
    stages = []
    for (i, _), line in zip(batch, lines, strict=True):
        fields = line.split()
        require(len(fields) == (7 if signed else 5), line)
        j, part, stage, *stats = map(int, fields[:-1])
        require((j, part) == (i, 0), line)
        require(
            (stage == 0 and fields[-1] == "open")
            or (
                1 <= stage <= 5
                and fields[-1] == "excluded"
                and (not signed or 0 < stats[-1] < M)
            ),
            line,
        )
        stages.append((i, stage))
    return stages


def replay(root, jobs, table):
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        expected, path = row.split()
        require(
            hashlib.sha256((root / path).read_bytes()).hexdigest() == expected, path
        )
    results = []
    batches = [list(enumerate(table[i : i + 64], i)) for i in range(0, len(table), 64)]
    with (
        tempfile.TemporaryDirectory() as tmp,
        ThreadPoolExecutor(max_workers=jobs) as pool,
    ):
        for signed, path in [
            (True, "five/cyclic.cpp"),
            (False, "tests/cyclic_check.cpp"),
        ]:
            binary = Path(tmp) / Path(path).stem
            subprocess.run(
                [
                    os.environ.get("CXX", "c++"),
                    "-std=c++20",
                    "-march=native",
                    "-O3",
                    str(root / path),
                    "-o",
                    str(binary),
                ],
                check=True,
            )
            futures = [pool.submit(run, binary, signed, batch) for batch in batches]
            stages = dict(item for task in futures for item in task.result())
            require(set(stages) == set(range(len(table))), path)
            print(path, sorted(Counter(stages.values()).items()), flush=True)
            results.append({i for i, s in stages.items() if s == 0})
    require(results[0] == results[1], "Open cases disagree")
    return results[0]


def witnesses(table, opened):
    out = io.StringIO()
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(
        ["case", "representative_support", "nonempty_colour_cores", "folded_coset"]
    )
    counts = Counter()
    for i in sorted(opened):
        core, ds = table[i]
        (a,) = [block for block in core if 182 in block]
        for m in a:
            if m == 182:
                continue
            orbit = sorted({fold(m + 182 * j) for j in range(3)})
            if set(orbit) <= set(a) and (
                273 in orbit or len(orbit) == 3 and 182 not in orbit
            ):
                break
        else:
            raise ValueError(("No guaranteed matched label", i))
        counts[len(orbit)] += 1
        writer.writerow(
            [i, labels(sorted(ds)), " | ".join(map(labels, core)), labels(orbit)]
        )
    print("Witness counts by orbit size", sorted(counts.items()))
    require(counts == {2: 82, 3: 6}, "Unexpected survivors")
    return out.getvalue()


def labels(values):
    return " ".join(map(str, values))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "package", type=Path, help="Pinned research/schur-546 directory"
    )
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--dump-folded", type=Path, help="Save unsigned checker input")
    parser.add_argument(
        "--out",
        type=Path,
        help="Write witnesses here instead of checking the supplied CSV",
    )
    args = parser.parse_args()
    table = list(cases())
    require(len(table) == 42998, "Core count")
    if args.dump_folded:
        args.dump_folded.write_text(
            "".join(record(i, c, False) for i, (c, _) in enumerate(table))
        )
    csv_text = witnesses(table, replay(args.package, args.jobs, table))
    if args.out:
        args.out.write_text(csv_text)
    else:
        require(
            csv_text == (HERE / "exceptions.csv").read_text(), "Witness data mismatch"
        )
    print("All cores accounted for.")
