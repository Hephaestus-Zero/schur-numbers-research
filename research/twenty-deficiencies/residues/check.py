#!/usr/bin/env python3
"""Run the sign-pair computation with fresh C++ executables and no input table."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from catalogue import check_sizes, require, verify

HERE = Path(__file__).resolve().parent
SORTED_SHA = "c3a2a43a7cee399d80da3ae422362cd1ecd808c268f751b4148d24b6927f047c"


def executable(source, work):
    path = work / source.stem
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3", "-Wall", "-Wextra",
                    str(source), "-o", str(path)], check=True)
    return path


def enumerate_sets(work, independent=False):
    source = HERE / "parity.cpp"
    if independent:
        source = HERE.parent / "tests" / "check_residue_catalogue.cpp"
    data = work / (source.stem + ".txt")
    exe = executable(source, work)
    with data.open("wb") as output:
        subprocess.run([str(exe)], check=True, stdout=output)
    return data


def compare(data, other=None):
    lines = sorted(data.read_bytes().splitlines(keepends=True))
    if other is not None:
        require(lines == sorted(other.read_bytes().splitlines(keepends=True)),
                "the two maximal-set lists differ")
        print("The maximal-set lists agree before unit reduction.", flush=True)
    require(sha256(b"".join(lines)).hexdigest() == SORTED_SHA, "unexpected catalogue digest")


def run(work, independent):
    work = work.resolve()
    data = enumerate_sets(work)
    compare(data, enumerate_sets(work, True) if independent else None)
    with data.open(encoding="ascii") as rows:
        n, passing = verify(rows)
    print(f"{n} normalized maximal sets. Large difference sets by size {passing}.")
    counts, least, patterns = check_sizes()
    print(f"{counts} size triples with b <= 22. Least representation bound {least}.")
    print("Pattern size, upper bound, required pairs", patterns, flush=True)
    checker = executable(HERE / "balanced.cpp", work)
    with data.open("rb") as source:
        output = subprocess.check_output([str(checker)], stdin=source)
    (work / "balanced.txt").write_bytes(output)
    print(output.decode("ascii"), end="")
    require(output.splitlines() == (HERE / "expected.txt").read_bytes().splitlines(),
            "unexpected balanced-case report")
    print("All 71-sign cases excluded. At least 20 of labels 1 through 90 are deficient")
    print("when neither 182 nor 364 has the colour of 546. This is a finite computation.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--independent", action="store_true", help="also run the second enumerator")
    parser.add_argument("--keep", type=Path, help="create and preserve this work directory")
    args = parser.parse_args()
    if args.keep is not None:
        args.keep.mkdir(parents=True, exist_ok=False)
        run(args.keep, args.independent)
    else:
        with TemporaryDirectory(prefix="schur-residues-") as tmp:
            run(Path(tmp), args.independent)


if __name__ == "__main__":
    main()
