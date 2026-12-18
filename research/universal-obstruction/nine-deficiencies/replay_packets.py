#!/usr/bin/env python3
"""Replay the five-label LRAT and exact-lift DRAT packets, if available.

Run check.py first to validate the shape keys, formula tables and checkpoint.
Only verified rows have a proof to replay. No archive paths are extracted.
"""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from re import fullmatch
import subprocess
import tarfile
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def hashes(name):
    return {path: digest for digest, path in
            map(str.split, (ROOT / name).read_text().splitlines())}


def receipt_paths(stem, cnf_dir, proof_dir):
    paths = {}
    for row in (ROOT / f"nine-five-{stem}.out").read_text().splitlines():
        key, status, cnf, *proof = row.split()
        if status == "VERIFIED":
            paths[f"{cnf_dir}/{key}.augmented.cnf"] = cnf
            paths[f"{proof_dir}/{key}.lrat"] = proof[0]
    return paths


def replay(cnf, proof):
    if proof.suffix == ".lrat":
        command = ["cake_lpr", "--CML_HEAP_SIZE=2048", str(cnf), str(proof)]
        result = subprocess.run(command, capture_output=True, timeout=300)
        # Some checker errors also return zero. Require the exact success line.
        success = result.stdout.splitlines() == [b"s VERIFIED UNSAT"] and not result.stderr.strip()
    else:
        command = ["drat-trim", str(cnf), str(proof)]
        result = subprocess.run(command, capture_output=True, timeout=300)
        success = b"s VERIFIED" in result.stdout.splitlines()
    require(result.returncode == 0 and success, f"Failed {proof.name}")


def verify_archive(path, digest, files, work, kind):
    checksum = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            checksum.update(block)
    require(checksum.hexdigest() == digest, f"Wrong archive digest for {path.name}")
    count = 0
    pending = {}
    with subprocess.Popen(["zstd", "-q", "-dc", "--", str(path)], stdout=subprocess.PIPE) as zstd:
        with tarfile.open(fileobj=zstd.stdout, mode="r|", bufsize=1 << 20) as archive:
            for member in archive:
                name = member.name
                if kind == "fast":
                    match = fullmatch(r"full-fast/\d{3}/(.+)", name)
                    if not match:
                        continue
                    name = match[1]
                if name not in files:
                    continue
                require(member.isfile(), f"Bad member {name}")
                # Ordinary lifts use a subdirectory for each exterior pair.
                # Projected cases put the same shape key in both filenames.
                case = name.rsplit(".", 1)[0] if kind == "exact" else Path(name).name.split(".")[0]
                ext = Path(name).suffix
                local = work / (sha256(case.encode()).hexdigest() + ext)
                checksum = sha256()
                with archive.extractfile(member) as stream, local.open("xb") as output:
                    for block in iter(lambda: stream.read(1 << 20), b""):
                        checksum.update(block)
                        output.write(block)
                require(checksum.hexdigest() == files.pop(name), f"Wrong digest for {name}")
                if case not in pending:
                    pending[case] = local
                    continue
                other = pending.pop(case)
                cnf, proof = (local, other) if ext == ".cnf" else (other, local)
                require(cnf.suffix == ".cnf" and proof.suffix in (".drat", ".lrat"),
                        f"Unpaired files for {case}")
                replay(cnf, proof)
                cnf.unlink()
                proof.unlink()
                count += 1
        while zstd.stdout.read(1 << 20):
            pass
        require(zstd.wait() == 0, f"Decompression failed for {path.name}")
    require(not pending, f"Unpaired formulas or proofs in {path.name}")
    return count


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing the .tar.zst packets")
    parser.add_argument("--work", type=Path, help="existing directory for temporary proof pairs")
    parser.add_argument("--only", choices=("pilot", "fast", "retry", "exact"))
    args = parser.parse_args()
    archives = hashes("five-packets.sha256")
    tables = {
        "pilot": (receipt_paths("projection-pilot", "v2-formulas", "v2-pilot"),
                  [("projection-pilot", 39)]),
        "fast": (receipt_paths("fast", "formulas", "results"),
                 [("fast-first864", 864), ("fast-tail230", 230)]),
        "retry": (receipt_paths("tighten-retry", "formulas", "results"), [("tight-retry", 3)]),
        "exact": (hashes("nine-five-lifts.exact.sha256"), [("order26", 319)]),
    }
    with TemporaryDirectory(dir=args.work) as folder:
        for kind, (files, packets) in tables.items():
            if args.only and args.only != kind:
                continue
            for stem, expected in packets:
                name = f"h9-f5-{stem}.tar.zst"
                n = verify_archive(args.directory / name, archives[name], files, Path(folder), kind)
                require(n == expected, f"{name}: checked {n} pairs, expected {expected}")
                print(f"{name}: verified {n} proofs", flush=True)
            require(not files, f"Missing {len(files)} files for {kind}")


if __name__ == "__main__":
    main()
