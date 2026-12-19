#!/usr/bin/env python3
"""Check all small graph inequalities and minimize the resulting energy."""
from argparse import ArgumentParser
from itertools import combinations, combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from edges import Formula, require, prove

BLANKS = (0, 0, 0, 0, 0, 0, 3, 6, 8, 12, 15, 22, 30)


def roots(n, k):
    # At most k blanks. The maximum degree is at least the mean degree.
    least = (2*(comb(n, 2)-k)+n-1)//n
    for degree in range(least, min(n-1, 8)+1):
        for red in range((degree+1)//2, min(degree, 4)+1):
            yield degree, red


def check_model(n, f, output):
    """Read the concrete edges, then ignore every auxiliary variable."""
    model = {int(z) for line in output.splitlines() if line.startswith(b"v ")
             for z in line.split()[1:]}
    e = {}
    vx = range(n)
    for i, j in combinations(vx, 2):
        choices = [c for c in range(3) if f.edge(i, j, c) in model]
        require(len(choices) == 1, "invalid model")
        e[i, j] = e[j, i] = choices[0]
    require(sum(c == 2 for c in e.values()) == 2*BLANKS[n], "incorrect witness size")
    for i in vx:
        for c in (0, 1):
            require(sum(e[i, j] == c for j in vx if i != j) <= 4, "excess colour degree")
    for i, j in combinations(vx, 2):
        common = {e[i, t] for t in vx if t not in (i, j) and e[i, t] == e[j, t]} - {2}
        require(len(common) <= 1 and e[i, j] not in common, "invalid common neighbours")


def small(folder, solver, n, model_options):
    k = BLANKS[n]
    for d, r in roots(n, k-1):
        f = Formula(n)
        f.build(d, k-1, r)
        prefix = folder / f"size-{n}-degree-{d}-red-{r}"
        cnf, drat = prefix.with_suffix(".cnf"), prefix.with_suffix(".drat")
        f.write(cnf)
        result = subprocess.run([solver, str(cnf), str(drat)], stdout=subprocess.DEVNULL)
        require(result.returncode == 20 and drat.is_file() and drat.stat().st_size,
                f"unresolved instance {prefix.name}")
        p = subprocess.run(["drat-trim", str(cnf), str(drat)], capture_output=True)
        prefix.with_suffix(".check").write_bytes(p.stdout)
        require(p.returncode == 0 and b"s VERIFIED" in p.stdout.splitlines(), "unverified proof")
    for d, r in roots(n, k):
        f = Formula(n)
        f.build(d, k, r)
        cnf = folder / f"model-{n}.cnf"
        f.write(cnf)
        p = subprocess.run([solver, *model_options, str(cnf)], capture_output=True)
        require(p.returncode in (10, 20), f"{solver} failed ({p.returncode}) {p.stderr[:300]!r}")
        if p.returncode == 10:
            check_model(n, f, p.stdout)
            cnf.with_suffix(".model").write_bytes(p.stdout)
            print(f"Size {n}, sharp lower bound {k} blank edges.", flush=True)
            return
    raise ValueError("no matching upper example")


def lower(p):
    # 181 nonzero shifts. The directed count is even.
    return 2*max(0, (7*p-40*181+1)//2, (27*p-210*181+3)//4)


def minimize(s):
    best = None
    where = []
    off_center = None
    for a, b, c in combinations_with_replacement(range(92), 3):
        d = s-a-b-c
        sizes = (a, b, c, d)
        if not c <= d <= 91 or sum(i % 2 for i in sizes) != s % 2:
            continue
        value = sum(lower(i*j) for i, j in combinations(sizes, 2))
        # If 91 is deficient, subtract its largest possible contribution.
        # Some class misses 91 in its differences. Its size is at least a.
        if s == 164:
            residual = value - (180-2*a)**2//3
            if off_center is None or residual < off_center:
                off_center = residual
        if best is None or best > value:
            best, where = value, []
        if value == best:
            where.append(sizes)
    h = 181-s
    pairs = (best+h-1)//h
    total = isqrt(3*pairs-1)+1
    largest = (total+2)//3
    print(f"Mass {s}, minimum {best} at {where}, pair sum {pairs}, "
          f"total at least {total}, largest at least {largest}.")
    if s == 164:
        pair = (off_center+15)//16
        off_total = isqrt(3*pair-1)+1
        require((off_center, pair, off_total, (off_total+2)//3) == (23515, 1470, 67, 23),
                "unexpected noncentral bound")
        print("After removing 91, at least 23,515 in total and 1,470 in one direction.")
    return best, total, largest


def arithmetic():
    for n in range(15):
        if n <= 12:
            m = 2*BLANKS[n]
        else:
            m = 2*((5*comb(n, 2)+10)//11)
        require(m >= 7*n-40 and 2*m >= 27*n-210, "small line bound failed")
    for n in range(15, 183):
        require(n*(3*n-19) >= max(4*(7*n-40), 2*(27*n-210)), "large line bound failed")
    require(minimize(164) == (27120, 70, 24), "incorrect first minimum")
    require(minimize(165) == (27960, 73, 25), "incorrect second minimum")


def run(folder, solver):
    model_options = []
    if solver == "cadical":
        # Version 3.0 prints a full model by default. Version 3.1 needs a flag.
        help_text = subprocess.check_output([solver, "--help"])
        if b"--modelalllits" in help_text:
            model_options.append("--modelalllits")
    for n in range(6, 12):
        small(folder, solver, n, model_options)
    for degree in (7, 8):
        prove(folder, degree, solver)
    arithmetic()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="new directory for inputs and proofs")
    parser.add_argument("--solver", choices=("kissat", "cadical"), default="kissat")
    args = parser.parse_args()
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
        run(args.keep, args.solver)
    else:
        with TemporaryDirectory(prefix="energy-") as tmp:
            run(Path(tmp), args.solver)


if __name__ == "__main__":
    main()
