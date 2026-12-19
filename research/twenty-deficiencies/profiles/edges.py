#!/usr/bin/env python3
"""A sharp abstract bound on the number of good edges on twelve points.

Generate two CNFs from first principles. Require a verified DRAT proof
for each negative result. Check the boundary examples directly.
"""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

N = 12
V = range(N)
PAIRS = list(combinations(V, 2))
RED, BLUE, HOLE = range(3)

# Extremizers of the graph relaxation, with maximum degrees 7 and 8.
# A dash is an uncoloured edge. These are not Schur words.
EXAMPLES = {
    7: """
.RRRRBBB----
R.B--R--RRBB
RB.--BRBR-R-
R--.BRB-RBR-
R--B.R--R-R-
BRBRR.-----R
B-RB--.R-R--
B-B---R.--RB
-RRRR---.BBB
-R-B--R-B.-R
-BRRR--RB-.-
-B---R-BBR-.
""",
    8: """
.RRRRBBBB---
R.B--R---RBB
RB.--BRB-RR-
R--.B-R--BR-
R--B.-BRBRR-
BRB--.--R-RB
B-RRB-.R---B
B-B-R-R.---B
B---BR--.R-R
-RRBR---R.B-
-BRRRR---B.-
-B---BBBR--.
""",
}


def require(claim, why):
    if not claim:
        raise ValueError(why)


def check_graph(rows, degree):
    """Check a witness using only the three stated graph rules."""
    require(len(rows) == N and all(len(r) == N for r in rows), "bad dimensions")
    require(all(rows[x][x] == "." for x in V), "loop")
    require(all(rows[x][y] == rows[y][x] in "RB-" for x, y in PAIRS), "asymmetry")
    require(sum(rows[x][y] == "-" for x, y in PAIRS) == 30, "wrong edge count")
    require(max(N-1-r.count("-") for r in rows) == degree, "incorrect root case")
    for r in rows:
        require(r.count("R") <= 4 and r.count("B") <= 4, "colour degree too large")
    for x, y in PAIRS:
        common = {rows[x][t] for t in V if rows[x][t] == rows[y][t]} & {"R", "B"}
        require(rows[x][y] not in common, "monochromatic triangle")
        require(len(common) <= 1, "two common-neighbour colours")


class Formula:
    def __init__(self, n=N):
        self.n = n
        self.ids = {}
        self.clauses = []

    def var(self, *key):
        return self.ids.setdefault(key, len(self.ids)+1)

    def add(self, *lits):
        self.clauses.append(lits)

    def edge(self, i, j, colour):
        return self.var("edge", min(i, j), max(i, j), colour)

    def at_most(self, literals, limit):
        """Direct subsets for vertex degrees, a forward counter for the total."""
        if len(literals) <= N:
            for group in combinations(literals, limit+1):
                self.add(*(-x for x in group))
            return
        old = []
        for i, x in enumerate(literals):
            # row[j] is forced after at least j+1 true inputs.
            row = [self.var("count", i, j) for j in range(min(limit, i+1))]
            self.add(-x, row[0])
            for j, before in enumerate(old):
                self.add(-before, row[j])
                if j+1 == limit:
                    self.add(-before, -x)
                else:
                    self.add(-before, -x, row[j+1])
            old = row

    def order(self, block):
        """Take a lexicographically least adjacency matrix inside each orbit."""
        for i, j in combinations(block, 2):
            same = self.var("equal", i, j, 0)
            self.add(same)
            for t in range(1, self.n):
                if t in (i, j):
                    continue
                after = self.var("equal", i, j, t)
                for colour in range(3):
                    a = self.edge(i, t, colour)
                    for smaller in range(colour):
                        self.add(-same, -a, -self.edge(j, t, smaller))
                    self.add(-same, -a, -self.edge(j, t, colour), after)
                same = after

    def build(self, degree, limit=29, reds=4):
        require(0 <= degree <= min(8, self.n-1), "unexpected root degree")
        require(0 <= degree-reds <= reds <= 4, "unexpected colour degrees")
        vertices = range(self.n)
        pairs = list(combinations(vertices, 2))
        e = self.edge
        for i, j in pairs:
            choices = [e(i, j, colour) for colour in range(3)]
            self.add(*choices)
            for a, b in combinations(choices, 2):
                self.add(-a, -b)
            # A free choice of side on a hole. A two-edge path of
            # one colour forces the opposite side on its endpoints.
            side = self.var("side", i, j)
            for colour in (RED, BLUE):
                literal = side if colour == BLUE else -side
                self.add(-e(i, j, colour), literal)
                for t in vertices:
                    if t not in (i, j):
                        self.add(-e(i, t, colour), -e(j, t, colour), -literal)
        for i in vertices:
            for colour in (RED, BLUE):
                self.at_most([e(i, j, colour) for j in vertices if j != i], 4)
        if degree < 8:
            for i in vertices:
                self.at_most([-e(i, j, HOLE) for j in vertices if j != i], degree)
        for j in range(1, reds+1):
            self.add(e(0, j, RED))
        for j in range(reds+1, degree+1):
            self.add(e(0, j, BLUE))
        self.at_most([e(i, j, HOLE) for i, j in pairs], limit)
        for block in (range(1, reds+1), range(reds+1, degree+1), range(degree+1, self.n)):
            self.order(block)
        # Redundant: two red-blue paths on the same endpoints
        # give the two common-neighbour colours at the middle points.
        for i, j in pairs:
            for p, q in combinations([v for v in vertices if v not in (i, j)], 2):
                for c in (RED, BLUE):
                    self.add(-e(i, p, c), -e(j, p, 1-c), -e(i, q, c), -e(j, q, 1-c))

    def write(self, path):
        with path.open("w", encoding="ascii") as out:
            print("p cnf", len(self.ids), len(self.clauses), file=out)
            for clause in self.clauses:
                print(*clause, 0, file=out)


def control(degree):
    """Extend the concrete witness to a model of every auxiliary clause."""
    rows = EXAMPLES[degree].split()
    check_graph(rows, degree)
    formula = Formula()
    formula.build(degree, limit=30)
    assignment = {}
    for key, number in formula.ids.items():
        tag, i, j, *rest = key
        if tag == "edge":
            value = rows[i][j] == "RB-"[rest[0]]
        elif tag == "side":
            common_red = any(rows[i][t] == rows[j][t] == "R" for t in V)
            value = rows[i][j] == "B" or common_red
        elif tag == "equal":
            value = all(rows[i][t] == rows[j][t]
                        for t in range(1, rest[0]+1) if t not in (i, j))
        elif tag == "count":
            value = sum(rows[x][y] == "-" for x, y in PAIRS[:i+1]) > j
        else:
            raise ValueError("unexpected auxiliary variable")
        assignment[number] = value
    for clause in formula.clauses:
        require(any(assignment[abs(lit)] == (lit > 0) for lit in clause),
                f"failed 30-hole extension in clause {clause}")

def prove(folder, degree, solver):
    control(degree)
    formula = Formula()
    formula.build(degree)
    base = Path(folder) / f"degree-{degree}"
    cnf, proof = base.with_suffix(".cnf"), base.with_suffix(".drat")
    formula.write(cnf)
    print(f"Degree {degree}, {len(formula.ids)} variables, {len(formula.clauses)} clauses.",
          flush=True)
    with base.with_suffix(".solver").open("wb") as output:
        result = subprocess.run([solver, str(cnf), str(proof)], stdout=output,
                                stderr=subprocess.STDOUT)
    require(result.returncode == 20, "solver did not report UNSAT")
    require(proof.is_file() and proof.stat().st_size > 0, "missing proof")
    check = subprocess.run(["drat-trim", str(cnf), str(proof)], stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
    base.with_suffix(".check").write_bytes(check.stdout)
    require(check.returncode == 0 and b"s VERIFIED" in check.stdout.splitlines(),
            "DRAT verification failed")
    print(f"Degree {degree} passed. The 30-hole control passed too.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="new directory for clauses and proofs")
    parser.add_argument("--solver", choices=("kissat", "cadical"), default="kissat")
    args = parser.parse_args()

    def run(dest):
        for degree in (8, 7):
            prove(dest, degree, args.solver)

    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=False)
        run(args.keep)
    else:
        with TemporaryDirectory(prefix="twelve-") as tmp:
            run(tmp)
    print("At least 30 of 66 pairs have deficient difference in the abstract graph.")


if __name__ == "__main__":
    main()
