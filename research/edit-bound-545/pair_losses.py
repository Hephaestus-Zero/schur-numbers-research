"""Rebuild the two-colour certificates for three source colours losing five pins.

Run from any directory. With --write, emit the Lean data. By default, compare
against the checked-in file. The search hints are only branch choices. Lean
checks the pin digits, arithmetic, disjointness, and both children of each cut.
"""

from argparse import ArgumentParser
from collections import Counter, deque
from functools import cache
from itertools import combinations
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
TARGET = HERE.parents[1] / "lean/ClassicalSchur/PairCert545.lean"
PUBLIC = run_path(str(HERE / "three_source.py"))
Q = 5
SITES = range(1, 547)


def records(rows):
    """Pack three ten-bit fields per record, first instruction at the low end."""
    return sum((x + (y << 10) + (z << 20)) << (30 * i)
               for i, (x, y, z) in enumerate(rows))


def propagate(sites, start):
    """On contradiction, retain just the two derivations for the disputed site."""
    agenda = deque((x, c, None) for x, c in start)
    known, reasons = {}, {}
    while agenda:
        x, colour, reason = agenda.popleft()
        if x in known:
            if known[x] == colour:
                continue
            used, steps = set(), []

            def include(z):
                if z not in used:
                    used.add(z)
                    if reasons[z] is not None:
                        u, v = reasons[z]
                        include(u)
                        include(v)
                        steps.append((z, u, v))

            include(x)
            u, v = reason
            include(u)
            include(v)
            steps.append((x, u, v))
            return used, f"(.leaf {len(steps)} {hex(records(steps))})"

        for y, other in known.items():
            if colour == other:
                for z in (x + y, abs(x - y)):
                    if z in sites:
                        agenda.append((z, 1 - colour, (x, y)))
        known[x], reasons[x] = colour, reason
        if 2 * x in sites:
            agenda.append((2 * x, 1 - colour, (x, x)))
        if x % 2 == 0 and x // 2 in sites:
            agenda.append((x // 2, 1 - colour, (x, x)))
    return known, None


def two_colour_trace(sites):
    """Prefer a single fork. Fall back to branching on high-degree sites."""
    degree = Counter()
    for x in sites:
        for y in sites:
            if x + y in sites:
                degree.update((x, y, x + y))
    order = sorted(degree, key=lambda x: (-degree[x], x))
    root = [(546, 0)]

    def fork(x, left, right):
        return left[0] | right[0] | {x}, f"(.fork {x} {left[1]} {right[1]})"

    def search(start):
        known, proof = propagate(sites, start)
        if proof:
            return known, proof
        x = next((x for x in order if x not in known), None)
        if x is None:
            raise ValueError(f"branch has a two-colouring on {len(sites)} sites")
        return fork(x, search(start + [(x, 0)]), search(start + [(x, 1)]))

    used, proof = propagate(sites, root)
    if proof is not None:
        return used | {546}, proof
    used, proof = search(root)
    for x in order:
        if x == 546:
            continue
        left = propagate(sites, root + [(x, 0)])
        if left[1] is None:
            continue
        right = propagate(sites, root + [(x, 1)])
        if right[1] is None:
            continue
        small, term = fork(x, left, right)
        if (len(small), len(term)) < (len(used), len(proof)):
            used, proof = small, term
    return used | {546}, proof


def matching(edges, count):
    """Select supports with no common pin, possibly at different target sites."""
    if count == 0:
        return []
    for i, (x, u, v) in enumerate(edges):
        if len(edges) - i < count:
            break
        rest = [e for e in edges[i + 1:] if u not in e[1:] and v not in e[1:]]
        tail = matching(rest, count - 1)
        if tail is not None:
            return [(u, v, x)] + tail
    return None


def certificate(pair, families, cuts):
    outside = tuple(d for d in range(6) if d not in pair)
    # Sites where an outside colour lacks any support are never needed.
    candidates = [x for x in SITES if all(families[x, d] for d in outside)]

    @cache
    def charge(x, d, positive):
        if len(families[x, d]) >= Q:
            return records((e[0], e[-1], x) for e in families[x, d][:Q])
        edges = [(z, e[0], e[-1]) for z in (*positive, x) for e in families[z, d]]
        edges.sort(key=lambda e: e[1] != e[2])
        pack = matching(edges, Q)
        return None if pack is None else records(pack)

    def guard(x, yes, no):
        bits = 0
        for d in outside:
            if x not in no[d]:
                payment = charge(x, d, yes[d])
                if payment is None:
                    return None
                bits += payment << (30 * Q * d)
        return bits

    def add(marks, x, d):
        return {**marks, d: (*marks[d], x)}

    def solve(node, yes, no):
        if type(node) is int and node == 0:
            sites = {x for x in candidates if guard(x, yes, no) is not None}
            if 546 not in sites:
                raise ValueError("missing endpoint")
            return two_colour_trace(sites)
        if not isinstance(node, list) or len(node) != 4:
            raise ValueError("expected zero or [site, colour, yes, no]")
        x, d, left, right = node
        if type(x) is not int or type(d) is not int or d not in outside or x not in SITES:
            raise ValueError("invalid cut")
        a = solve(left, add(yes, x, d), no)
        b = solve(right, yes, add(no, x, d))
        return a[0] | b[0], (x, d, a, b)

    def emit(tree, forced, yes, no):
        # Share a guard above a cut as soon as all four exclusions are available.
        used, branch = tree
        guards = {}
        for x in sorted(used - forced):
            bits = guard(x, yes, no)
            if bits is not None:
                guards[x] = bits
        forced = forced | guards.keys()
        if isinstance(branch, str):
            if not used <= forced:
                raise ValueError("unguarded trace")
            term = f"(.done {branch})"
        else:
            x, d, left, right = branch
            a = emit(left, forced, add(yes, x, d), no)
            b = emit(right, forced, yes, add(no, x, d))
            term = f"(.cut {x} {d}\n      {a}\n      {b})"
        prefix = "".join(f"(.force {x} {hex(v)}\n      " for x, v in guards.items())
        return prefix + term + ")" * len(guards)

    empty = {d: () for d in outside}
    return emit(solve(cuts, empty, empty), set(), empty, empty)


def unique_cuts(entries):
    cuts = dict(entries)
    if len(cuts) != len(entries):
        raise ValueError("duplicate pair in cut hints")
    return cuts


def generate():
    hints = json.loads((HERE / "pair_cuts.json").read_text(), object_pairs_hook=unique_cuts)
    sections = ["""-- Generated by research/edit-bound-545/pair_losses.py
import ClassicalSchur.PairLosses545

namespace ClassicalSchur.Locked545

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
"""]
    covered = []
    for index, core, word in PUBLIC["patterns"]():
        families = PUBLIC["supports"](core)
        for x in range(1, 546):
            if families[x, word[x]]:
                raise ValueError(f"pattern {index} blocks its positive control at {x}")
        row = []
        for a, b in combinations(range(6), 2):
            key = f"{index:02}-{a}{b}"
            try:
                proof = certificate((a, b), families, hints.pop(key, 0))
            except ValueError as error:
                raise ValueError(f"{key}: {error}") from error
            row.append(f"({a}, {b}, {proof})")
        entries = ",\n   ".join(row)
        sections.append(f"""private def row{index} : List (ℕ × ℕ × PairCase) :=
  [{entries}]

private theorem checked{index} : PairLossRow (cores[{index-1}]!) {Q} := by
  apply checkPairRow_sound (row := row{index})
  decide +kernel
""")
        covered.append(index)
    if covered != list(range(1, 24)) or hints:
        raise ValueError("unexpected patterns or unused cuts")
    cases = "\n".join(f"  · exact checked{i}" for i in covered)
    sections.append(f"""theorem all_pair_rows_five {{K : List ℕ}} (hk : K ∈ cores) : PairLossRow K {Q} := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have h : i < 23 := hi
  interval_cases i
{cases}

end ClassicalSchur.Locked545
""")
    return "\n".join(sections)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="replace the generated Lean data")
    args = parser.parse_args()
    source = generate()
    if args.write:
        TARGET.write_bytes(source.encode())
    if TARGET.read_bytes() != source.encode():
        raise SystemExit("pair certificates have changed, regenerate with --write")
    print(f"23 patterns, 345 pairs, {source.count('(.cut ')} outside-colour cuts")


if __name__ == "__main__":
    main()
