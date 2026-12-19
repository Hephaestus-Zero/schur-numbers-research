"""Generate the 60-edit proof trees for the 23 public pinned patterns.

Only positive certificates are used. Lean checks every split, label and
disjoint support, including the boundary of each separately checked subtree.
"""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SOURCE = HERE / "three_source.py"
OUT = ROOT / "lean/ClassicalSchur"
N = 546
TARGET = 60
HUES = range(6)
BUDGET = 40000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def linked(x, y):
    return (x + y, abs(x - y))


def mask(u, v):
    return (1 << u) | (1 << v)


def packing(edges):
    """Pick disjoint supports. Any matching of sufficient size is enough."""
    taken = {a for a, b in edges if a == b}
    answer = [(x, x) for x in sorted(taken)]
    neighbours = {}
    for u, v in sorted(edges):
        if u not in taken and v not in taken:
            neighbours.setdefault(u, set()).add(v)
            neighbours.setdefault(v, set()).add(u)

    def match(nb, limit):
        out = []
        while nb and len(out) < limit:
            u = min(nb, key=lambda x: (len(nb[x]), x))
            if not nb[u]:
                del nb[u]
                continue
            if len(nb[u]) > 1:
                # If u has any neighbour, some maximum matching covers u.
                # Try each partner, starting with the least flexible ones.
                best = []
                for v in sorted(nb[u], key=lambda x: (len(nb[x]), x)):
                    other = {i: vs - {u, v} for i, vs in nb.items() if i != u and i != v}
                    more = [tuple(sorted((u, v)))] + match(other, limit - len(out) - 1)
                    if len(more) > len(best):
                        best = more
                    if len(best) >= min(len(nb) // 2, limit - len(out)):
                        break
                return out + best
            v = next(iter(nb[u]))
            out.append(tuple(sorted((u, v))))
            for x in (u, v):
                for y in nb.pop(x):
                    if y in nb:
                        nb[y].discard(x)
        return out

    if len(answer) < TARGET:
        answer.extend(match(neighbours, TARGET - len(answer)))
    return answer[:TARGET]




def moves(split):
    u, v, _, hue = split
    return ((x, c) for x in ((u,) if u == v else (u, v)) for c in HUES if c != hue)


class Leaf:
    """One completed matching. Its supports may move up a tree when shared."""

    def __init__(self, available, selection):
        self.available = available
        self.chosen = set(selection)
        self.used = sum(self.chosen)
        require(len(self.chosen) >= TARGET, "incomplete leaf")

    def insert(self, support):
        """Propose an exchange that keeps every previously reserved support."""
        if support in self.chosen:
            return (), (), self.used
        removed = [e for e in self.chosen if support & e]
        used = (self.used ^ sum(removed)) | support
        if len(self.chosen) + 1 - len(removed) >= TARGET:
            return removed, (support,), used
        for extra in self.available:
            if not extra & used:
                return removed, (support, extra), used | extra
        return None

    def apply(self, removed, added, used):
        self.chosen.difference_update(removed)
        self.chosen.update(added)
        self.used = used


class Node:
    def __init__(self, available, selected, split=None, children=()):
        self.available = available
        self.split = split
        self.children = children
        if split:
            self.leaves = [leaf for child in children for leaf in child.leaves]
        else:
            self.leaves = [Leaf(available, selected)]

    def reserve(self, busy, left):
        if not self.split:
            return sorted(e for e in self.leaves[0].chosen if not e & busy)[:left]
        # A shared charge can precede the split only if every child can still
        # supply all remaining charges. Try the most common supports first.
        freq = Counter(e for leaf in self.leaves for e in leaf.chosen)
        chosen = []
        for support in sorted(self.available, key=lambda e: (-freq[e], e)):
            if support & busy:
                continue
            plans = []
            for leaf in self.leaves:
                plan = leaf.insert(support)
                if plan is None:
                    break
                plans.append(plan)
            else:
                for leaf, plan in zip(self.leaves, plans):
                    leaf.apply(*plan)
                chosen.append(support)
                busy |= support
                if len(chosen) == left:
                    break
        return chosen


def search(pins, terminal):
    @cache
    def ordinary(t, hue):
        """All fixed supports forced by one known placement at t."""
        sites = [i for i in range(1, N) if pins[i] == hue]
        single = {(u, u) for u in sites if 2 * u == t or 2 * t == u}
        pairs = {(u, v) for u in sites for v in (t - u, t + u)
                 if u < v < N and pins[v] == hue}
        return tuple(sorted(single | pairs))

    @cache
    def local(hue, arrivals, departures):
        # The old colours partition the sites, so match each colour separately.
        witness = {}
        for t in arrivals:
            for u, v in ordinary(t, hue):
                witness[u, v] = (t, 0)
        for t, s in combinations(arrivals, 2):
            for u in linked(t, s):
                if 0 < u < N and pins[u] == hue:
                    witness[u, u] = (t, s)
        for u in departures:
            witness[u, u] = (u, -1)
        return witness, packing(witness)

    def grow(known, lost, history, possible):
        groups = [local(c, known[c], lost[c]) for c in HUES]
        sizes = [len(pairs) for _, pairs in groups]
        total = sum(sizes)
        available = {mask(u, v): (u, v, t, s) for group, _ in groups
                     for (u, v), (t, s) in group.items()}
        if total >= TARGET:
            return Node(available, [mask(u, v) for _, pairs in groups for u, v in pairs])
        require(len(history) < 16, "history no longer fits in four bits")

        def score(split):
            # Estimate the cost of covering *all* children. After the first
            # few levels give priority to splits away from the terminal.
            cost = 0
            for x, c in moves(split):
                old = pins[x]
                bonus = 0
                # For the lone terminal, a new departure belongs to a
                # complementary pair that already counts one change.
                if old != terminal or len(known[terminal]) > 1:
                    after = local(old, known[old], tuple(sorted(lost[old] + (x,))))
                    bonus = len(after[1]) - sizes[old]
                extra = local(c, tuple(sorted(known[c] + (x,))), lost[c])
                deficit = TARGET - total - bonus - len(extra[1]) + sizes[c]
                if deficit > 0:
                    cost += 1 << deficit
            return cost * (67 if split[2] != N and len(history) > 4 else 100)

        best = None
        for option in possible:
            u, v, _, _ = option
            if u in history or v in history:
                continue
            cost = score(option)
            if best is None or cost < best:
                best, split = cost, option
                if cost == 0:
                    break
        require(best is not None, f"no remaining split at {history}")
        children = []
        for x, c in moves(split):
            new, gone = known.copy(), lost.copy()
            new[c] = tuple(sorted(new[c] + (x,)))
            gone[pins[x]] = tuple(sorted(gone[pins[x]] + (x,)))
            added = tuple((u, v, x, c) for u, v in ordinary(x, c))
            children.append(grow(new, gone, (x,) + history, possible + added))
        return Node(available, None, split, children)

    known = [()] * 6
    known[terminal] = (N,)
    initial = tuple((u, v, N, terminal) for u, v in ordinary(N, terminal))
    tree = grow(known, [()] * 6, (N,), initial)
    local.cache_clear()
    ordinary.cache_clear()
    return tree

def chain(charges, history, rest=".done"):
    z = 0
    for u, v, x, y in reversed(charges):
        i = history.index(x)
        j = 0 if y == -1 else (N + history.index(y) if y else v)
        if i >= 16 or not (1 <= u < 1024 and 0 <= j < 1024):
            raise ValueError("out-of-range packing field")
        z = (z << 24) | u | (j << 10) | (i << 20)
    return f"(rechain {len(charges)} 0x{z:x} {rest})"


def certificate(row, hue, tree):
    pieces = []

    def save(expr, state, name=None):
        history, busy, left = state
        if name is None:
            name = f"part{hue}_{len(pieces)}"
        context = "[" + ", ".join(f"({x}, {c})" for x, c in history) + "]"
        pieces.append(f"private def {name} : Repack :=\n"
                      f"  certify (pack cores[{row - 1}]!) {context} 0x{busy:x} {left}\n"
                      f"    {expr}\n    (by decide +kernel)")
        return name

    def render(node, history, busy, left):
        sites = [x for x, _ in history]
        selected = node.reserve(busy, left)
        charges = [node.available[e] for e in selected]
        left -= len(selected)
        busy |= sum(selected)
        if not left:
            rest = raw = ".done"
        else:
            require(node.split, "insufficient leaf")
            u, v, t, old = node.split
            children = iter(node.children)
            short, full, states = [], [], []
            for x in ((u,) if u == v else (u, v)):
                for c in HUES:
                    state = ([(x, c)] + history, busy, left)
                    states.append(state)
                    a, b = (".done", ".done") if c == old else render(next(children), *state)
                    short.append(a)
                    full.append(b)

            def branch(xs):
                head = f"rsingle {u}" if u == v else f".split {u} {v}"
                groups = " ".join("(rsix " + " ".join(xs[i:i + 6]) + ")"
                                  for i in range(0, len(xs), 6))
                return f"({head} {sites.index(t)} {groups})"

            # Check large subtrees separately. The kernel validates the
            # precise state again when the enclosing tree uses a cut.
            while sum(map(len, short)) > BUDGET:
                pos = max(range(len(short)), key=lambda i: len(short[i]))
                short[pos] = save(short[pos], states[pos])
            rest, raw = branch(short), branch(full)

        if charges:
            return chain(charges, sites, rest), chain(charges, sites, raw)
        return rest, raw

    root = ([(N, hue)], 0, TARGET)
    term, raw = render(tree, *root)
    save(term, root, f"cert{hue}")
    return pieces, raw


HEADER = """-- Generated by research/edit-bound-545/emit.py
import ClassicalSchur.LockedEdit545

namespace ClassicalSchur.Locked545

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000"""


def generate(args):
    patterns = runpy.run_path(str(SOURCE))["patterns"]()
    pins = [bytes([6]) + word for _, word, _ in patterns]
    require(len(pins) == 23 and all(len(p) == N for p in pins), "unexpected pattern set")
    if not args.check:
        args.out_dir.mkdir(parents=True, exist_ok=True)
    if args.raw_dir:
        args.raw_dir.mkdir(parents=True, exist_ok=True)
    for row in args.rows or range(1, len(pins) + 1):
        index = row - 1
        defs = [HEADER]
        for c in HUES:
            pieces, raw = certificate(row, c, search(pins[index], c))
            defs.extend(pieces)
            if args.raw_dir:
                (args.raw_dir / f"{row}-{c}.txt").write_bytes((raw + "\n").encode("ascii"))
        defs.append(f"""theorem pass{index} : ∃ g, pass (cores[{index}]!) g = true := by
  refine ⟨rsix cert0 cert1 cert2 cert3 cert4 cert5, ?_⟩
  decide +kernel

end ClassicalSchur.Locked545
""")
        path = args.out_dir / f"LockedCert545_{index:02d}.lean"
        source = "\n\n".join(defs)
        if args.check:
            require(path.read_bytes() == source.encode("utf-8"), f"stale certificate {path}")
        else:
            path.write_bytes(source.encode("utf-8"))
        print(f"row {row:2d}  {len(defs) - 2:4d} proofs  {len(source):8d} characters", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, nargs="+", choices=range(1, 24))
    parser.add_argument("--out-dir", type=Path, default=OUT)
    parser.add_argument("--raw-dir", type=Path, help="also write the uncut trees for replay")
    parser.add_argument("--check", action="store_true", help="compare Lean files without writing")
    generate(parser.parse_args())
