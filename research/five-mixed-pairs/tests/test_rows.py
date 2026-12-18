"""Small independent cross-checks of the row calculation."""
import ast
from itertools import combinations
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_rows as r


def subsets(a):
    for n in range(len(a) + 1):
        yield from combinations(a, n)


def brute(n, bits):
    def clique(vertices):
        return all(bits >> ((a - b) % n) & 1 for a, b in combinations(vertices, 2))

    return max(len(v) for v in subsets(range(n)) if clique(v))


def brute_extensions(core, reserved, spacing):
    free = [x for x in range(spacing, 274, spacing) if x not in reserved]
    valid = []
    initial = r.signed(core)
    for extras in subsets(free):
        bag = initial | r.signed(extras)
        if all(a in initial and b in initial and (a - b) % r.M in initial
               for a in bag for b in bag if (a - b) % r.M in bag):
            valid.append(bag)
    return {sum(1 << (x // spacing) for x in bag)
            for bag in valid if not any(bag < other for other in valid)}


class Checks(unittest.TestCase):
    def test_previous_supports(self):
        s = (ROOT / "lean/Conditional/Outside18.lean").read_text()
        raw = s.split("def listed : List (List Nat) := ", 1)[1].split("\n\n", 1)[0]
        self.assertEqual(tuple(map(tuple, ast.literal_eval(raw))), r.SUPPORTS)
        self.assertEqual(len(list(r.holes())), 24)
        self.assertEqual(len(list(r.partitions(r.SUPPORTS[0]))), 15)

    def test_multipliers(self):
        cases = list(r.placements())
        self.assertEqual(len(cases), 4496)
        self.assertEqual(sum(r.survives(z[-1], r.SHORT) for z in cases), 351)
        self.assertEqual(sum(r.survives(z[-1], r.SIX) for z in cases), 162)
        self.assertEqual([r.survives(z[-1], r.SIX) for z in cases],
                         [r.survives(z[-1], r.UNITS) for z in cases])

    def test_small_cliques(self):
        for n in range(2, 11):
            for labels in subsets(range(1, n // 2 + 1)):
                steps = {y for x in labels for y in (x, n - x)}
                bits = sum(1 << x for x in steps)
                self.assertEqual(r.row_clique(n, bits), brute(n, bits))

    def test_extensions(self):
        for spacing in (26, 39, 42, 78, 91, 182):
            reserved = frozenset({182})
            for core in (reserved, frozenset()):
                if 182 % spacing:
                    continue
                self.assertEqual(set(r.extensions(core, reserved, spacing)),
                                 brute_extensions(core, reserved, spacing))
        # Also test real 42-point rows including the midpoint.
        tested = 0
        for _, _, _, cs in r.placements():
            if not r.survives(cs, r.SIX):
                continue
            reserved = frozenset().union(*cs)
            if any(x % 13 for x in reserved) or len(reserved) < 9:
                continue
            for f in set(cs):
                self.assertEqual(set(r.extensions(f, reserved, 13)),
                                 brute_extensions(f, reserved, 13))
            tested += 1
            if tested == 2:
                break
        self.assertEqual(tested, 2)

    def test_small_profile(self):
        q, plain = frozenset({182}), frozenset()
        cover, mono, order, bip = r.profile(q)
        self.assertEqual((len(cover), mono, order, bip), (1, 3, 3, True))
        self.assertEqual(r.capacities((plain,) * 5, False), 326)


if __name__ == "__main__":
    unittest.main()
