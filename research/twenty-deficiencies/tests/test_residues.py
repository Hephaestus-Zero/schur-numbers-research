"""Small independent checks. Run with python3 tests/test_residues.py."""

from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "residues"
sys.path.insert(0, str(SOURCE))
import catalogue as lib

spec = spec_from_file_location("residue_driver", SOURCE / "check.py")
driver = module_from_spec(spec)
spec.loader.exec_module(driver)

ROW = "23 2 3 7 11 15 19 23 27 31 35 39 43 47 51 55 59 63 67 71 75 79 83 87"


class Counting(unittest.TestCase):
    def test_fixed_points(self):
        for d in (0, 1, 18, 19, 20, 90):
            labels = set(range(1, 91-d))
            paired = labels | {182-x for x in labels}
            self.assertEqual(len(paired), 2*(90-d))
            for central in (set(), {91}):
                holes = set(range(182)) - paired - central
                self.assertEqual(d, (len(holes)-1)//2)
                self.assertEqual(len(paired) >= 142, d <= 19)
        self.assertEqual((39-1)//2, 19)
        self.assertEqual((40-1)//2, 19)
        self.assertEqual((41-1)//2, 20)

    def test_large_branch(self):
        rows, least, report = lib.check_sizes()
        self.assertEqual((rows, least), (100, 4))
        # Directly check the product minimum without its algebraic shortcut.
        for z, upper, lower in report:
            pairs = [x*y for x in range(45) for y in range(45) if x+y+z >= 142]
            self.assertEqual(lower, min(pairs))
            self.assertLess(upper, min(pairs))

    def test_profiles(self):
        # Reverse the search. For each small list of shifts mark all
        # displacements at which the list covers the two-set complement.
        for m, pattern, target in lib.PATTERNS:
            z = lib.lifts(m, pattern)
            self.assertTrue(all((x+y) % 182 not in z for x in z for y in z))
            self.assertGreaterEqual(lib.least_overlap(lib.mask(z)), 4)
            groups = [sum(1 << ((x+t) % m) for x in pattern) for t in range(m)]
            best = [100]*m
            for length in (3, 2, 1, 0):
                for indices in combinations(range(1, m), length):
                    bits = groups[0]
                    for j in indices:
                        bits |= groups[j]
                    for j, g in enumerate(groups):
                        if bits | g == (1 << m)-1:
                            best[j] = length
            self.assertEqual(4*sum(best[s % m] for s in range(1, 182)), target)

    def test_row_integrity(self):
        word, sites = lib.parse_row(ROW)
        self.assertEqual(word.bit_count(), 46)
        self.assertNotIn(91, sites)
        for bad in (ROW.replace("23 ", "22 ", 1), ROW.replace(" 7 ", " 3 "),
                    ROW.replace(" 7 ", " 4 "), ROW.replace(" 87", " 91"),
                    ROW.replace("23 ", "22 ", 1).removesuffix(" 87")):
            with self.assertRaises(ValueError):
                lib.parse_row(bad)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            lib.verify([ROW, ROW])
        with self.assertRaisesRegex(ValueError, "count"):
            lib.verify([ROW])

    def test_missing_catalogue(self):
        with TemporaryDirectory() as tmp:
            x = Path(tmp) / "first"
            y = Path(tmp) / "second"
            x.write_text(ROW + "\n")
            y.write_text("")
            with self.assertRaisesRegex(ValueError, "differ"):
                driver.compare(x, y)
            with self.assertRaisesRegex(ValueError, "digest"):
                driver.compare(x)

    def test_small_exhaustive(self):
        with TemporaryDirectory() as tmp:
            build = driver.executable(HERE / "residue_controls.cpp", Path(tmp))
            subprocess.run([str(build)], check=True)


if __name__ == "__main__":
    unittest.main()
