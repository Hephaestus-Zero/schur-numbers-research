"""Small positive and negative controls for the four-mode replay."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "search"))

import check
import supports


WALK = "895095 7 21 28 49 56 154 182 | 14 35 42 63 | 70 77 84 98 105 126 133"
OK = "0 0 3 0 0 544 excluded\n"
OPEN = "0 0 0 1 0 0 open\n"


class Geometry(unittest.TestCase):
    def test_sign_and_midpoint(self):
        self.assertEqual(supports.signed((1, 273)), [1, 273, 545])
        self.assertEqual(supports.fold(-548), 2)
        self.assertEqual(supports.triangles((182,)), {(182, 182, 182)})
        self.assertEqual(supports.triangles((91, 273)), set())
        self.assertIn((91, 182, 273), supports.triangles((91, 182, 273)))
        self.assertNotIn((91, 182, 273), supports.joined())
        self.assertIn((1, 2), supports.singleton())

    def test_switch(self):
        s = (78, 156)
        self.assertEqual(supports.seven_images(),
                         {(s, (182,)), (s, (52, 182, 234)), (s, (130, 182, 234))})
        self.assertTrue(supports.seven_images().issubset(set(supports.palettes("20", s))))
        self.assertFalse(supports.sum_free({156, 312}))

    def test_palette(self):
        with self.assertRaisesRegex(ValueError, "overlapping"):
            supports.line(0, 0, ((182,), (182, 273)))
        with self.assertRaisesRegex(ValueError, "invalid palette"):
            supports.line(0, 0, ((1, 2),))

    def test_core_validation(self):
        with TemporaryDirectory() as d:
            p = Path(d) / "core"
            for data in ["2 1\n", "2 2 1\n", "1 0\n", "1 274\n",
                         "2 1 1\n", "1 1\n1 1\n", "1 2\n1 1\n"]:
                with self.subTest(data=data), self.assertRaises(ValueError):
                    p.write_text(data)
                    list(supports.cores(p))
            p.write_text("1 182\n")
            with self.assertRaisesRegex(ValueError, "wrong central colour"):
                list(supports.inputs("20", p))
            p.write_text("2 1 182\n")
            with self.assertRaisesRegex(ValueError, "isolated"):
                list(supports.inputs("21", p))


class Results(unittest.TestCase):
    def test_stages(self):
        self.assertEqual(check.decode_result(OPEN, 0, 0), 0)
        self.assertEqual(check.decode_result(OK, 0, 0), 3)
        self.assertEqual(check.decode_result("2 4 5 11 0 545 excluded", 2, 4), 5)
        for line in ["0 0 1 0 0 546 excluded", "0 0 6 0 0 544 excluded",
                     "0 0 5 1 0 544 excluded", "0 0 4 0 0 544 excluded",
                     "0 0 3 1 0 545 excluded", "0 0 1 -1 0 544 excluded",
                     "0 0 1 0 0 0 excluded", "0 0 1 0 0 544 open",
                     "0 0 0 0 0 0 excluded", "1 0 3 0 0 540 excluded",
                     "0 1 3 0 0 540 excluded", "", OK + "extra"]:
            with self.subTest(row=line), self.assertRaises(ValueError):
                check.decode_result(line, 0, 0)

    def test_graph_streams(self):
        with TemporaryDirectory() as d, patch.dict(check.COUNTS, {"30": (1, 1)}):
            root = Path(d)
            raw = root / "cases30"
            out = root / "solve30"
            (root / "cores30").write_text("3 78 156 234\n")
            case = supports.line(0, 0, check.SWITCH)
            for inputs, outputs in [(case, ""), (case, OK + OK), ("", OK),
                                    (case + case, OK), (case.replace("78", "79"), OK)]:
                with self.subTest(inputs=inputs, outputs=outputs), self.assertRaises(ValueError):
                    raw.write_text(inputs)
                    out.write_text(outputs)
                    check.check_graphs(root, "30")
            raw.write_text(case)
            out.write_text(OPEN)
            self.assertEqual(check.check_graphs(root, "30")["stages"]["0"], 1)
            (root / "cores30").write_text("2 1 2\n")
            raw.write_text(supports.line(0, 0, ((1, 2), (182,))))
            with self.assertRaisesRegex(ValueError, "unresolved"):
                check.check_graphs(root, "30")
            out.write_text(OK)
            self.assertEqual(check.check_graphs(root, "30")["stages"]["3"], 1)

    def test_walk_row(self):
        self.assertEqual(check.check_walk_row(WALK), (895095, (7, 21, 28, 49, 56, 154, 182)))
        for row in [WALK.replace("7 21", "21"), WALK.replace("7 21", "7 21 22 44"),
                    WALK.replace("14 35", "7 35"), WALK.replace("14 35", "14 14 35"),
                    WALK.replace("14 35", "14 35 40 80"), WALK.replace("14 35", "14 21"),
                    WALK.replace("14 35", "14 35 40 41 81"),
                    WALK.replace("14 35 42 63", "2 4"), WALK.replace("70 77", "14 77"),
                    WALK.replace("133", "274"), WALK.replace("14 35 42 63", ""),
                    WALK.replace("895095", "-1"), WALK.replace("|", "")]:
            with self.subTest(row=row), self.assertRaises(ValueError):
                check.check_walk_row(row)

    def test_walk_log(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            (root / "tens.log").write_text("")
            with self.assertRaisesRegex(ValueError, "ten-set report"):
                check.check_tens(root)
            (root / "tens.log").write_text("checked 906884 covers, 793489 with a red K4, "
                                           "1249 allowing ten, zero allowing eleven, "
                                           "4 needing the walk bound\n")
            (root / "four.txt").write_text(WALK + "\n" + WALK + "\n")
            with self.assertRaisesRegex(ValueError, "duplicate"):
                check.check_tens(root)
            (root / "four.txt").write_text(WALK + "\n")
            with self.assertRaisesRegex(ValueError, "number"):
                check.check_tens(root)


if __name__ == "__main__":
    unittest.main()
