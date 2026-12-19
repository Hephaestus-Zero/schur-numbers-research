"""Run the small controls for the sharper intersection and extension tests."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import subprocess
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
SPEC = spec_from_file_location("sign_threshold", ROOT / "threshold/check.py")
scan = module_from_spec(SPEC)
SPEC.loader.exec_module(scan)


def example():
    lines = ["first orbits 2805", *(f"sets {n} {k}" for n, k in scan.SETS.items()),
             "shard 0 of 2 target 70"]
    values = dict.fromkeys(scan.KEYS, 0)
    values.update(first=1403, pairs=7, room=6, peaks=5, extensions=4,
                  sizes=3, partial=2, listed=1, small=1, expanded=1)
    return "\n".join(lines + [f"{k} {v}" for k, v in values.items()]) + "\n"


class Controls(unittest.TestCase):
    def test_threshold_69(self):
        row = json.loads((ROOT / "threshold/expected-69.json").read_text())
        self.assertEqual(set(scan.KEYS), set(row))
        data = "\n".join(["first orbits 5768", *(f"sets {n} {k}" for n, k in scan.SETS.items()),
                          "shard 0 of 1 target 69", *(f"{k} {row[k]}" for k in scan.KEYS)])
        self.assertEqual(scan.parse_summary(data, 69, 0, 1), row)
        self.assertEqual(row["listed"] + row["small"], 1104415)
        with self.assertRaises(ValueError):
            scan.parse_summary(data.replace("unresolved 0", "unresolved 1"), 69, 0, 1)
        with self.assertRaises(ValueError):
            scan.parse_summary(data.replace("first 5768", "first 5767"), 69, 0, 1)

    def test_reports(self):
        data = example()
        self.assertEqual(scan.parse_summary(data, 70, 0, 2)["first"], 1403)
        for attack in (data.replace("0 of 2", "1 of 2"), data.replace("target 70", "target 69"),
                       data.replace("first 1403", "first 1402"), data.replace("small 1", "small 0"),
                       data.replace("unresolved 0", "unresolved 1"), data + "unresolved 0\n",
                       data.replace("depth 0", "depth -1"), data.replace("expanded 1", "expanded 2"),
                       data.replace("sets 20 6542961", "sets 20 6542960"), data[:-4]):
            with self.assertRaises(ValueError):
                scan.parse_summary(attack, 70, 0, 2)

    def test_unsigned_catalogue(self):
        with self.assertRaisesRegex(ValueError, "incomplete"):
            with TemporaryDirectory() as tmp:
                p = Path(tmp) / "input"
                p.write_text("1 1\n")
                scan.check_order(p)
        with self.assertRaisesRegex(ValueError, "invalid row count"):
            scan.check_complements([])

    def test_large_patterns(self):
        bounds = []
        for m, s, _ in scan.PATTERNS:
            n = len(scan.lifts(m, s))
            if n >= 58:
                bounds.append((n, scan.outside_bound(m, s), 40*(98-n)))
        self.assertEqual(bounds, [(65, 1240, 1320), (63, 1336, 1400)])

    def test_exact_controls(self):
        with TemporaryDirectory() as tmp:
            exe = scan.compile_program(ROOT / "tests/threshold_controls.cpp", Path(tmp))
            subprocess.run([str(exe)], check=True)
            check = scan.compile_program(ROOT / "threshold/check.cpp", Path(tmp))
            for args in (["70", "2", "2"], ["68", "0", "2"], ["70", "0", "1"]):
                res = subprocess.run([str(check), *args], cwd=tmp, input=b"", capture_output=True)
                self.assertNotEqual(res.returncode, 0)
                self.assertNotIn(b"unresolved 0", res.stdout)


if __name__ == "__main__":
    unittest.main()
