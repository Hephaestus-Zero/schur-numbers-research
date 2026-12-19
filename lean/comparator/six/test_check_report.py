"""Test the comparator gate with Lake v4.37.0's report format."""

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from check_report import ReportError, validate


def string_step(judgement, output=""):
    return {"judgement": judgement, "output": {"str": {"string": output}}}


def process_step(judgement="success"):
    return {"judgement": judgement, "output": {"proc": {"stdout": "", "stderr": ""}}}


def checked_in_config(filename):
    config = json.loads(Path(__file__).with_name(filename).read_text(encoding="utf-8"))
    return {"definition_names": None, **config}


def lake_report(open_proof=False, config=None):
    if config is None:
        config = {
            "challenge_module": "SchurSixChallenge",
            "solution_module": "SchurSixSolution",
            "theorem_names": ["SchurSixClaims.schurNumber_six"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "definition_names": None,
        }
    return {
        "version": "0.1.0",
        "judgement": "failure" if open_proof else "accepted",
        "sandboxed": True,
        "report": {
            "resolve_dependencies": process_step(),
            "build_challenge": process_step(),
            "export_challenge": process_step(),
            "build_solution": process_step(),
            "export_solution": process_step(),
            "compare_statements": string_step("success"),
            "check_axioms": (
                string_step("failure", "Illegal axiom detected: 'sorryAx'")
                if open_proof
                else string_step("success")
            ),
            "kernel_reports": {
                "Lean default": string_step("skipped") if open_proof else process_step()
            },
            "config": config,
        },
    }


class ReportTests(unittest.TestCase):
    def test_acceptance(self):
        report = lake_report()
        self.assertTrue(validate(report, 0))
        self.assertTrue(validate(report, 0, require_closed=True))

    def test_expected_rejection(self):
        self.assertFalse(validate(lake_report(open_proof=True), 1))

    def test_checked_in_configs_match_their_modes(self):
        for filename, closure in (("config.json", False), ("closure.json", True)):
            with self.subTest(filename=filename):
                report = lake_report(config=checked_in_config(filename))
                self.assertTrue(validate(report, 0, closure=closure))
                with self.assertRaisesRegex(ReportError, "theorem_names"):
                    validate(report, 0, closure=not closure)

    def test_closure_rejects_tampered_or_omitted_targets_and_axioms(self):
        for field in ("theorem_names", "permitted_axioms"):
            for replacement in ([], ["Other.entry"]):
                with self.subTest(field=field, replacement=replacement):
                    config = checked_in_config("closure.json")
                    config[field][-1:] = replacement
                    with self.assertRaisesRegex(ReportError, field):
                        validate(lake_report(config=config), 0, closure=True)

    def test_every_strict_target_is_required(self):
        config = checked_in_config("closure.json")
        for index, name in enumerate(config["theorem_names"]):
            with self.subTest(name=name):
                altered = checked_in_config("closure.json")
                del altered["theorem_names"][index]
                with self.assertRaisesRegex(ReportError, "theorem_names"):
                    validate(lake_report(config=altered), 0, closure=True)

    def test_statement_mismatch(self):
        report = lake_report(open_proof=True)
        report["report"]["compare_statements"] = string_step("failure", "Different type")
        report["report"]["check_axioms"] = string_step("skipped")
        with self.assertRaisesRegex(ReportError, "compare_statements"):
            validate(report, 1)

    def test_build_and_export_failures(self):
        for name in (
            "resolve_dependencies",
            "build_challenge",
            "export_challenge",
            "build_solution",
            "export_solution",
        ):
            with self.subTest(name=name):
                report = lake_report(open_proof=True)
                report["report"][name] = process_step("failure")
                with self.assertRaisesRegex(ReportError, name):
                    validate(report, 1)

    def test_unrelated_axiom_failures(self):
        for output in (
            "Illegal axiom detected: 'Other.axiom'",
            "Illegal axiom detected: 'sorryAx'\nIllegal axiom detected: 'Other.axiom'",
            "Const not found in solution: 'sorryAx'",
        ):
            with self.subTest(output=output):
                report = lake_report(open_proof=True)
                report["report"]["check_axioms"] = string_step("failure", output)
                with self.assertRaisesRegex(ReportError, "check_axioms"):
                    validate(report, 1)

    def test_kernel_failure_and_missing_report(self):
        report = lake_report(open_proof=True)
        report["report"]["kernel_reports"]["Lean default"] = process_step("failure")
        with self.assertRaisesRegex(ReportError, "Lean default"):
            validate(report, 1)
        report["report"]["kernel_reports"] = {}
        with self.assertRaisesRegex(ReportError, "kernel reports"):
            validate(report, 1)

    def test_exit_code_mismatch_and_start_failure(self):
        with self.assertRaisesRegex(ReportError, "disagrees"):
            validate(lake_report(open_proof=True), 0)
        with self.assertRaisesRegex(ReportError, "disagrees"):
            validate(lake_report(), 1)
        with self.assertRaisesRegex(ReportError, "exit code 2"):
            validate(lake_report(), 2)

    def test_report_version_and_sandbox(self):
        for key, value in (("version", "0.2.0"), ("sandboxed", False), ("sandboxed", 1)):
            with self.subTest(key=key, value=value):
                report = lake_report()
                report[key] = value
                with self.assertRaisesRegex(ReportError, "sandboxed Lake report"):
                    validate(report, 0)

    def test_wrong_config(self):
        for key, value in (
            ("challenge_module", "OtherChallenge"),
            ("solution_module", "OtherSolution"),
            ("theorem_names", ["SchurSixClaims.schurNumber_six", "Other.theorem"]),
            ("permitted_axioms", ["propext", "Quot.sound", "sorryAx"]),
            ("permitted_axioms", ["propext", "Quot.sound", "Classical.choice", "propext"]),
            ("definition_names", ["SchurSixClaims.schurNumber"]),
        ):
            with self.subTest(key=key, value=value):
                report = lake_report(open_proof=True)
                report["report"]["config"][key] = value
                with self.assertRaisesRegex(ReportError, "comparator config"):
                    validate(report, 1)

    def test_malformed_process_output(self):
        report = lake_report()
        report["report"]["export_solution"]["output"]["proc"]["stderr"] = None
        with self.assertRaisesRegex(ReportError, "export_solution"):
            validate(report, 0)


class CliTests(unittest.TestCase):
    def run_gate(self, content, exit_code, *args):
        with tempfile.TemporaryDirectory() as directory:
            report_file = Path(directory) / "report.json"
            report_file.write_text(content, encoding="utf-8")
            summary = Path(directory) / "summary.md"
            result = subprocess.run(
                [
                    sys.executable,
                    str(Path(__file__).with_name("check_report.py")),
                    str(report_file),
                    str(exit_code),
                    *args,
                ],
                env={**os.environ, "GITHUB_STEP_SUMMARY": str(summary)},
                capture_output=True,
                text=True,
                check=False,
            )
            return result, summary.read_text(encoding="utf-8") if summary.exists() else ""

    def test_acceptance_reports_success(self):
        result, summary = self.run_gate(json.dumps(lake_report()), 0, "--require-closed")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Lake comparator accepted SchurSixClaims.schurNumber_six.", result.stdout)
        self.assertEqual(summary, "")

    def test_closure_mode_requires_acceptance(self):
        config = checked_in_config("closure.json")
        accepted = lake_report(config=config)
        result, summary = self.run_gate(json.dumps(accepted), 0, "--closure")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Lake comparator accepted all 10 S(6) closure targets.", result.stdout)
        self.assertEqual(summary, "")

        rejected = lake_report(open_proof=True, config=config)
        result, summary = self.run_gate(json.dumps(rejected), 1, "--closure")
        self.assertEqual(result.returncode, 1)
        self.assertIn("A closure target depends on sorryAx.", result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertEqual(summary, "")

    def test_expected_rejection_warns_and_summarizes(self):
        result, summary = self.run_gate(json.dumps(lake_report(open_proof=True)), 1)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("::warning::S(6) = 545 is open in this development.", result.stdout)
        self.assertIn("The kernel check was skipped.", summary)
        self.assertNotIn("accepted", result.stdout)

    def test_strict_mode_rejects_open_proof(self):
        result, summary = self.run_gate(
            json.dumps(lake_report(open_proof=True)), 1, "--require-closed"
        )
        self.assertEqual(result.returncode, 1)
        self.assertIn("S(6) = 545 is open in this development.", result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertEqual(summary, "")

    def test_malformed_and_truncated_json(self):
        for content in (
            "",
            json.dumps(lake_report())[:-1],
            json.dumps(lake_report()) + "\n{}",
            '{"sandboxed": false, ' + json.dumps(lake_report())[1:],
            '{"version": "0.1.0"}',
            "null",
        ):
            with self.subTest(content=content[:32]):
                result, summary = self.run_gate(content, 0)
                self.assertEqual(result.returncode, 1)
                self.assertIn("S(6) comparator gate failed", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertEqual(summary, "")


if __name__ == "__main__":
    unittest.main()
