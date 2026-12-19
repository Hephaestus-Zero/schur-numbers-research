"""Gate the S(6) Lake comparator report from Lean v4.37.0."""

import argparse
import json
import os
import sys
from pathlib import Path


THEOREM = "SchurSixClaims.schurNumber_six"
CLOSURE_THEOREMS = (
    "SchurSixClaims.ObstructionClosure546.unique_row",
    "SchurSixClaims.BlueprintS6.exists_schurColoring545",
    "SchurSixClaims.BlueprintS6.five_le_mixedLabels_of_noFive",
    "SchurSixClaims.schurNumber_six_lower",
    "SchurSixClaims.noFive_iff_schurNumber_le",
    "SchurSixClaims.schurNumber_six_of_seven_rows",
    "SchurSixClaims.schurNumber_six_of_rows_noFive",
    "SchurSixClaims.schurNumber_six_of_five_rows",
    "SchurSixClaims.schurNumber_six_of_two_rows",
    "SchurSixClaims.schurNumber_six_of_bounds",
    "SchurSixClaims.schurNumber_six_of_rows",
    "SchurSixClaims.schurNumber_six_of_obligations",
)
PERMITTED_AXIOMS = ("propext", "Quot.sound", "Classical.choice")
BUILD_AND_EXPORT_STEPS = (
    "resolve_dependencies",
    "build_challenge",
    "export_challenge",
    "build_solution",
    "export_solution",
)
SORRY_ERROR = "Illegal axiom detected: 'sorryAx'"
OPEN_MESSAGE = (
    "S(6) = 545 is open in this development. Lake comparator matched the challenge statement and rejected "
    "the proof because it depends on sorryAx. The kernel check was skipped."
)


class ReportError(ValueError):
    """The report differs from the expected comparator outcomes."""


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ReportError("JSON contains a duplicate key")
        obj[key] = value
    return obj


def expect_fields(obj, name, required, optional=()):
    fields = set(required)
    if not isinstance(obj, dict) or not fields <= obj.keys() <= fields.union(optional):
        raise ReportError(f"unexpected fields in {name}")


def expect_step(step, name, judgement, message=None):
    expect_fields(step, name, ("judgement", "output"))
    if step["judgement"] != judgement:
        raise ReportError(f"expected {name} to report {judgement}")

    output = step["output"]
    if message is not None:
        if output != {"str": {"string": message}}:
            raise ReportError(f"unexpected {name} output")
        return

    expect_fields(output, f"{name} output", ("proc",))
    proc = output["proc"]
    expect_fields(proc, f"{name} process output", ("stdout", "stderr"))
    if not all(isinstance(value, str) for value in proc.values()):
        raise ReportError(f"invalid {name} process output")


def validate_config(config, *, closure=False):
    expected = {
        "challenge_module": "SchurSixChallenge",
        "solution_module": "SchurSixSolution",
        "theorem_names": list(CLOSURE_THEOREMS) if closure else [THEOREM],
    }
    expect_fields(
        config,
        "comparator config",
        (*expected, "definition_names", "permitted_axioms"),
        ("enable_nanoda", "external_kernels"),
    )
    for key, value in expected.items():
        if config[key] != value:
            raise ReportError(f"unexpected comparator config {key}")
    if config["definition_names"] not in (None, []):
        raise ReportError("comparator config requests definition holes")
    axioms = config["permitted_axioms"]
    if (
        not isinstance(axioms, list)
        or len(axioms) != len(PERMITTED_AXIOMS)
        or any(axiom not in axioms for axiom in PERMITTED_AXIOMS)
    ):
        raise ReportError("unexpected comparator config permitted_axioms")
    if (
        config.get("enable_nanoda") is not None
        and config["enable_nanoda"] is not False
    ) or config.get("external_kernels") not in (None, {}):
        raise ReportError("comparator config requests additional kernels")


def validate(document, exit_code, require_closed=False, *, closure=False):
    """Return True for acceptance and False for the expected open proof."""
    expected_judgements = {0: "accepted", 1: "failure"}
    if exit_code not in expected_judgements:
        raise ReportError(f"unexpected Lake comparator exit code {exit_code}")
    expect_fields(document, "Lake report", ("version", "judgement", "sandboxed", "report"))
    if document["version"] != "0.1.0" or document["sandboxed"] is not True:
        raise ReportError("expected a sandboxed Lake report of version 0.1.0")
    if document["judgement"] != expected_judgements[exit_code]:
        raise ReportError("Lake report judgement disagrees with its exit code")

    report = document["report"]
    expect_fields(
        report,
        "comparator report",
        (
            *BUILD_AND_EXPORT_STEPS,
            "compare_statements",
            "check_axioms",
            "kernel_reports",
            "config",
        ),
    )
    validate_config(report["config"], closure=closure)
    for name in BUILD_AND_EXPORT_STEPS:
        expect_step(report[name], name, "success")
    expect_step(report["compare_statements"], "compare_statements", "success", "")

    kernels = report["kernel_reports"]
    expect_fields(kernels, "kernel reports", ("Lean default",))
    if exit_code == 0:
        expect_step(report["check_axioms"], "check_axioms", "success", "")
        expect_step(kernels["Lean default"], "Lean default", "success")
        return True

    expect_step(report["check_axioms"], "check_axioms", "failure", SORRY_ERROR)
    expect_step(kernels["Lean default"], "Lean default", "skipped", "")
    if closure:
        raise ReportError("A closure target depends on sorryAx.")
    if require_closed:
        raise ReportError(OPEN_MESSAGE)
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report_file", type=Path)
    parser.add_argument("exit_code", type=int)
    parser.add_argument("--require-closed", action="store_true")
    parser.add_argument(
        "--closure", action="store_true", help="require success for all closure targets"
    )
    args = parser.parse_args()

    try:
        with args.report_file.open(encoding="utf-8") as file:
            document = json.load(file, object_pairs_hook=unique_object)
        accepted = validate(document, args.exit_code, args.require_closed, closure=args.closure)
        if accepted:
            targets = f"all {len(CLOSURE_THEOREMS)} S(6) closure targets" if args.closure else THEOREM
            print(f"Lake comparator accepted {targets}.")
        else:
            print(f"::warning::{OPEN_MESSAGE}")
            if summary_path := os.environ.get("GITHUB_STEP_SUMMARY"):
                with Path(summary_path).open("a", encoding="utf-8") as summary:
                    summary.write(f"{OPEN_MESSAGE}\n")
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, ReportError) as error:
        print(f"S(6) comparator gate failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
