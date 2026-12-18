"""Validate Lean's #print axioms output for the one-step extension declarations."""

import re
import sys

PREFIX = "ClassicalSchur.OneStepExtension."
EXPECTED = {
    PREFIX + name
    for name in (
        "blockerCount_eq_zero_iff",
        "exists_extension_iff_blockerCount",
        "exists_extension_iff_pairs",
        "no_extension_iff_all_colours_blocked",
        "extension_545_iff",
        "no_six_colour_extension_545_iff",
    )
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECORD = re.compile(
    r"'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]"
    r"|does not depend on any axioms)"
)


def validate(output, expected=EXPECTED):
    seen = set()
    position = 0
    for match in RECORD.finditer(output):
        if output[position : match.start()].strip():
            raise ValueError("unexpected text in Lean output")
        name = match.group(1)
        if name not in expected or name in seen:
            raise ValueError(f"unexpected or duplicate declaration: {name}")
        seen.add(name)
        axioms = {item.strip() for item in (match.group(2) or "").split(",") if item.strip()}
        if unexpected := axioms - ALLOWED:
            raise ValueError(f"{name} uses disallowed axioms: {sorted(unexpected)}")
        position = match.end()
    if output[position:].strip():
        raise ValueError("unexpected text in Lean output")
    if missing := expected - seen:
        raise ValueError(f"missing declarations: {sorted(missing)}")


if __name__ == "__main__":
    try:
        validate(sys.stdin.read())
    except ValueError as error:
        sys.exit(str(error))
    print("All six declarations use only permitted axioms.")
