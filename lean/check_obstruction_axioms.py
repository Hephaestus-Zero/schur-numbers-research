"""Check every declaration in ObstructionClosure546AxiomAudit.lean."""

import sys

from check_one_step_axioms import validate

EXPECTED = {
    "ClassicalSchur.ObstructionClosure546.unique_row",
    "ClassicalSchur.ObstructionClosure546.unique_word_row",
    "ClassicalSchur.ObstructionClosure546.mem_word_mixedLabels",
    "ClassicalSchur.ObstructionClosure546.proper_extendWord",
    "ClassicalSchur.ObstructionClosure546.no_proper_of_row_exclusions",
    "ClassicalSchur.ObstructionClosure546.no_proper_word_of_row_exclusions",
    "ClassicalSchur.ObstructionClosure546.no_atMostThree",
    "ClassicalSchur.Reflection546.four_pair_support18_of_noFive",
    "ClassicalSchur.Reflection546.four_pair_low_endpoint18_of_noFive",
    "ClassicalSchur.ObstructionClosure546.no_outside18_of_noFive",
    "ClassicalSchur.ObstructionClosure546.remaining_rows_of_noFive",
    "ClassicalSchur.ObstructionClosure546.no_outside18",
    "ClassicalSchur.ObstructionClosure546.remaining_rows",
}


if __name__ == "__main__":
    try:
        validate(sys.stdin.read(), EXPECTED)
    except ValueError as error:
        sys.exit(str(error))
    print(f"All {len(EXPECTED)} declarations use only permitted axioms.")
