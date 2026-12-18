"""Check the axioms of the 546 obstruction-closure audit declarations."""

import sys
from pathlib import Path

from check_one_step_axioms import validate


ROW_DECLARATIONS = {
    "ClassicalSchur.ObstructionClosure546." + name
    for name in (
        "unique_row",
        "unique_word_row",
        "mem_word_mixedLabels",
        "proper_extendWord",
        "no_proper_of_row_exclusions",
        "no_proper_word_of_row_exclusions",
        "no_atMostThree",
        "no_outside18",
        "remaining_rows",
    )
}
NO_FIVE_DECLARATIONS = {
    "ClassicalSchur.Reflection546.four_pair_support18_of_noFive",
    "ClassicalSchur.Reflection546.four_pair_low_endpoint18_of_noFive",
    "ClassicalSchur.ObstructionClosure546.no_outside18_of_noFive",
    "ClassicalSchur.ObstructionClosure546.remaining_rows_of_noFive",
}


def expected_declarations(classical_schur_directory):
    if (classical_schur_directory / "Reflection546NoFive.lean").is_file():
        return ROW_DECLARATIONS | NO_FIVE_DECLARATIONS
    return ROW_DECLARATIONS


if __name__ == "__main__":
    expected = expected_declarations(Path(__file__).resolve().with_name("ClassicalSchur"))
    try:
        validate(sys.stdin.read(), expected)
    except ValueError as error:
        sys.exit(str(error))
    print(f"All {len(expected)} declarations use only permitted axioms.")
