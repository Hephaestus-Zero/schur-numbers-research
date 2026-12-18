import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from check_obstruction_closure_axioms import (
    NO_FIVE_DECLARATIONS,
    ROW_DECLARATIONS,
    expected_declarations,
)
from check_one_step_axioms import validate


def audit_output(names):
    return "\n".join(
        f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
        for name in sorted(names)
    )


class ObstructionClosureAxiomTest(unittest.TestCase):
    def test_current_revision_requires_exactly_nine_declarations(self):
        with TemporaryDirectory() as directory:
            expected = expected_declarations(Path(directory))
        self.assertEqual(len(expected), 9)
        validate(audit_output(ROW_DECLARATIONS), expected)
        with self.assertRaisesRegex(ValueError, "missing declarations"):
            validate(audit_output(sorted(ROW_DECLARATIONS)[1:]), expected)
        with self.assertRaisesRegex(ValueError, "unexpected or duplicate declaration"):
            validate(audit_output(ROW_DECLARATIONS | NO_FIVE_DECLARATIONS), expected)

    def test_reflection_revision_requires_all_four_additional_declarations(self):
        with TemporaryDirectory() as directory:
            classical_schur = Path(directory)
            (classical_schur / "Reflection546NoFive.lean").touch()
            expected = expected_declarations(classical_schur)
        self.assertEqual(len(expected), 13)
        validate(audit_output(ROW_DECLARATIONS | NO_FIVE_DECLARATIONS), expected)
        with self.assertRaisesRegex(ValueError, "missing declarations"):
            validate(audit_output(ROW_DECLARATIONS), expected)
        for omitted in NO_FIVE_DECLARATIONS:
            with self.subTest(omitted=omitted):
                names = ROW_DECLARATIONS | (NO_FIVE_DECLARATIONS - {omitted})
                with self.assertRaisesRegex(ValueError, "missing declarations"):
                    validate(audit_output(names), expected)

    def test_rejects_duplicate_declarations(self):
        names = [*ROW_DECLARATIONS, min(ROW_DECLARATIONS)]
        with self.assertRaisesRegex(ValueError, "unexpected or duplicate declaration"):
            validate(audit_output(names), ROW_DECLARATIONS)

    def test_rejects_disallowed_axioms(self):
        for axiom in ("sorryAx", "ClassicalSchur.CustomAxiom"):
            with self.subTest(axiom=axiom):
                output = audit_output(ROW_DECLARATIONS).replace("Quot.sound", axiom, 1)
                with self.assertRaisesRegex(ValueError, "uses disallowed axioms"):
                    validate(output, ROW_DECLARATIONS)
