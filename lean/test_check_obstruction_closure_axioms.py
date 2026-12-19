import unittest
from pathlib import Path

from check_obstruction_axioms import EXPECTED
from check_one_step_axioms import validate


def audit_output(names):
    return "\n".join(
        f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]"
        for name in sorted(names)
    )


class ObstructionClosureAxiomTest(unittest.TestCase):
    def test_requires_all_thirteen_audit_declarations(self):
        audit = Path(__file__).parent / "ClassicalSchur/ObstructionClosure546AxiomAudit.lean"
        names = [
            line.removeprefix("#print axioms ").strip()
            for line in audit.read_text(encoding="utf-8").splitlines()
            if line.startswith("#print axioms ")
        ]
        self.assertEqual(len(EXPECTED), 13)
        self.assertCountEqual(names, EXPECTED)
        validate(audit_output(names), EXPECTED)

    def test_rejects_missing_declarations(self):
        for omitted in EXPECTED:
            with self.subTest(omitted=omitted):
                with self.assertRaisesRegex(ValueError, "missing declarations"):
                    validate(audit_output(EXPECTED - {omitted}), EXPECTED)

    def test_rejects_extra_declarations(self):
        with self.assertRaisesRegex(ValueError, "unexpected or duplicate declaration"):
            validate(audit_output(EXPECTED | {"ClassicalSchur.Extra"}), EXPECTED)

    def test_rejects_duplicate_declarations(self):
        names = [*EXPECTED, min(EXPECTED)]
        with self.assertRaisesRegex(ValueError, "unexpected or duplicate declaration"):
            validate(audit_output(names), EXPECTED)

    def test_rejects_disallowed_axioms(self):
        for axiom in ("sorryAx", "ClassicalSchur.CustomAxiom"):
            with self.subTest(axiom=axiom):
                output = audit_output(EXPECTED).replace("Quot.sound", axiom, 1)
                with self.assertRaisesRegex(ValueError, "uses disallowed axioms"):
                    validate(output, EXPECTED)
