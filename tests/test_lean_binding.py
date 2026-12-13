import unittest
from unittest.mock import Mock, patch
from mda.verification import lean


class TestLeanBinding(unittest.TestCase):
    def setUp(self):
        self.store = Mock()
        self.form = dict(type="implication", premises=["T2"], conclusion="T1")
        self.store.statement.return_value = dict(id=7, form=self.form, status="conjecture")
        self.source = (lean.HEADER + lean.render_statement(self.form, "mda_statement_7")).replace("sorry", "infer_instance")

    def test_unrelated_or_modified(self):
        for src in ("example : True := by trivial", self.source.replace("_7", "_8"),
                    self.source.replace("T1Space", "T2Space"), self.source + "axiom foo : False",
                    self.source.replace("infer_instance", "sorry")):
            with self.subTest(src=src), patch.object(lean, "check_source") as check:
                self.assertEqual(lean.verify_proof(self.store, 7, src)["outcome"], "rejected_source")
                check.assert_not_called()
        self.store.set_status.assert_not_called()
        self.store.add_evidence.assert_not_called()

    def test_no_success(self):
        for outcome in ("failed", "timeout", "unavailable"):
            with patch.object(lean, "check_source", return_value={"outcome": outcome}):
                lean.verify_proof(self.store, 7, self.source)
        self.store.set_status.assert_not_called()

    def test_match(self):
        with patch.object(lean, "check_source", return_value={"outcome": "passed"}) as check:
            lean.verify_proof(self.store, 7, self.source)
        check.assert_called_once_with(self.source)
        self.assertEqual(self.store.set_status.call_args.args, ("statement", 7, "proved"))

    def test_missing_lean(self):
        with patch.dict("os.environ", {"MDA_LEAN_CMD": "missing-mda-lean-test"}):
            self.assertEqual(lean.verify_proof(self.store, 7, self.source)["outcome"], "unavailable")
        self.store.set_status.assert_not_called()
