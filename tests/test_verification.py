import pytest

from mda.topology import kb
from mda.topology.finite import PROPERTIES
from mda.verification import entailment, finite_search, lean


@pytest.mark.parametrize("form", [
    {"type": "preservation", "property": "T0", "construction": "quotient"},
    {"type": "preservation", "property": "connected", "construction": "subspace"},
    {"type": "preservation", "property": "normal", "construction": "subspace"},
    {"type": "implication", "premises": ["normal"], "conclusion": "regular"},
    {"type": "implication", "premises": ["T0"], "conclusion": "T1"},
])
def test_known_false_statements_have_finite_counterexamples(form):
    assert finite_search.search(form, 4).counterexample is not None


def test_known_results_are_consistent_with_finite_search():
    """Nessun risultato noto come vero deve avere un controesempio finito:
    se succede, c'è un errore nel codice o nelle convenzioni."""
    for form, truth, _ in kb.KNOWN_RESULTS:
        props = finite_search.involved_properties(form)
        if truth and all(PROPERTIES[p].informative_on_finite for p in props):
            assert finite_search.search(form, 4).counterexample is None, form


def test_verify_statement_refutes_with_counterexample(store):
    form = {"type": "preservation", "property": "T0", "construction": "quotient"}
    sid = store.add_statement("q", form=form, status="conjecture")
    r = finite_search.verify_statement(store, sid, max_n=3)
    assert r["outcome"] == "refuted"
    st = store.statement(sid)
    assert st["status"] == "refuted"
    ev = store.evidence("statement", sid)[0]
    assert ev["kind"] == "counterexample" and "result" in ev["details"]["counterexample"]


def test_no_counterexample_does_not_change_status(store):
    form = {"type": "implication", "premises": ["T1"], "conclusion": "T2"}
    sid = store.add_statement("t1t2", form=form, status="conjecture")
    r = finite_search.verify_statement(store, sid, max_n=3)
    assert r["outcome"] == "no_counterexample" and r["weak"] == ["T1", "T2"]
    assert store.statement(sid)["status"] == "conjecture"


def test_compactness_is_flagged_as_uninformative(store):
    sid = store.add_statement("c", form={"type": "preservation", "property": "compact",
                                         "construction": "subspace"}, status="conjecture")
    assert finite_search.verify_statement(store, sid)["outcome"] == "uninformative"


def test_inconsistency_is_reported_not_overwritten(seeded):
    sid = seeded.add_statement("x", form={"type": "implication", "premises": ["T0"], "conclusion": "T1"},
                               status="conjecture")
    seeded.add_evidence("statement", sid, "literature", "supports", reference="riferimento sbagliato")
    seeded.set_status("statement", sid, "known_in_literature")
    r = finite_search.verify_statement(seeded, sid, max_n=3)
    assert r["outcome"] == "inconsistency"
    assert seeded.statement(sid)["status"] == "known_in_literature"
    from mda.interfaces.doctor import run_checks
    assert any(p["level"] == "errore" for p in run_checks(seeded))


def test_entailment(seeded):
    sid = seeded.add_statement("t2t0", form={"type": "implication", "premises": ["T2"], "conclusion": "T0"},
                               status="conjecture")
    r = entailment.verify_by_entailment(seeded, sid)
    assert r["outcome"] == "verified" and len(r["premises"]) == 2
    assert seeded.statement(sid)["status"] == "verified"
    other = seeded.add_statement("t0t2", form={"type": "implication", "premises": ["T0"], "conclusion": "T2"},
                                 status="conjecture")
    assert entailment.verify_by_entailment(seeded, other)["outcome"] == "not_entailed"


def test_normalize_axioms(seeded):
    assert entailment.normalize_axioms(seeded, ["T0", "T1", "T2"]) == ["T2"]
    assert entailment.normalize_axioms(seeded, ["T2", "connected"]) == ["T2", "connected"]


def test_lean_rendering():
    src = lean.render_statement({"type": "preservation", "property": "T2", "construction": "quotient"}, "x")
    assert "T2Space (Quotient r)" in src and "sorry" in src
    src = lean.render_statement({"type": "implication", "premises": ["T2"], "conclusion": "T1"}, "y")
    assert "[T2Space X]" in src and "T1Space X" in src
    with pytest.raises(ValueError):
        lean.render_statement({"type": "implication", "premises": ["indiscrete"], "conclusion": "T1"}, "z")


def _lean_case(store):
    form = dict(type="implication", premises=["T2"], conclusion="T1")
    sid = store.add_statement("T2 implica T1", form=form, status="conjecture")
    template = lean.HEADER + lean.render_statement(form, f"mda_statement_{sid}")
    return sid, template.replace("sorry", "infer_instance")


def test_lean_rejects_sorry_and_reports_unavailable(store):
    assert lean.check_source("theorem a : True := by sorry")["outcome"] == "rejected_source"
    assert lean.check_source("theorem a : True := trivial")["outcome"] == "unavailable"
    sid, source = _lean_case(store)
    assert lean.verify_proof(store, sid, source)["outcome"] == "unavailable"
    assert store.evidence("statement", sid) == []


def _fake_lean(tmp_path, monkeypatch, code, output=""):
    exe = tmp_path / "fakelean"
    exe.write_text(f"#!/bin/sh\necho '{output}'\nexit {code}\n")
    exe.chmod(0o755)
    monkeypatch.setenv("MDA_LEAN_CMD", str(exe))


def test_lean_pass_marks_proved(store, tmp_path, monkeypatch):
    _fake_lean(tmp_path, monkeypatch, 0)
    sid, source = _lean_case(store)
    assert lean.verify_proof(store, sid, source)["outcome"] == "passed"
    assert store.statement(sid)["status"] == "proved"


def test_lean_failure_or_sorry_warning_does_not_prove(store, tmp_path, monkeypatch):
    _fake_lean(tmp_path, monkeypatch, 0, "warning: declaration uses 'sorry'")
    sid, source = _lean_case(store)
    assert lean.verify_proof(store, sid, source)["outcome"] == "failed"
    _fake_lean(tmp_path, monkeypatch, 1, "error")
    assert lean.verify_proof(store, sid, source)["outcome"] == "failed"
    assert store.statement(sid)["status"] == "conjecture"
