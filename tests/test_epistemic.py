import pytest

from mda.epistemic import EpistemicError, Evidence, check_transition


def ok(*a, **k):
    check_transition(*a, **k)


def test_object_cannot_be_conjecture():
    with pytest.raises(EpistemicError):
        check_transition("object", "generated", "conjecture")


def test_finite_search_alone_does_not_verify():
    with pytest.raises(EpistemicError):
        check_transition("statement", "conjecture", "verified", [Evidence("finite_search", "supports")])


def test_entailment_verifies_but_does_not_prove():
    ok("statement", "conjecture", "verified", [Evidence("entailment", "supports")])
    with pytest.raises(EpistemicError):
        check_transition("statement", "conjecture", "proved", [Evidence("entailment", "supports")])


def test_proof_requirements():
    ok("statement", "conjecture", "proved", [Evidence("lean_proof", "supports")])
    with pytest.raises(EpistemicError):
        check_transition("statement", "conjecture", "proved", [Evidence("human_proof", "supports")])
    ok("statement", "conjecture", "proved", [Evidence("human_proof", "supports", "Munkres 17.11")])


def test_refutation_needs_refuting_evidence():
    with pytest.raises(EpistemicError):
        check_transition("statement", "conjecture", "refuted", [Evidence("finite_search", "supports")])
    ok("statement", "conjecture", "refuted", [Evidence("counterexample", "refutes")])


def test_contrary_evidence_blocks_acceptance():
    ev = [Evidence("entailment", "supports"), Evidence("counterexample", "refutes")]
    with pytest.raises(EpistemicError):
        check_transition("statement", "conjecture", "verified", ev)


def test_literature_needs_reference():
    with pytest.raises(EpistemicError):
        check_transition("statement", "conjecture", "known_in_literature", [Evidence("literature", "supports")])
    ok("statement", "conjecture", "known_in_literature", [Evidence("literature", "supports", "ref")])


def test_reopening_refuted_is_human_only():
    with pytest.raises(EpistemicError):
        check_transition("statement", "refuted", "conjecture", note="x")
    ok("statement", "refuted", "conjecture", actor="human", note="controesempio errato")


def test_object_formalized_needs_reviewed_formalization():
    with pytest.raises(EpistemicError):
        check_transition("object", "generated", "formalized")
    ok("object", "generated", "formalized", has_reviewed_formalization=True)
