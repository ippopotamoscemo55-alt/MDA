import pytest

from mda.core.store import Duplicate, NotFound
from mda.epistemic import EpistemicError


def test_object_card_fields_and_event(store):
    oid = store.add_object("Spazio di prova", "structure", definition="def", hypotheses=["h1"],
                           properties_to_check=["p"], structure="spazio topologico")
    o = store.object(oid)
    assert o["status"] == "generated" and o["hypotheses"] == ["h1"] and o["slug"] == "spazio-di-prova"
    assert store.object("spazio-di-prova")["id"] == oid
    assert store.events("object", oid)[0]["action"] == "add_object"


def test_duplicate_object_detected_by_name_and_spec(store):
    store.add_object("Spazio X")
    with pytest.raises(Duplicate):
        store.add_object("spazio  x")
    spec = {"base": "topological_space", "axioms": ["T2"]}
    a = store.add_object("A", spec=spec)
    with pytest.raises(Duplicate) as e:
        store.add_object("B", spec=spec)
    assert e.value.existing_id == a


def test_new_objects_cannot_skip_epistemic_steps(store):
    with pytest.raises(EpistemicError):
        store.add_object("X", status="known_in_literature")
    with pytest.raises(EpistemicError):
        store.add_statement("s", status="proved")


def test_relations_are_typed_and_unique(store):
    a, b = store.add_object("A"), store.add_object("B")
    assert store.relate(a, b, "is_a")
    assert store.relate(a, b, "is_a") is None
    with pytest.raises(ValueError):
        store.relate(a, b, "inventata")
    with pytest.raises(ValueError):
        store.relate(a, a, "is_a")
    with pytest.raises(NotFound):
        store.relate(a, 999, "is_a")


def test_set_status_records_history(store):
    sid = store.add_statement("s", status="conjecture")
    store.add_evidence("statement", sid, "counterexample", "refutes", details={"x": 1})
    store.set_status("statement", sid, "refuted", note="cx")
    h = store.status_history("statement", sid)
    assert h[-1]["old_status"] == "conjecture" and h[-1]["new_status"] == "refuted"


def test_evidence_rules(store):
    sid = store.add_statement("s")
    with pytest.raises(EpistemicError):
        store.add_evidence("statement", sid, "lean_proof", "supports", actor="human")
    with pytest.raises(EpistemicError):
        store.add_evidence("statement", sid, "literature", "supports")
    with pytest.raises(ValueError):
        store.add_evidence("statement", sid, "boh", "supports")


def test_formalization_status(store):
    oid = store.add_object("A")
    fid = store.add_formalization("def", object_id=oid)
    with pytest.raises(EpistemicError):
        store.set_formalization_status(fid, "lean_checked", actor="human")
    store.set_formalization_status(fid, "reviewed", actor="human")
    store.set_status("object", oid, "formalized", actor="human")
    assert store.object(oid)["status"] == "formalized"


def test_transaction_rollback_leaves_no_partial_state(store):
    from mda.core.db import transaction
    n = store.counts()["objects"]
    with pytest.raises(RuntimeError):
        with transaction(store.conn):
            store.add_object("parziale")
            raise RuntimeError
    assert store.counts()["objects"] == n


def test_derivation_is_reproducible_and_linked(seeded):
    s = seeded
    base = s.object("spazio-topologico")["id"]
    new = s.add_object("Y", spec={"base": "topological_space", "axioms": ["normal"]})
    assert s.record_derivation("add_axiom", [base], new, {"axiom": "normal"})
    assert s.record_derivation("add_axiom", [base], new, {"axiom": "normal"}) is None
    assert s.derivation_path(new)[0]["transformation_key"] == "add_axiom"
    assert any(r["type"] == "derived_from" for r in s.relations(new))
