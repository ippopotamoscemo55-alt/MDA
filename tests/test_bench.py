import pytest

from mda.topology import bench, kb
from mda.verification.bench_search import verify_by_bench


@pytest.mark.parametrize("b", bench.BENCH, ids=lambda b: b.key)
def test_bench_space_is_internally_consistent(b):
    h = b.has
    assert not h("T2") or h("T1")
    assert not h("T1") or h("T0")
    assert not (h("T1") and h("normal")) or h("regular")
    assert not (h("T0") and h("regular")) or h("T2")
    assert not h("discrete") or all(h(p) for p in ("T0", "T1", "T2", "regular", "normal"))
    assert not h("indiscrete") or (h("connected") and h("compact") and h("regular") and h("normal"))
    assert not (h("discrete") and h("indiscrete"))


def test_bench_agrees_with_known_results():
    for form, truth, _ in kb.KNOWN_RESULTS:
        if form["type"] != "implication":
            continue
        found = bench.implication_counterexamples(form["premises"], form["conclusion"])
        if truth:
            assert not found, form
    assert [b.key for b in bench.implication_counterexamples(["T1"], "T2")][0] == "cofinita"


def test_bench_refutes_open_conjecture(seeded):
    form = {"type": "implication", "premises": ["T2"], "conclusion": "regular"}
    sid, _ = seeded.get_or_add_statement(kb.statement_text(form), form=form, status="conjecture")
    assert verify_by_bench(seeded, sid)["outcome"] == "refuted"
    assert seeded.statement(sid)["status"] == "refuted"
    ev = [e for e in seeded.evidence("statement", sid) if e["method"] == "bench"]
    assert ev and ev[0]["reference"] and ev[0]["details"]["space"] in ("k-topologia", "pendenza-irrazionale")


def test_bench_keeps_true_implication_open(seeded):
    form = {"type": "implication", "premises": ["T2", "regular"], "conclusion": "T1"}
    sid, _ = seeded.get_or_add_statement(kb.statement_text(form), form=form, status="conjecture")
    assert verify_by_bench(seeded, sid)["outcome"] == "no_counterexample"
    assert seeded.statement(sid)["status"] == "conjecture"


def test_seed_bench_idempotent(seeded):
    assert bench.seed_bench(seeded) == len(bench.BENCH)
    assert bench.seed_bench(seeded) == 0
    o = seeded.object_by_spec({"base": "topological_space", "example": "cofinita"})
    assert o["status"] == "known_in_literature" and o["kind"] == "example"


def _pres(store, prop, cons, status="conjecture"):
    form = {"type": "preservation", "property": prop, "construction": cons}
    sid, _ = store.get_or_add_statement(kb.statement_text(form), form=form, status="conjecture")
    return sid


def test_specialization_verifies_open_and_closed_subspace(seeded):
    from mda.verification.entailment import verify_by_entailment
    general = _pres(seeded, "T2", "subspace")
    assert seeded.statement(general)["status"] == "known_in_literature"
    sid = _pres(seeded, "T2", "closed_subspace")
    r = verify_by_entailment(seeded, sid)
    assert r["outcome"] == "verified" and r["premises"] == [general]
    assert seeded.statement(sid)["status"] == "verified"


def test_specialization_inherits_counterexample(seeded):
    from mda.verification import finite_search
    from mda.verification.entailment import verify_by_entailment
    special = _pres(seeded, "normal", "open_subspace")
    assert finite_search.verify_statement(seeded, special, max_n=4)["outcome"] == "refuted"
    general = _pres(seeded, "normal", "subspace")
    assert seeded.statement(general)["status"] == "conjecture"
    assert verify_by_entailment(seeded, general)["outcome"] == "refuted"
    assert seeded.statement(general)["status"] == "refuted"
    ev = [e for e in seeded.evidence("statement", general) if e["method"] == "specialization"]
    assert ev[0]["details"]["inherited_from"] == special and ev[0]["details"]["counterexample"]


def test_bench_constructions_consistent():
    from mda.topology.finite import all_topologies, is_connected, is_normal, is_regular, is_t0, is_t1
    for form, truth, _ in kb.KNOWN_RESULTS:
        if form["type"] == "preservation" and truth:
            assert not bench.preservation_counterexamples(form["property"], form["construction"]), form
    sierp = bench.CONSTRUCTIONS[0].result_props
    s = next(t for t in all_topologies(2) if is_t0(t) and not is_t1(t))
    assert (sierp["regular"], sierp["normal"], sierp["connected"]) == (is_regular(s), is_normal(s), is_connected(s))


def test_bench_refutes_preservation(seeded):
    form = {"type": "preservation", "property": "T1", "construction": "quotient"}
    sid, _ = seeded.get_or_add_statement(kb.statement_text(form), form=form, status="conjecture")
    r = verify_by_bench(seeded, sid)
    assert r["outcome"] == "refuted" and r["space"] == "Sierpiński"
