import json

from mda.agents.roles import Coordinator, TaskQueue
from mda.exploration import engine


def test_axiom_lattice_is_reproducible(seeded):
    first = engine.explore_axiom_lattice(seeded, depth=2, max_n=3)
    n_obj = seeded.counts()["objects"]
    second = engine.explore_axiom_lattice(seeded, depth=2, max_n=3)
    assert first["created"] > 0 and second["created"] == 0
    assert seeded.counts()["objects"] == n_obj
    # {T0, T2} si riduce a {T2}: nessun oggetto distinto
    assert seeded.object_by_spec({"base": "topological_space", "axioms": ["T0", "T2"]}) is None
    # ogni oggetto generato ha una derivazione che risale a "Spazio topologico"
    for oid in first["created_ids"]:
        path = seeded.derivation_path(oid)
        assert path and path[0]["source_ids"] == [seeded.object("spazio-topologico")["id"]]


def test_conjectures_deduplicate_against_known_results(seeded):
    r = engine.generate_conjectures(seeded)
    assert r["already_present"] >= 10
    assert engine.generate_conjectures(seeded)["new"] == 0


def test_full_cycle_is_idempotent_and_traced(store):
    c = Coordinator(store)
    r1 = c.cycle(max_n=3, depth=1)
    assert "error" not in json.dumps(r1)
    counts = store.counts()
    r2 = c.cycle(max_n=3, depth=1)
    assert store.counts()["objects"] == counts["objects"]
    assert store.counts()["statements"] == counts["statements"]
    assert r2["critic"]["inconsistencies"] == []
    tasks = TaskQueue(store).list()
    assert {t["role"] for t in tasks} >= {"coordinator", "explorer", "verifier", "critic", "formalizer"}
    assert all(t["status"] == "done" for t in tasks)


def test_failed_agent_is_recorded_and_cycle_continues(store, monkeypatch):
    from mda.agents import roles

    def broken(self, store, params):
        raise RuntimeError("guasto")

    monkeypatch.setattr(roles.Critic, "run", broken)
    r = Coordinator(store).cycle(max_n=3, depth=1)
    assert "guasto" in r["critic"]["error"] and "lean_statements" in r["formalizer"]
    assert any(t["status"] == "failed" for t in TaskQueue(store).list())
