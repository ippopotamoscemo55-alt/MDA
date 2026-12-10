"""Agenti specializzati e coordinatore.

Gli agenti sono deterministici e non dipendono da un modello linguistico.
Un modello (sostituibile) può essere collegato tramite LLMProvider per
compiti di proposta o di stesura, ma la persistenza e le decisioni
epistemiche restano nel database e nelle regole di mda.epistemic.
"""

import json
from typing import Protocol

from mda.core.db import dumps, now, transaction
from mda.exploration import engine
from mda.literature import arxiv
from mda.topology import kb
from mda.topology import bench
from mda.verification import bench_search, entailment, finite_search, lean

OPEN = ("hypothesis", "conjecture")


class LLMProvider(Protocol):
    name: str

    def complete(self, prompt: str, system: str | None = None) -> str: ...


class NullProvider:
    """Nessun modello collegato: gli agenti usano solo procedure deterministiche."""
    name = "none"

    def complete(self, prompt, system=None):
        raise RuntimeError("nessun modello linguistico configurato")


class TaskQueue:
    def __init__(self, store):
        self.store = store

    def create(self, role, kind, payload=None, parent_id=None):
        with transaction(self.store.conn):
            cur = self.store.conn.execute(
                "INSERT INTO tasks (parent_id, role, kind, payload, created_at, updated_at) VALUES (?,?,?,?,?,?)",
                (parent_id, role, kind, dumps(payload or {}), now(), now()))
            self.store.log("task_created", "task", cur.lastrowid, {"role": role, "kind": kind},
                           actor="agent:coordinator")
        return cur.lastrowid

    def finish(self, tid, status, result):
        with transaction(self.store.conn):
            self.store.conn.execute("UPDATE tasks SET status=?, result=?, updated_at=? WHERE id=?",
                                    (status, dumps(result), now(), tid))
            self.store.log("task_" + status, "task", tid, {}, actor="agent:coordinator")

    def list(self, status=None):
        q, args = "SELECT * FROM tasks", []
        if status:
            q += " WHERE status=?"
            args.append(status)
        rows = [dict(r) for r in self.store.conn.execute(q + " ORDER BY id", args)]
        for r in rows:
            for k in ("payload", "result"):
                if r[k]:
                    r[k] = json.loads(r[k])
        return rows


class Explorer:
    role = "explorer"

    def run(self, store, params):
        lattice = engine.explore_axiom_lattice(store, depth=params.get("depth", 2), max_n=params.get("max_n", 4))
        conj = engine.generate_conjectures(store)
        return {"lattice": {k: lattice[k] for k in ("run", "created", "reused")},
                "conjectures": {k: conj[k] for k in ("run", "new", "already_present")}}


class Verifier:
    role = "verifier"

    def run(self, store, params):
        max_n = params.get("max_n", 4)
        tally = {}
        for st in store.statements():
            if st["status"] not in OPEN:
                continue
            done = {e["method"] for e in store.evidence("statement", st["id"])}
            outcome = None
            if not done & {"sympy.satisfiable", "specialization"}:
                r = entailment.verify_by_entailment(store, st["id"])
                outcome = r["outcome"] if r["outcome"] in ("verified", "refuted") else None
            if outcome is None and "finite_search" not in done:
                outcome = finite_search.verify_statement(store, st["id"], max_n=max_n)["outcome"]
            if outcome not in ("verified", "refuted") and "bench" not in done:
                r = bench_search.verify_by_bench(store, st["id"])
                outcome = r["outcome"] if r["outcome"] == "refuted" else outcome
            if outcome:
                tally[outcome] = tally.get(outcome, 0) + 1
        return tally


class Critic:
    """Cerca errori: rilancia la ricerca di controesempi sugli enunciati già
    accettati e segnala le congetture sostenute solo da evidenza finita debole."""
    role = "critic"

    def run(self, store, params):
        max_n = params.get("max_n", 4)
        inconsistencies, weak = [], []
        for st in store.statements():
            form = st["form"] or {}
            if st["status"] in ("known_in_literature", "proved", "verified") and \
                    form.get("type") in ("implication", "preservation"):
                props = finite_search.involved_properties(form)
                from mda.topology.finite import PROPERTIES
                if all(PROPERTIES[p].informative_on_finite for p in props):
                    res = finite_search.search(form, max_n)
                    if res.counterexample:
                        inconsistencies.append(st["id"])
                        store.add_evidence("statement", st["id"], "counterexample", "refutes",
                                           method="critic", details={"counterexample": res.counterexample,
                                                                     "scope": res.scope},
                                           actor="agent:critic")
                        store.log("inconsistency", "statement", st["id"], {"status": st["status"]},
                                  actor="agent:critic")
                bench_hit = bench.implication_counterexamples(form["premises"], form["conclusion"]) \
                    if form["type"] == "implication" else \
                    bench.preservation_counterexamples(form["property"], form["construction"])
                if bench_hit and st["id"] not in inconsistencies:
                    inconsistencies.append(st["id"])
                    bench_search.verify_by_bench(store, st["id"], actor="agent:critic")
            if st["status"] in OPEN:
                ev = store.evidence("statement", st["id"])
                if any(e["kind"] == "finite_search" and e["verdict"] == "supports" for e in ev):
                    weak.append(st["id"])
        return {"inconsistencies": inconsistencies, "open_with_only_finite_support": len(weak)}


class Formalizer:
    role = "formalizer"

    def run(self, store, params):
        made = skipped = 0
        for st in store.statements():
            if st["status"] not in OPEN + ("verified",):
                continue
            if any(f["language"] == "lean4" for f in store.formalizations(statement_id=st["id"])):
                continue
            try:
                src = lean.render_statement(st["form"], f"mda_statement_{st['id']}")
            except (ValueError, KeyError, TypeError):
                skipped += 1
                continue
            store.add_formalization(lean.HEADER + src, statement_id=st["id"], language="lean4",
                                    notes="enunciato generato automaticamente; prova mancante (sorry)",
                                    provenance="agent:formalizer", actor="agent:formalizer")
            made += 1
        return {"lean_statements": made, "not_expressible": skipped, "lean_available": lean.lean_available()}


class Bibliographer:
    """Senza rete: segnala soltanto. Con online=True interroga arXiv."""
    role = "bibliographer"

    def run(self, store, params):
        if not params.get("online"):
            return {"online": False, "note": "ricerca online disattivata"}
        limit = params.get("limit", 5)
        done, errors = 0, []
        for st in store.statements():
            if st["status"] not in OPEN or done >= limit:
                continue
            try:
                arxiv.search_for_statement(store, st["id"], max_results=params.get("max_results", 5))
                done += 1
            except OSError as e:
                errors.append(str(e))
                break
        return {"online": True, "searched": done, "errors": errors}


class Coordinator:
    def __init__(self, store, provider: LLMProvider | None = None):
        self.store = store
        self.queue = TaskQueue(store)
        self.provider = provider or NullProvider()
        self.agents = [Explorer(), Verifier(), Critic(), Formalizer(), Bibliographer()]

    def cycle(self, **params):
        kb.seed(self.store)
        bench.seed_bench(self.store)
        parent = self.queue.create("coordinator", "cycle", {**params, "llm": self.provider.name})
        results = {}
        for agent in self.agents:
            tid = self.queue.create(agent.role, "run", params, parent_id=parent)
            try:
                results[agent.role] = agent.run(self.store, params)
                self.queue.finish(tid, "done", results[agent.role])
            except Exception as e:  # registra e prosegue: un agente fallito non blocca gli altri
                results[agent.role] = {"error": f"{type(e).__name__}: {e}"}
                self.queue.finish(tid, "failed", results[agent.role])
        self.queue.finish(parent, "done", {"agents": list(results)})
        return results
