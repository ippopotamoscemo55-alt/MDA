"""Confutazione delle implicazioni con gli spazi infiniti del banco di prova."""

from mda.topology.bench import implication_counterexamples

OPEN = ("hypothesis", "conjecture")


def verify_by_bench(store, sid, actor="verifier:bench"):
    st = store.statement(sid)
    form = st["form"] or {}
    if form.get("type") != "implication":
        return {"statement": sid, "outcome": "not_applicable"}
    found = implication_counterexamples(form["premises"], form["conclusion"])
    if not found:
        return {"statement": sid, "outcome": "no_counterexample"}
    b = found[0]
    details = {"space": b.key, "name": b.name, "properties": b.props,
               "others": [x.key for x in found[1:]]}
    store.add_evidence("statement", sid, "counterexample", "refutes", method="bench", reference=b.reference,
                       details=details, actor=actor)
    if st["status"] in OPEN:
        store.set_status("statement", sid, "refuted", note=f"controesempio del banco di prova: {b.name}",
                         actor=actor)
        return {"statement": sid, "outcome": "refuted", "space": b.key}
    store.log("inconsistency", "statement", sid,
              {"status": st["status"], "reason": f"il banco di prova ({b.name}) contraddice un enunciato accettato"},
              actor=actor)
    return {"statement": sid, "outcome": "inconsistency", "space": b.key}
