"""Confutazione delle implicazioni con gli spazi infiniti del banco di prova."""

from mda.topology.bench import implication_counterexamples, preservation_counterexamples

OPEN = ("hypothesis", "conjecture")


def verify_by_bench(store, sid, actor="verifier:bench"):
    st = store.statement(sid)
    form = st["form"] or {}
    if form.get("type") == "implication":
        found = implication_counterexamples(form["premises"], form["conclusion"])
        if not found:
            return {"statement": sid, "outcome": "no_counterexample"}
        b = found[0]
        name, ref, details = b.name, b.reference, {"space": b.key, "name": b.name, "properties": b.props,
                                                   "others": [x.key for x in found[1:]]}
    elif form.get("type") == "preservation":
        found = preservation_counterexamples(form["property"], form["construction"])
        if not found:
            return {"statement": sid, "outcome": "no_counterexample"}
        c = found[0]
        name, ref = c.result, c.reference
        details = {"construction": c.construction, "sources": list(c.sources), "result": c.result,
                   "result_properties": c.result_props, "explanation": c.explanation}
    else:
        return {"statement": sid, "outcome": "not_applicable"}
    store.add_evidence("statement", sid, "counterexample", "refutes", method="bench", reference=ref,
                       details=details, actor=actor)
    if st["status"] in OPEN:
        store.set_status("statement", sid, "refuted", note=f"controesempio del banco di prova: {name}",
                         actor=actor)
        return {"statement": sid, "outcome": "refuted", "space": name}
    store.log("inconsistency", "statement", sid,
              {"status": st["status"], "reason": f"il banco di prova ({name}) contraddice un enunciato accettato"},
              actor=actor)
    return {"statement": sid, "outcome": "inconsistency", "space": name}
