"""Verifica di enunciati strutturati mediante ricerca su spazi finiti.

Un controesempio finito confuta un enunciato generale (gli spazi finiti sono
spazi topologici). L'assenza di controesempi NON lo verifica: viene registrata
come evidenza 'finite_search' con la portata esatta della ricerca e lo stato
dell'enunciato non cambia.
"""

from mda.topology.finite import (COLLAPSING_ON_FINITE, PROPERTIES,
                                 find_implication_counterexample,
                                 find_preservation_counterexample)

OPEN_STATUSES = ("hypothesis", "conjecture")


def search(form, max_n=4):
    if form["type"] == "implication":
        return find_implication_counterexample(form["premises"], form["conclusion"], max_n)
    if form["type"] == "preservation":
        return find_preservation_counterexample(form["property"], form["construction"], max_n)
    raise ValueError(f"forma non verificabile: {form['type']}")


def involved_properties(form):
    if form["type"] == "implication":
        return list(form["premises"]) + [form["conclusion"]]
    return [form["property"]]


def verify_statement(store, sid, max_n=4, run_id=None, actor="verifier:finite"):
    """Esegue la ricerca, registra l'evidenza e confuta se trova un controesempio.
    Restituisce un dizionario con l'esito."""
    st = store.statement(sid)
    form = st["form"]
    if not form or form.get("type") not in ("implication", "preservation"):
        return {"statement": sid, "outcome": "not_applicable"}
    props = involved_properties(form)
    if any(not PROPERTIES[p].informative_on_finite for p in props):
        store.add_evidence("statement", sid, "critique", "inconclusive", method="finite_search",
                           details={"reason": "proprietà banale sugli spazi finiti",
                                    "properties": [p for p in props if not PROPERTIES[p].informative_on_finite]},
                           actor=actor, run_id=run_id)
        return {"statement": sid, "outcome": "uninformative"}

    result = search(form, max_n)
    details = {"scope": result.scope, "checked": result.checked, "max_n": max_n}
    if result.counterexample is not None:
        details["counterexample"] = result.counterexample
        store.add_evidence("statement", sid, "counterexample", "refutes", method="finite_search",
                           details=details, actor=actor, run_id=run_id)
        if st["status"] in OPEN_STATUSES:
            store.set_status("statement", sid, "refuted", note="controesempio finito", actor=actor)
            return {"statement": sid, "outcome": "refuted", "details": details}
        store.log("inconsistency", "statement", sid,
                  {"status": st["status"], "reason": "controesempio finito contro un enunciato accettato"},
                  actor=actor)
        return {"statement": sid, "outcome": "inconsistency", "details": details}

    store.add_evidence("statement", sid, "finite_search", "supports", method="finite_search",
                       details=details, actor=actor, run_id=run_id)
    weak = [p for p in props if p in COLLAPSING_ON_FINITE]
    if weak:
        store.add_evidence("statement", sid, "critique", "inconclusive", method="finite_search",
                           details={"reason": "proprietà che sugli spazi finiti degenerano (es. T1 = discreto)",
                                    "properties": weak}, actor=actor, run_id=run_id)
    return {"statement": sid, "outcome": "no_counterexample", "details": details, "weak": weak}
