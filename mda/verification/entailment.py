"""Conseguenza logica fra implicazioni di proprietà (calcolo proposizionale, SymPy).

Se l'implicazione P1 ∧ ... ∧ Pk => Q segue dalle implicazioni già accettate
(note in letteratura, dimostrate o verificate), l'enunciato è verificato
relativamente a quelle premesse. L'evidenza registra le premesse usate.
"""

from sympy import And, Not, Symbol
from sympy.logic.boolalg import Implies
from sympy.logic.inference import satisfiable

ACCEPTED = ("known_in_literature", "proved", "verified")


def accepted_implications(store, exclude=None):
    out = []
    for st in store.statements():
        f = st["form"]
        if st["id"] != exclude and st["status"] in ACCEPTED and f and f.get("type") == "implication":
            out.append((st["id"], f))
    return out


def _sym(key):
    return Symbol(key.replace("-", "_"))


def _formula(form):
    return Implies(And(*[_sym(p) for p in form["premises"]]), _sym(form["conclusion"]))


def entails(premise_forms, target_form):
    kb = [_formula(f) for f in premise_forms]
    query = And(*kb, *[_sym(p) for p in target_form["premises"]], Not(_sym(target_form["conclusion"])))
    return satisfiable(query) is False


def minimal_support(premises, target_form):
    """Riduce l'insieme di premesse a uno minimale (per inclusione) che basta ancora."""
    used = list(premises)
    for item in list(used):
        trial = [p for p in used if p is not item]
        if entails([f for _, f in trial], target_form):
            used = trial
    return used


def verify_by_entailment(store, sid, actor="verifier:entailment", run_id=None):
    st = store.statement(sid)
    form = st["form"]
    if not form or form.get("type") != "implication":
        return {"statement": sid, "outcome": "not_applicable"}
    if form["conclusion"] in form["premises"]:
        support = []
    else:
        known = accepted_implications(store, exclude=sid)
        if not entails([f for _, f in known], form):
            return {"statement": sid, "outcome": "not_entailed"}
        support = minimal_support(known, form)
    store.add_evidence("statement", sid, "entailment", "supports", method="sympy.satisfiable",
                       details={"premise_statements": [i for i, _ in support]}, actor=actor, run_id=run_id)
    if st["status"] in ("hypothesis", "conjecture"):
        store.set_status("statement", sid, "verified",
                         note=f"conseguenza degli enunciati {[i for i, _ in support]}", actor=actor)
    return {"statement": sid, "outcome": "verified", "premises": [i for i, _ in support]}


def normalize_axioms(store, axioms):
    """Rimuove gli assiomi implicati dagli altri secondo le implicazioni accettate."""
    known = [f for _, f in accepted_implications(store)]
    axioms = sorted(set(axioms))
    changed = True
    while changed:
        changed = False
        for a in axioms:
            rest = [b for b in axioms if b != a]
            if rest and entails(known, {"premises": rest, "conclusion": a}):
                axioms = rest
                changed = True
                break
    return axioms
