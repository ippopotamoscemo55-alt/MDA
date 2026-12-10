"""Base di conoscenza iniziale per la topologia generale.

Ogni risultato è accompagnato da un riferimento bibliografico. I riferimenti
sono stati inseriti dall'agente di sviluppo: i numeri di teorema indicati
vanno controllati sul testo prima di essere citati in un lavoro (vedi
docs/CONVENTIONS.md).
"""

from mda.core.store import Duplicate, Store
from mda.topology.finite import CONSTRUCTIONS, PROPERTIES

MUNKRES = "J. R. Munkres, Topology, 2nd ed., Prentice Hall, 2000"
WILLARD = "S. Willard, General Topology, Addison-Wesley, 1970"
STEEN = "L. A. Steen, J. A. Seebach, Counterexamples in Topology, 2nd ed., Springer, 1978"

BASE_SPEC = {"base": "topological_space", "axioms": []}

# Oggetti noti: (slug legacy eventuale, nome, spec, definizione, riferimento)
KNOWN_OBJECTS = [
    ("spazio-topologico", "Spazio topologico", BASE_SPEC,
     "Insieme X con una famiglia di sottoinsiemi (aperti) che contiene vuoto e X ed è chiusa per "
     "unioni arbitrarie e intersezioni finite.", f"{MUNKRES}, §12"),
    ("spazio-quoziente", "Spazio quoziente",
     {"base": "topological_space", "axioms": [], "construction": "quotient"},
     "Dato X e una relazione di equivalenza ~, l'insieme X/~ con la topologia più fine che rende "
     "continua la proiezione.", f"{MUNKRES}, §22"),
    (None, "Spazio T0", {"base": "topological_space", "axioms": ["T0"]},
     "Per ogni coppia di punti distinti esiste un aperto che contiene uno solo dei due.", f"{WILLARD}, §13"),
    (None, "Spazio T1", {"base": "topological_space", "axioms": ["T1"]},
     "Per ogni coppia di punti distinti x, y esiste un aperto che contiene x e non y.", f"{MUNKRES}, §17"),
    (None, "Spazio di Hausdorff", {"base": "topological_space", "axioms": ["T2"]},
     "Punti distinti hanno intorni disgiunti.", f"{MUNKRES}, §17"),
    (None, "Spazio connesso", {"base": "topological_space", "axioms": ["connected"]},
     "Non è unione di due aperti disgiunti non vuoti.", f"{MUNKRES}, §23"),
    (None, "Spazio compatto", {"base": "topological_space", "axioms": ["compact"]},
     "Ogni ricoprimento aperto ammette un sottoricoprimento finito.", f"{MUNKRES}, §26"),
]

# Risultati noti: (forma, vero?, riferimento)
KNOWN_RESULTS = [
    ({"type": "implication", "premises": ["T1"], "conclusion": "T0"}, True, f"{WILLARD}, §13"),
    ({"type": "implication", "premises": ["T2"], "conclusion": "T1"}, True, f"{MUNKRES}, §17"),
    ({"type": "implication", "premises": ["discrete"], "conclusion": "T2"}, True,
     "immediato dalla definizione: i singoletti sono aperti"),
    ({"type": "implication", "premises": ["discrete"], "conclusion": "regular"}, True,
     f"{STEEN}, Discrete Topology (ogni sottoinsieme è aperto e chiuso)"),
    ({"type": "implication", "premises": ["discrete"], "conclusion": "normal"}, True,
     f"{STEEN}, Discrete Topology (ogni sottoinsieme è aperto e chiuso)"),
    ({"type": "implication", "premises": ["indiscrete"], "conclusion": "regular"}, True,
     f"{STEEN}, Indiscrete Topology (gli unici chiusi sono ∅ e X)"),
    ({"type": "implication", "premises": ["indiscrete"], "conclusion": "normal"}, True,
     f"{STEEN}, Indiscrete Topology (gli unici chiusi sono ∅ e X)"),
    ({"type": "implication", "premises": ["indiscrete"], "conclusion": "connected"}, True,
     f"{STEEN}, Indiscrete Topology"),
    ({"type": "implication", "premises": ["T1"], "conclusion": "T2"}, False,
     f"{MUNKRES}, §17 (topologia cofinita su un insieme infinito)"),
    ({"type": "preservation", "property": "T2", "construction": "subspace"}, True, f"{MUNKRES}, §17, Thm 17.11"),
    ({"type": "preservation", "property": "T2", "construction": "product"}, True, f"{MUNKRES}, §17, Thm 17.11"),
    ({"type": "preservation", "property": "T2", "construction": "quotient"}, False,
     f"{MUNKRES}, §22 (esercizi); {STEEN}"),
    ({"type": "preservation", "property": "T0", "construction": "subspace"}, True, f"{WILLARD}, §13"),
    ({"type": "preservation", "property": "T0", "construction": "product"}, True, f"{WILLARD}, §13"),
    ({"type": "preservation", "property": "T1", "construction": "subspace"}, True, f"{MUNKRES}, §17; {WILLARD}, §13"),
    ({"type": "preservation", "property": "T1", "construction": "product"}, True, f"{WILLARD}, §13"),
    ({"type": "preservation", "property": "regular", "construction": "subspace"}, True, f"{MUNKRES}, §31, Thm 31.2"),
    ({"type": "preservation", "property": "regular", "construction": "product"}, True, f"{MUNKRES}, §31, Thm 31.2"),
    ({"type": "preservation", "property": "connected", "construction": "quotient"}, True,
     f"{MUNKRES}, §23, Thm 23.5 (immagini continue)"),
    ({"type": "preservation", "property": "connected", "construction": "product"}, True,
     f"{MUNKRES}, §23, Thm 23.6"),
    ({"type": "preservation", "property": "connected", "construction": "subspace"}, False,
     f"{MUNKRES}, §23 (due punti di R formano un sottospazio sconnesso)"),
    ({"type": "preservation", "property": "compact", "construction": "closed_subspace"}, True,
     f"{MUNKRES}, §26, Thm 26.2"),
    ({"type": "preservation", "property": "compact", "construction": "quotient"}, True,
     f"{MUNKRES}, §26, Thm 26.5 (immagini continue)"),
    ({"type": "preservation", "property": "compact", "construction": "product"}, True,
     f"{MUNKRES}, §26, Thm 26.7"),
    ({"type": "preservation", "property": "compact", "construction": "subspace"}, False,
     f"{MUNKRES}, §26 ((0,1) in [0,1])"),
    ({"type": "preservation", "property": "normal", "construction": "product"}, False,
     f"{MUNKRES}, §31 (piano di Sorgenfrey)"),
]

# Trasformazioni: famiglie e proprietà preservate/perse secondo KNOWN_RESULTS.
TRANSFORMATIONS = [
    ("add_axiom", "Aggiunta di un assioma", "restriction",
     "Restringe una classe di spazi richiedendo un assioma ulteriore.",
     ["l'assioma non deve essere già implicato da quelli presenti"],
     ["classe di spazi", "assioma"], ["sottoclasse"]),
    ("remove_axiom", "Rimozione di un assioma", "generalization",
     "Generalizza una classe di spazi eliminando un assioma.",
     ["la classe deve avere almeno un assioma"], ["classe di spazi", "assioma"], ["sopraclasse"]),
    ("subspace", "Sottospazio", "substructure", "Topologia indotta su un sottoinsieme.",
     [], ["spazio X", "sottoinsieme A"], ["spazio A"]),
    ("open_subspace", "Sottospazio aperto", "substructure", "Topologia indotta su un aperto.",
     ["A aperto in X"], ["spazio X", "aperto A"], ["spazio A"]),
    ("closed_subspace", "Sottospazio chiuso", "substructure", "Topologia indotta su un chiuso.",
     ["A chiuso in X"], ["spazio X", "chiuso A"], ["spazio A"]),
    ("quotient", "Quoziente", "quotient",
     "Spazio quoziente X/~ rispetto a una relazione di equivalenza, con la topologia quoziente.",
     [], ["spazio topologico X", "relazione di equivalenza ~ su X"], ["spazio X/~"]),
    ("product", "Prodotto finito", "product", "Prodotto di due spazi con la topologia prodotto.",
     [], ["spazio X", "spazio Y"], ["spazio X × Y"]),
    ("disjoint_union", "Unione disgiunta", "sum", "Somma topologica di due spazi.",
     [], ["spazio X", "spazio Y"], ["spazio X ⊔ Y"]),
    ("dual", "Dualità aperti/chiusi", "duality",
     "Scambia il ruolo di aperti e chiusi in una definizione. Non automatizzata: richiede "
     "formalizzazione manuale.",
     ["la definizione deve essere espressa tramite aperti o chiusi"], ["definizione"], ["definizione duale"]),
    ("special_case", "Caso particolare", "special_case",
     "Istanzia una classe su esempi concreti (al momento: spazi finiti).", [], ["classe di spazi"],
     ["esempi"]),
]


def property_name(key):
    return PROPERTIES[key].name


def statement_text(form):
    if form["type"] == "implication":
        prem = " e ".join(property_name(p) for p in form["premises"])
        return f"Ogni spazio {prem} è {property_name(form['conclusion'])}."
    if form["type"] == "preservation":
        c = CONSTRUCTIONS[form["construction"]]
        p = property_name(form["property"])
        if c.arity == 1:
            return f"Ogni {c.name} di uno spazio {p} è {p}."
        return f"Il {c.name} di due spazi {p} è {p}." if form["construction"] == "product" else \
            f"L'{c.name} di due spazi {p} è {p}."
    raise ValueError(f"forma sconosciuta: {form['type']}")


def _known_preservation(prop, construction):
    for form, truth, _ in KNOWN_RESULTS:
        if form["type"] == "preservation" and form["property"] == prop and form["construction"] == construction:
            return truth
    return None


def subject_for(store, form):
    """Oggetto a cui un enunciato si riferisce: la classe definita dalle sue ipotesi."""
    axioms = form["premises"] if form["type"] == "implication" else [form["property"]]
    obj = store.object_by_spec({"base": "topological_space", "axioms": sorted(axioms)})
    return obj["id"] if obj else None


def seed(store: Store, actor="seed:topology"):
    """Idempotente: inserisce solo ciò che manca."""
    report = {"objects": 0, "statements": 0, "transformations": 0}

    for key, name, family, desc, appl, inputs, outputs in TRANSFORMATIONS:
        preserves = sorted(p for p in PROPERTIES if _known_preservation(p, key) is True)
        may_lose = sorted(p for p in PROPERTIES if _known_preservation(p, key) is False)
        refs = sorted({ref for form, _, ref in KNOWN_RESULTS
                       if form.get("construction") == key})
        try:
            store.transformation(key)
        except LookupError:
            report["transformations"] += 1
        store.upsert_transformation(key, name, family, description=desc, applicability=appl,
                                    inputs=inputs, outputs=outputs, preserves=preserves,
                                    may_lose=may_lose, refs=refs, actor=actor)

    for legacy_slug, name, spec, definition, ref in KNOWN_OBJECTS:
        oid = None
        existing = store.object_by_spec(spec)
        if existing:
            oid = existing["id"]
        elif legacy_slug:
            try:
                legacy = store.object(legacy_slug)
                if legacy["spec"] is None:
                    store.attach_spec(legacy["id"], spec, actor=actor)
                    oid = legacy["id"]
            except LookupError:
                pass
        if oid is None:
            oid = store.add_object(name, "structure", definition=definition, spec=spec,
                                   structure="spazio topologico", provenance=actor, actor=actor)
            report["objects"] += 1
        obj = store.object(oid)
        if obj["status"] == "generated":
            store.add_evidence("object", oid, "literature", "supports", reference=ref,
                               method="seed", details={"definition": definition}, actor=actor)
            store.set_status("object", oid, "known_in_literature", note="definizione standard", actor=actor)

    base = store.object_by_spec(BASE_SPEC)
    if base:
        for spec_axiom in ("T0", "T1", "T2", "connected", "compact"):
            child = store.object_by_spec({"base": "topological_space", "axioms": [spec_axiom]})
            if child:
                store.relate(child["id"], base["id"], "is_a", provenance=actor, actor=actor)
                if not store.find_derivation("add_axiom", [base["id"]], {"axiom": spec_axiom}):
                    store.record_derivation("add_axiom", [base["id"]], child["id"], {"axiom": spec_axiom},
                                            note="seed", actor=actor)
        q = store.object_by_spec({"base": "topological_space", "axioms": [], "construction": "quotient"})
        if q:
            store.relate(q["id"], base["id"], "is_a", provenance=actor, actor=actor)

    for form, truth, ref in KNOWN_RESULTS:
        sid, created = store.get_or_add_statement(statement_text(form), form=form, scope="general",
                                                  subject_id=subject_for(store, form),
                                                  status="conjecture", provenance=actor, actor=actor)
        st = store.statement(sid)
        if st["status"] in ("known_in_literature", "refuted"):
            continue
        if not any(e["kind"] == "literature" for e in store.evidence("statement", sid)):
            store.add_evidence("statement", sid, "literature", "supports" if truth else "refutes",
                               reference=ref, method="seed", actor=actor)
        store.set_status("statement", sid, "known_in_literature" if truth else "refuted",
                         note="risultato noto (seed)", actor=actor)
        report["statements"] += int(created)
    return report
