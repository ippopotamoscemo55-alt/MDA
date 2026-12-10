"""Banco di prova (MASTER §9): spazi infiniti classici con le loro proprietà note.

Servono come controesempi per le implicazioni che la ricerca sugli spazi finiti
non può confutare (sugli spazi finiti T1 e T2 coincidono con "discreto" e
ogni spazio è compatto). "regolare" e "normale" sono intesi senza T1, come in
Mathlib e in finite.py.

I valori sono stati inseriti dall'agente di sviluppo dai testi citati e sono
coerenti con i risultati noti di kb.py (test_bench.py lo controlla); i titoli
delle voci di Steen e Seebach vanno confrontati con il libro prima di citarli.
Restano fuori le voci del banco il cui significato nel MASTER non è univoco
(ℕ con cofiniti e {0}, ℤ con semirette e cofiniti, ℕ a blocchi, cofinita ∩
blocchi, topologia di densità, D discreta più ∞, ℝ ⊔ {p}).
"""

from dataclasses import dataclass

from mda.topology.kb import MUNKRES, STEEN

KEYS = ("T0", "T1", "T2", "regular", "normal", "connected", "compact", "discrete", "indiscrete")


@dataclass(frozen=True)
class BenchSpace:
    key: str
    name: str
    definition: str
    reference: str
    props: dict

    def has(self, p):
        return self.props[p]


def _p(t0, t1, t2, reg, nor, conn, comp, disc=False, ind=False):
    return dict(zip(KEYS, (t0, t1, t2, reg, nor, conn, comp, disc, ind)))


BENCH = [
    BenchSpace("indiscreta", "ℕ indiscreto", "ℕ con i soli aperti ∅ e ℕ.",
               f"{STEEN}, Indiscrete Topology", _p(0, 0, 0, 1, 1, 1, 1, ind=True)),
    BenchSpace("discreta", "ℕ discreto", "ℕ con tutti i sottoinsiemi aperti.",
               f"{STEEN}, Countable Discrete Topology", _p(1, 1, 1, 1, 1, 0, 0, disc=True)),
    BenchSpace("cofinita", "ℕ cofinito", "Aperti: ∅ e i complementari degli insiemi finiti.",
               f"{STEEN}, Countable Finite Complement Topology; {MUNKRES}, §17", _p(1, 1, 0, 0, 0, 1, 1)),
    BenchSpace("conumerabile", "ℝ conumerabile", "Aperti: ∅ e i complementari degli insiemi numerabili.",
               f"{STEEN}, Countable Complement Topology", _p(1, 1, 0, 0, 0, 1, 0)),
    BenchSpace("punto-particolare", "ℕ con punto particolare 0", "Aperti: ∅ e i sottoinsiemi che contengono 0.",
               f"{STEEN}, Countable Particular Point Topology", _p(1, 0, 0, 0, 0, 1, 0)),
    BenchSpace("punto-escluso", "ℕ con punto escluso 0", "Aperti: ℕ e i sottoinsiemi che non contengono 0.",
               f"{STEEN}, Countable Excluded Point Topology", _p(1, 0, 0, 0, 1, 1, 1)),
    BenchSpace("reale", "ℝ euclidea", "La retta reale con la topologia dell'ordine.",
               f"{MUNKRES}, §12-§13 e §32", _p(1, 1, 1, 1, 1, 1, 0)),
    BenchSpace("razionali", "ℚ", "I razionali come sottospazio di ℝ.",
               f"{STEEN}, The Rational Numbers", _p(1, 1, 1, 1, 1, 0, 0)),
    BenchSpace("sorgenfrey", "Retta di Sorgenfrey", "ℝ con base [a, b).",
               f"{MUNKRES}, §13 e §31; {STEEN}, Right Half-Open Interval Topology", _p(1, 1, 1, 1, 1, 0, 0)),
    BenchSpace("piano-sorgenfrey", "Piano di Sorgenfrey", "Prodotto di due rette di Sorgenfrey.",
               f"{MUNKRES}, §31, Esempio 3", _p(1, 1, 1, 1, 0, 0, 0)),
    BenchSpace("k-topologia", "ℝ con K-topologia", "Base: intervalli aperti e intervalli aperti meno K = {1/n}.",
               f"{MUNKRES}, §13, §23 e §31", _p(1, 1, 1, 0, 0, 1, 0)),
    BenchSpace("pendenza-irrazionale", "Topologia della pendenza irrazionale",
               "Semipiano razionale con intorni lungo due rette di pendenza irrazionale fissata.",
               f"{STEEN}, Irrational Slope Topology", _p(1, 1, 1, 0, 0, 1, 0)),
    BenchSpace("due-cofinite", "Somma di due ℤ cofiniti", "Unione disgiunta di due copie di ℤ cofinito.",
               f"{STEEN}, Finite Complement Topology (somma topologica)", _p(1, 1, 0, 0, 0, 0, 1)),
]


def implication_counterexamples(premises, conclusion):
    return [b for b in BENCH if all(b.has(p) for p in premises) and not b.has(conclusion)]


def seed_bench(store, actor="seed:bench"):
    """Registra gli spazi del banco come oggetti noti in letteratura, collegati
    agli oggetti "Spazio P" della base di conoscenza di cui hanno la proprietà."""
    added = 0
    for b in BENCH:
        spec = {"base": "topological_space", "example": b.key}
        oid, created = store.get_or_add_object(b.name, kind="example", definition=b.definition, spec=spec,
                                               structure="spazio topologico", provenance=actor,
                                               known_properties=[p for p in KEYS if b.has(p)], actor=actor)
        if store.object(oid)["status"] == "generated":
            store.add_evidence("object", oid, "literature", "supports", reference=b.reference, method="seed",
                               details={"properties": b.props}, actor=actor)
            store.set_status("object", oid, "known_in_literature", note="banco di prova (MASTER §9)", actor=actor)
        for p in KEYS:
            target = store.object_by_spec({"base": "topological_space", "axioms": [p]})
            if target and b.has(p):
                store.relate(oid, target["id"], "is_a", provenance=actor, actor=actor)
        added += int(created)
    return added


@dataclass(frozen=True)
class BenchConstruction:
    """Un'istanza concreta di costruzione: proprietà degli argomenti e del risultato."""
    construction: str
    sources: tuple
    result: str
    result_props: dict
    explanation: str
    reference: str


def _space(key):
    return next(b for b in BENCH if b.key == key)


CONSTRUCTIONS = [
    BenchConstruction(
        "quotient", ("reale",), "Sierpiński",
        _p(1, 0, 0, 0, 1, 1, 1),
        "f: ℝ -> {0, 1}, f(x) = 1 per x > 0 e 0 altrimenti. Nel quoziente {1} è aperto (controimmagine "
        "(0, ∞)) e {0} no (controimmagine (-∞, 0]): è lo spazio di Sierpiński, T0, non T1, non regolare.",
        f"{MUNKRES}, §22 (topologia quoziente); verifica diretta"),
    BenchConstruction(
        "product", ("sorgenfrey", "sorgenfrey"), "Piano di Sorgenfrey",
        _space("piano-sorgenfrey").props,
        "Il prodotto di due rette di Sorgenfrey (normali) non è normale.",
        f"{MUNKRES}, §31, Esempio 3"),
]


def preservation_counterexamples(prop, construction):
    out = []
    for c in CONSTRUCTIONS:
        if c.construction == construction and all(_space(s).has(prop) for s in c.sources) \
                and not c.result_props[prop]:
            out.append(c)
    return out
