"""Confronto riproducibile di proprietà topologiche. Nessuna promozione di stato."""
import hashlib
import json
from collections import Counter
from itertools import permutations
from pathlib import Path

from mda.topology import bench, finite, kb

# Le varianti si ottengono aggiungendo T0 o T1 alla condizione di partenza.
BASE = ("T0", "T1", "T2", "regular", "normal", "compact", "discrete")
FORMS = {k: (k,) for k in BASE}
for root, stem in (("regular", "R"), ("normal", "N")):
    for axiom in ("T0", "T1"):
        FORMS[stem + axiom[-1]] = (root, axiom)

LABELS = dict(T0="T₀", T1="T₁", T2="T₂", regular="Reg", normal="Nor",
              compact="Cpt", discrete="Dis", R0="Reg₀", R1="T₃", N0="Nor₀", N1="T₄")
DEFS = dict(T0="Un aperto distingue ogni coppia di punti distinti.",
            T1="Ogni singoletto è chiuso.",
            T2="Punti distinti ammettono intorni aperti disgiunti.",
            regular="Un punto e un chiuso che non lo contiene si separano con aperti disgiunti.",
            normal="Due chiusi disgiunti si separano con aperti disgiunti.",
            compact="Ogni ricoprimento aperto ammette un sottoricoprimento finito.",
            discrete="Ogni sottoinsieme è aperto.")
# Risultati locali. Compattezza = proprietà dei ricoprimenti, senza Hausdorff.
INTERVAL = bench.BenchSpace(
    "interval", "[0, 1] euclideo",
    "È compatto per Heine–Borel. La metrica dà Hausdorff. La compattezza con Hausdorff implica regolarità e normalità. Ogni intorno di 0 contiene punti positivi, quindi non è discreto.",
    "Argomento diretto su [0, 1], topologia indotta da ℝ.",
    dict(T0=True, T1=True, T2=True, regular=True, normal=True, compact=True,
         discrete=False, connected=True, indiscrete=False))
CATALOG = (*bench.BENCH, INTERVAL)
COMPACT_RULES = [
    (("compact", "T2"), "regular",
     "Dato x fuori dal chiuso F, per ogni y in F scegli aperti disgiunti Uᵧ e Vᵧ intorno a x e y. F è compatto, quindi bastano finiti Vᵧ per ricoprirlo. L’intersezione dei corrispondenti Uᵧ e l’unione dei Vᵧ separano x e F. Se F è vuoto usa X e ∅."),
    (("compact", "regular"), "normal",
     "Per chiusi disgiunti A e B, separa ogni punto a di A da B con aperti disgiunti Uₐ e Vₐ. A è compatto, dunque una famiglia finita di Uₐ lo ricopre. L’unione di questi Uₐ e l’intersezione dei rispettivi Vₐ separano A e B. Se A è vuoto usa ∅ e X. Non occorre T₁."),
]
RULES = [
    (("regular", "T0"), "T2", "Un aperto distingue i due punti. Separare il punto interno dal complementare chiuso."),
    (("normal", "T1"), "regular", "Il singoletto esterno al chiuso è chiuso. Applicare la normalità ai due chiusi."),
]
for f, truth, ref in kb.KNOWN_RESULTS:
    if truth and f["type"] == "implication" and set(f["premises"] + [f["conclusion"]]) <= set(BASE):
        RULES.append((tuple(f["premises"]), f["conclusion"], ref))


RULES.extend(COMPACT_RULES)


def closure(source):
    known = set(FORMS[source])
    steps = []
    while True:
        before = len(known)
        for premises, conclusion, reason in RULES:
            if conclusion not in known and known.issuperset(premises):
                known.add(conclusion)
                steps.append((premises, conclusion, reason))
        if len(known) == before:
            return known, steps


def explain(source, target):
    known, steps = closure(source)
    need = set(FORMS[target])
    if not known.issuperset(need):
        return []
    proof = []
    for premises, conclusion, reason in reversed(steps):
        if conclusion in need:
            need.update(premises)
            proof.append(" + ".join(LABELS[p] for p in premises) + " ⇒ " + LABELS[conclusion] + " · " + reason)
    return proof[::-1] or ["Segue dalla definizione per eliminazione di una congiunzione."]


def profile(values):
    return {k for k, atoms in FORMS.items() if all(values[p] for p in atoms)}


def analyze(limit):
    if type(limit) is not int or not 1 <= limit <= 5:
        raise ValueError("limite ammesso da 1 a 5")
    counts = []
    samples = []
    for n in range(limit + 1):
        spaces = finite.topologies_up_to_homeomorphism(n)
        counts.append(len(spaces))
        for space in spaces:
            samples.append((profile({k: finite.has(space, k) for k in BASE}), space))
    catalog = [(profile(b.props), b) for b in CATALOG]
    rows = []
    for a, b in permutations(FORMS, 2):
        hit = next((s for props, s in samples if a in props and b not in props), None)
        examples = [x for props, x in catalog if a in props and b not in props]
        proof = explain(a, b)
        status = ("conflict" if proof and (hit is not None or examples) else
                  "finite" if hit is not None else "catalog" if examples else
                  "deduced" if proof else "pending")
        rows.append(dict(a=a, b=b, status=status, steps=proof,
                         witness=hit.describe() if hit is not None else None,
                         examples=[x.key for x in examples]))
    # Un rappresentante minimo per ogni profilo basta per le congiunzioni.
    representatives = {}
    for props, space in samples:
        key = tuple(k for k in BASE if k in props)
        if key not in representatives:
            representatives[key] = space.describe()
    from mda.exploration.variations import explore
    from mda.exploration.conjunctions import audit
    experiments = audit(BASE, RULES, COMPACT_RULES, list(map(set, representatives)),
                        {s.key: props for props, s in catalog})
    return dict(experiments=experiments, version=2, rules=RULES, variations=explore([s for _, s in samples]),
                profiles=[dict(atoms=k, witness=v) for k, v in representatives.items()],
                counts=counts, labels=LABELS, forms=FORMS, definitions=DEFS,
                catalog={x.key:dict(name=x.name, definition=x.definition, reference=x.reference,
                                    props=x.props) for _, x in catalog},
                rows=rows, totals=dict(Counter(r["status"] for r in rows)))


def run(store, limit, directory):
    from mda.exploration.preservation_notes import notes
    report = analyze(limit)
    report["notes"] = notes(store)
    raw = json.dumps(report, ensure_ascii=False, indent=2)
    digest = hashlib.sha256(raw.encode()).hexdigest()
    template = Path(__file__).parents[1].joinpath("interfaces/separation.html").read_text(encoding="utf-8")
    page = template.replace("/*DATA*/", raw.replace("<", r"\u003c"))
    folder = Path(directory) / (digest[:16] + "-" + hashlib.sha256(template.encode()).hexdigest()[:8])
    folder.mkdir(parents=True, exist_ok=True)
    for name, content in (("lab.json", raw), ("index.html", page)):
        path = folder / name
        if path.exists() and path.read_text(encoding="utf-8") != content:
            raise ValueError(f"File diverso già esistente: {path}")
        if not path.exists():
            path.write_text(content, encoding="utf-8")
    rid = store.start_run("separation_lab", {"max_n": limit, "version": report["version"]})
    summary = dict(sha256=digest, counts=report["counts"], totals=report["totals"],
                   notes=len(report["notes"]), experiments=report["experiments"]["totals"],
                   variants=len(report["variations"]["formulas"]), html=str(folder / "index.html"))
    store.finish_run(rid, summary)
    return dict(run=rid, **summary)
