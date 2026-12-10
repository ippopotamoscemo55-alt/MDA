"""Motore di esplorazione sistematica.

Niente generazione casuale: ogni candidato nasce da una trasformazione
registrata applicata a un oggetto esistente, con parametri espliciti, dentro
una "run" che ne conserva i parametri. Rieseguire una run con gli stessi
parametri non crea duplicati.

Famiglie implementate:
  * reticolo degli assiomi: aggiunta di assiomi (restrizione) a partire da
    una classe di spazi; le classi equivalenti a meno di implicazioni note
    vengono riconosciute e non duplicate;
  * congetture di preservazione: proprietà P × costruzione C;
  * congetture di implicazione: P => Q.
"""

from itertools import combinations

from mda.topology import kb
from mda.topology.finite import CONSTRUCTIONS, PROPERTIES, has, spaces_up_to
from mda.verification.entailment import normalize_axioms

DEFAULT_AXIOMS = ("T0", "T1", "T2", "regular", "normal", "connected", "compact")
DEFAULT_PROPERTIES = ("T0", "T1", "T2", "regular", "normal", "connected", "discrete", "indiscrete")


def axioms_name(axioms):
    if not axioms:
        return "Spazio topologico"
    return "Spazio " + ", ".join(PROPERTIES[a].name for a in axioms)


def finite_examples(axioms, max_n=4, min_points=2, limit=3):
    out = []
    for s in spaces_up_to(max_n, min_n=min_points):
        if all(has(s, a) for a in axioms):
            out.append(s.describe())
            if len(out) >= limit:
                break
    return out


def explore_axiom_lattice(store, depth=2, axioms=DEFAULT_AXIOMS, max_n=4, actor="agent:explorer"):
    params = {"family": "axiom_lattice", "depth": depth, "axioms": list(axioms), "max_n": max_n}
    run = store.start_run("explore", params)
    created, reused, collapsed = [], [], []
    base = store.object_by_spec(kb.BASE_SPEC)
    if base is None:
        raise RuntimeError("manca l'oggetto 'Spazio topologico': eseguire prima il seed")

    frontier = {(): base["id"]}
    for level in range(1, depth + 1):
        nxt = {}
        for parent_axioms, parent_id in frontier.items():
            for a in axioms:
                if a in parent_axioms:
                    continue
                raw = sorted(set(parent_axioms) | {a})
                norm = normalize_axioms(store, raw)
                if norm != raw:
                    collapsed.append({"axioms": raw, "equivalent_to": norm})
                spec = {"base": "topological_space", "axioms": norm}
                param = {"axiom": a}
                if store.find_derivation("add_axiom", [parent_id], param):
                    existing = store.object_by_spec(spec)
                    if existing:
                        nxt[tuple(norm)] = existing["id"]
                    continue
                obj = store.object_by_spec(spec)
                if obj is None:
                    examples = finite_examples(norm, max_n)
                    to_check = [f"preservazione per {c.name}" for c in CONSTRUCTIONS.values()]
                    if not examples:
                        to_check.insert(0, f"esistenza di esempi non banali (nessuno finito con 2..{max_n} punti)")
                    oid = store.add_object(
                        axioms_name(norm), "structure",
                        definition="Spazio topologico che soddisfa: " + ", ".join(PROPERTIES[x].name for x in norm),
                        structure="spazio topologico", hypotheses=[PROPERTIES[x].name for x in norm],
                        known_properties=sorted(norm), properties_to_check=to_check, spec=spec,
                        provenance=f"run:{run}", actor=actor)
                    store.log("finite_examples", "object", oid, {"examples": examples, "max_n": max_n}, actor)
                    created.append(oid)
                else:
                    oid = obj["id"]
                    reused.append(oid)
                store.record_derivation("add_axiom", [parent_id], oid, param, run_id=run,
                                        note=f"livello {level}", actor=actor)
                if oid != parent_id:
                    store.relate(oid, parent_id, "is_a", provenance=f"run:{run}", actor=actor)
                nxt[tuple(norm)] = oid
        frontier = nxt
    summary = {"created": len(created), "reused": len(reused), "collapsed": collapsed}
    store.finish_run(run, summary)
    return {"run": run, **summary, "created_ids": created}


def generate_conjectures(store, properties=DEFAULT_PROPERTIES, constructions=tuple(CONSTRUCTIONS),
                         implications=True, actor="agent:explorer"):
    params = {"family": "conjectures", "properties": list(properties),
              "constructions": list(constructions), "implications": implications}
    run = store.start_run("conjectures", params)
    new, existing = [], []

    def add(form):
        sid, created = store.get_or_add_statement(
            kb.statement_text(form), form=form, scope="general", status="conjecture",
            subject_id=kb.subject_for(store, form),
            provenance=f"run:{run}", run_id=run, actor=actor)
        (new if created else existing).append(sid)
        if not created:
            subject = kb.subject_for(store, form)
            if subject and store.statement(sid)["subject_id"] is None:
                store.set_statement_subject(sid, subject, actor=actor)

    for p in properties:
        for c in constructions:
            add({"type": "preservation", "property": p, "construction": c})
    if implications:
        for p, q in combinations(properties, 2):
            add({"type": "implication", "premises": [p], "conclusion": q})
            add({"type": "implication", "premises": [q], "conclusion": p})
    summary = {"new": len(new), "already_present": len(existing)}
    store.finish_run(run, summary)
    return {"run": run, **summary, "new_ids": new}
