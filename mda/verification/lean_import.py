"""Importa nel database gli esiti del controllo Lean + Mathlib di GitHub Actions.

Il rapporto arriva dal registro del job (riga MDA-LEAN-REPORT di lean_ci).
Ogni prova viene ricontrollata contro il modello `mda lean ID` dell'enunciato
attuale e contro gli assiomi ammessi. Diventano `proved` solo le prove nel
sottoinsieme automatico di `lean.verify_proof` (infer_instance). Le prove
manuali ricevono un'evidenza Lean senza cambio di stato, a meno di una
revisione dichiarata esplicitamente con `reviewed`.
"""
import json

from mda.verification import lean, lean_ci

ACTOR = "lean:github-actions"


def parse_log(text):
    for line in text.splitlines():
        i = line.find(lean_ci.MARK)
        if i >= 0:
            return json.loads(line[i + len(lean_ci.MARK):])
    raise ValueError("rapporto MDA-LEAN-REPORT assente nel registro")


def expected_source(store, sid, tactic):
    st = store.statement(sid)
    template = lean.HEADER + lean.render_statement(st["form"], f"mda_statement_{sid}")
    prefix = template.removesuffix("  sorry\n")
    return (lean.HEADER + prefix[len(lean.HEADER):] + lean_ci.indent(tactic)
            + f"\n#print axioms mda_statement_{sid}\n")


def plan(store, report, reviewed=()):
    """Elenco delle azioni, senza scrivere. Solleva ValueError se il rapporto non è affidabile."""
    if not report.get("bench_ok"):
        raise ValueError("banco di controllo non valido nel rapporto")
    env = report.get("environment") or {}
    if not (env.get("github_run_id") and env.get("github_sha") and env.get("lean")):
        raise ValueError("provenienza incompleta: servono run, commit e versione di Lean")
    actions = []
    for entry in report["statements"]:
        sid = entry["id"]
        hit = next((t for t in entry["tries"] if t.get("accepted")), None)
        if hit is None:
            continue
        if hit["source"] != expected_source(store, sid, hit["tactic"]):
            raise ValueError(f"#{sid}: il sorgente non coincide con l'enunciato attuale")
        if not set(hit.get("axioms") or []) <= lean_ci.STANDARD_AXIOMS or hit.get("axioms") is None:
            raise ValueError(f"#{sid}: assiomi non ammessi {hit.get('axioms')}")
        automatic = hit["tactic"] in lean_ci.AUTOMATIC
        promote = (automatic or sid in reviewed) and store.statement(sid)["status"] in (
            "hypothesis", "conjecture", "verified")
        actions.append(dict(id=sid, tactic=hit["tactic"], axioms=hit["axioms"], automatic=automatic,
                            promote=promote, source=hit["source"]))
    return actions


def apply(store, report, reviewed=()):
    env = report["environment"]
    method = (f"{env['lean']} · Mathlib {env.get('mathlib')} · GitHub Actions "
              f"{env.get('github_repository')} run {env['github_run_id']} commit {env['github_sha']}")
    actions = plan(store, report, reviewed)
    for a in actions:
        if any(e["kind"] == "lean_proof" and (e["details"] or {}).get("run") == env["github_run_id"]
               for e in store.evidence("statement", a["id"])):
            a["skipped"] = "già importato"
            continue
        store.add_evidence("statement", a["id"], "lean_proof", "supports", method=method,
                           details=dict(run=env["github_run_id"], commit=env["github_sha"],
                                        tactic=a["tactic"], axioms=a["axioms"], source=a["source"],
                                        automatic=a["automatic"], reviewed=a["id"] in reviewed),
                           actor=ACTOR)
        if a["promote"]:
            note = ("prova Lean 4 + Mathlib accettata (infer_instance)" if a["automatic"]
                    else "prova Lean 4 + Mathlib manuale, revisionata")
            store.set_status("statement", a["id"], "proved", note=note, actor=ACTOR)
    return actions
