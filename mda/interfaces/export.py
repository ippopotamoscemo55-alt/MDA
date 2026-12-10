"""Esportazione: JSON completo e mappa HTML autonoma (nessuna dipendenza
esterna, funziona offline sul tablet)."""

import json
from pathlib import Path

from mda import config, epistemic
from mda.core.db import current_version, now

TEMPLATE = Path(__file__).with_name("map_template.html")


def snapshot(store):
    objects = store.objects()
    statements = store.statements()
    ev = {}
    for e in store.conn.execute("SELECT * FROM evidence ORDER BY id"):
        d = dict(e)
        d["details"] = json.loads(d["details"] or "{}")
        ev.setdefault(f"{d['target_type']}:{d['target_id']}", []).append(d)
    forms = {}
    for f in store.conn.execute("SELECT * FROM formalizations ORDER BY id"):
        d = dict(f)
        key = f"object:{d['object_id']}" if d["object_id"] else f"statement:{d['statement_id']}"
        forms.setdefault(key, []).append(d)
    hist = {}
    for h in store.conn.execute("SELECT * FROM status_history ORDER BY id"):
        d = dict(h)
        hist.setdefault(f"{d['target_type']}:{d['target_id']}", []).append(d)
    links = {}
    for l in store.conn.execute(
            """SELECT k.target_type, k.target_id, k.relevance, l.title, l.url, l.year FROM literature_links k
               JOIN literature l ON l.id=k.literature_id ORDER BY k.relevance DESC"""):
        d = dict(l)
        links.setdefault(f"{d['target_type']}:{d['target_id']}", []).append(d)
    return {
        "generated_at": now(),
        "schema_version": current_version(store.conn),
        "labels": {"object": epistemic.OBJECT_STATUSES, "statement": epistemic.STATEMENT_STATUSES,
                   "evidence": epistemic.EVIDENCE_KINDS},
        "objects": objects,
        "statements": statements,
        "relations": store.relations(),
        "derivations": store.derivations(),
        "transformations": store.transformations(),
        "evidence": ev,
        "formalizations": forms,
        "history": hist,
        "literature": links,
        "rete_links": _rete_links_by_target(store),
        "events": store.events(limit=500),
        "runs": store.runs(),
    }


def _rete_links_by_target(store):
    out = {}
    try:
        rows = store.conn.execute("SELECT l.node_id, l.target_type, l.target_id, l.kind, n.titolo FROM rete_links l "
                                  "JOIN rete_nodes n ON n.id=l.node_id ORDER BY l.node_id").fetchall()
    except Exception:  # database senza rete (schema < 4)
        return out
    for r in rows:
        out.setdefault(f"{r['target_type']}:{r['target_id']}", []).append(
            {"node": r["node_id"], "kind": r["kind"], "titolo": r["titolo"]})
    return out


def export_json(store, out=None):
    out = Path(out) if out else config.exports_dir() / "mda.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(snapshot(store), ensure_ascii=False, indent=1, default=str), encoding="utf-8")
    return out


def export_html(store, out=None):
    out = Path(out) if out else config.exports_dir() / "map.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(snapshot(store), ensure_ascii=False, default=str).replace("</", "<\\/")
    html = TEMPLATE.read_text(encoding="utf-8").replace("/*__MDA_DATA__*/null", data)
    out.write_text(html, encoding="utf-8")
    return out


RETE_TEMPLATE = Path(__file__).with_name("rete_template.html")
RETE_FIELDS = ("id", "radice", "genitore", "mossa", "var", "livello", "autore", "variante", "titolo", "cambio",
               "dopo", "definizione", "esito", "motivo", "prova", "ritorno", "stato", "letteratura", "prossima")


def rete_snapshot(store):
    from mda.rete.schema import ESITI, MOSSE, STATI
    c = store.conn
    ponti, storia, mda_links = {}, {}, {}
    for r in c.execute("""SELECT l.node_id, l.kind, l.reviewed, l.target_type, l.target_id,
                          COALESCE(o.name, t.name) AS name FROM rete_links l
                          LEFT JOIN objects o ON l.target_type='object' AND o.id=l.target_id
                          LEFT JOIN transformations t ON l.target_type='transformation' AND t.id=l.target_id
                          ORDER BY l.id"""):
        mda_links.setdefault(r["node_id"], []).append(dict(r))
    for s, t in c.execute("SELECT source_id, target_id FROM rete_ponti ORDER BY source_id, target_id"):
        ponti.setdefault(s, []).append(t)
    for r in c.execute("SELECT node_id, old_stato, new_stato, autore, nota, da, source FROM rete_state_changes "
                       "ORDER BY id"):
        storia.setdefault(r["node_id"], []).append(dict(r))
    nodes = []
    for r in c.execute(f"SELECT {', '.join(RETE_FIELDS)}, extra FROM rete_nodes ORDER BY id"):
        d = {k: r[k] for k in RETE_FIELDS if r[k] not in (None, "")}
        extra = json.loads(r["extra"] or "{}")
        for k in ("fonte", "zona", "zona_nome", "ricostruito"):
            if extra.get(k) not in (None, "", False):
                d[k] = extra[k]
        if r["id"] in ponti:
            d["ponti"] = ponti[r["id"]]
        if r["id"] in storia:
            d["storia"] = storia[r["id"]]
        if r["id"] in mda_links:
            d["mda"] = mda_links[r["id"]]
        nodes.append(d)
    return {
        "generated_at": now(),
        "radici": [dict(r) for r in c.execute("SELECT code, name, definition FROM rete_roots ORDER BY rowid")],
        "mosse": MOSSE, "esiti": ESITI, "stati": list(STATI),
        "nodi": nodes,
        "compiti": [dict(r) for r in c.execute("SELECT id, agente, titolo, descrizione, accettazione, stato, priorita "
                                               "FROM rete_compiti ORDER BY id")],
    }


def export_rete_html(store, out=None):
    out = Path(out) if out else config.exports_dir() / "rete.html"
    out.parent.mkdir(parents=True, exist_ok=True)
    data = json.dumps(rete_snapshot(store), ensure_ascii=False, default=str).replace("</", "<\\/")
    out.write_text(RETE_TEMPLATE.read_text(encoding="utf-8").replace("/*__RETE_DATA__*/null", data), encoding="utf-8")
    return out
