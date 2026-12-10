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
        "events": store.events(limit=500),
        "runs": store.runs(),
    }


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
