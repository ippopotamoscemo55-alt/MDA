"""Importazione dei rientri (array JSON del MASTER, §5-§6) e consultazione della rete.

Regole applicate:
  * un nodo con errori non entra (MASTER §11.5); il motivo è nel rapporto;
  * se due nodi hanno lo stesso id entra il primo, il secondo è scartato;
  * un nodo passa a "verificato" solo per op "stato" di un autore diverso
    dall'autore del nodo (MASTER §10 e LEGGIMI, punto 5);
  * ogni scrittura produce un evento; ogni importazione è registrata con lo
    SHA-256 del file, così reimportare lo stesso file non duplica nulla.
"""

import hashlib
import json
import re

from mda.core.db import dumps, now, transaction
from mda.rete.schema import GENITORE_RE, validate_node, validate_op

NODE_FIELDS = ("genitore", "mossa", "var", "autore", "variante", "titolo", "cambio", "dopo",
               "definizione", "esito", "motivo", "prova", "ritorno", "stato", "letteratura", "prossima")


def parse_rientro(text):
    """JSON tollerante: rimuove BOM, righe di commento // in testa e il markdown di
    escape che Drive aggiunge talvolta (\\[ \\] \\_)."""
    text = text.lstrip("\ufeff")
    lines = [l for l in text.splitlines() if not l.strip().startswith("//")]
    text = "\n".join(lines).strip()
    try:
        data = json.loads(text)
    except json.JSONDecodeError:
        text = re.sub(r"\\([\[\]_])", r"\1", text)
        try:
            data = json.loads(text)
        except json.JSONDecodeError:
            # più array concatenati nello stesso file, come nel blocco rientri dell'HTML
            from mda.rete.html_extract import scan_blocks
            blocks, errors = scan_blocks(text)
            if errors or not blocks:
                raise
            data = [item for b in blocks for item in b["items"]]
    if isinstance(data, dict):
        data = [data]
    if not isinstance(data, list):
        raise ValueError("il rientro deve essere un array JSON")
    return data


def roots(store):
    rows = store.conn.execute("SELECT code FROM rete_roots WHERE provisional = 0").fetchall()
    return {r[0] for r in rows} or None


def node(store, nid):
    row = store.conn.execute("SELECT * FROM rete_nodes WHERE id=?", (nid,)).fetchone()
    if row is None:
        return None
    d = dict(row)
    d["extra"] = json.loads(d["extra"])
    d["ponti"] = [r[0] for r in store.conn.execute(
        "SELECT target_id FROM rete_ponti WHERE source_id=? ORDER BY target_id", (nid,))]
    d["ponti_entranti"] = [r[0] for r in store.conn.execute(
        "SELECT source_id FROM rete_ponti WHERE target_id=? ORDER BY source_id", (nid,))]
    d["storia"] = [dict(r) for r in store.conn.execute(
        "SELECT * FROM rete_state_changes WHERE node_id=? ORDER BY id", (nid,))]
    return d


def ensure_root(store, code, source, provisional=True, name=None, definition=None):
    store.conn.execute(
        "INSERT OR IGNORE INTO rete_roots (code, name, definition, provisional, source, created_at) "
        "VALUES (?,?,?,?,?,?)", (code, name, definition, int(provisional), source, now()))


def insert_node(store, n, source, livello="variazione", actor=None):
    extra = {k: v for k, v in n.items() if k not in NODE_FIELDS + ("id", "radice", "ponti", "op")}
    ts = now()
    store.conn.execute(
        f"""INSERT INTO rete_nodes (id, radice, livello, {', '.join(NODE_FIELDS)}, extra, source,
            created_at, updated_at) VALUES (?,?,?,{', '.join('?' * len(NODE_FIELDS))},?,?,?,?)""",
        (n["id"], n["radice"], livello, *[n.get(f) for f in NODE_FIELDS[:-3]],
         n.get("stato") or "proposto", n.get("letteratura"), n.get("prossima"),
         dumps(extra), source, ts, ts))
    for p in n.get("ponti") or []:
        store.conn.execute("INSERT OR IGNORE INTO rete_ponti VALUES (?,?)", (n["id"], p))
    store.log("rete_add_node", "rete_node", None, {"id": n["id"], "source": source},
              actor=actor or f"rete:{n.get('autore') or 'base'}")


def _apply_op(store, op, source):
    target = node(store, op["id"]) if op["op"] != "compito" else None
    if op["op"] == "compito":
        store.conn.execute(
            """INSERT INTO rete_compiti (id, agente, titolo, descrizione, accettazione, stato, priorita, source,
               updated_at) VALUES (?,?,?,?,?,?,?,?,?)
               ON CONFLICT(id) DO UPDATE SET agente=excluded.agente, titolo=excluded.titolo,
               descrizione=excluded.descrizione, accettazione=excluded.accettazione, stato=excluded.stato,
               priorita=excluded.priorita, source=excluded.source, updated_at=excluded.updated_at""",
            (op["id"], op.get("agente"), op["titolo"], op.get("desc"), op.get("acc"), op.get("stato"),
             op.get("prio"), source, now()))
        store.log("rete_compito", "rete_compito", None, {"id": op["id"]}, actor=f"rete:{op.get('agente') or '?'}")
        return None
    if target is None:
        return f"nodo {op['id']} non presente"
    new = op["stato"] if op["op"] == "stato" else "chiuso"
    if op["op"] == "stato" and new == "verificato" and op["autore"] == target["autore"]:
        return f"{op['autore']} non può verificare un proprio nodo ({op['id']})"
    if op["op"] == "chiude" and op.get("da") and not node(store, op["da"]):
        return f"op chiude: il nodo che chiude ({op['da']}) non è presente"
    if target["stato"] == new:
        return f"{op['id']} è già '{new}'"
    store.conn.execute("UPDATE rete_nodes SET stato=?, updated_at=? WHERE id=?", (new, now(), op["id"]))
    store.conn.execute(
        """INSERT INTO rete_state_changes (node_id, old_stato, new_stato, autore, nota, da, source, created_at)
           VALUES (?,?,?,?,?,?,?,?)""",
        (op["id"], target["stato"], new, op["autore"], op.get("nota"), op.get("da"), source, now()))
    store.log("rete_set_stato", "rete_node", None,
              {"id": op["id"], "old": target["stato"], "new": new, "autore": op["autore"]},
              actor=f"rete:{op['autore']}")
    return None


def import_items(store, items, source, dry_run=False):
    """Valida e applica un array di nodi e operazioni. Restituisce il rapporto."""
    report = {"source": source, "accepted": [], "rejected": [], "warnings": []}
    known_roots = roots(store)
    if known_roots is None:
        report["warnings"].append("rete base non importata: radici e genitori non verificabili")
    existing = {r[0] for r in store.conn.execute("SELECT id FROM rete_nodes")}
    seen = set()
    with transaction(store.conn):
        for i, item in enumerate(items):
            label = item.get("id", f"#{i}") if isinstance(item, dict) else f"#{i}"
            if not isinstance(item, dict):
                report["rejected"].append({"item": label, "errors": ["elemento non è un oggetto JSON"]})
                continue
            if "op" in item:
                errs = validate_op(item)
                if not errs:
                    e = _apply_op(store, item, source)
                    errs = [e] if e else []
                (report["rejected"].append({"item": f"op {item.get('op')} {label}", "errors": errs})
                 if errs else report["accepted"].append(f"op {item['op']} {label}"))
                continue
            errs = validate_node(item, known_roots, existing | seen)
            if not errs:
                gm = GENITORE_RE.match(item["genitore"])
                if known_roots is not None and not store.conn.execute(
                        "SELECT 1 FROM rete_nodes WHERE id=?", (item["genitore"],)).fetchone():
                    errs.append(f"genitore {item['genitore']} non presente nella rete")
                elif known_roots is None and gm:
                    report["warnings"].append(f"{item['id']}: radice {item['radice']} registrata come provvisoria")
            if errs:
                report["rejected"].append({"item": label, "errors": errs})
                continue
            if known_roots is None:
                ensure_root(store, item["radice"], source, provisional=True)
            insert_node(store, item, source)
            seen.add(item["id"])
            report["accepted"].append(item["id"])
        missing = sorted({p for i in items if isinstance(i, dict) and i.get("id") in seen
                          for p in (i.get("ponti") or [])} - existing - seen)
        if missing:
            report["warnings"].append(f"ponti verso nodi non presenti: {', '.join(missing)}")
        if dry_run:
            raise _DryRun(report)
    return report


class _DryRun(Exception):
    def __init__(self, report):
        self.report = report


def import_file(store, path, dry_run=False, force=False):
    raw = open(path, "rb").read()
    digest = hashlib.sha256(raw).hexdigest()
    if not dry_run and not force and store.conn.execute("SELECT 1 FROM rete_imports WHERE sha256=?", (digest,)).fetchone():
        return {"source": str(path), "skipped": "file già importato", "accepted": [], "rejected": [], "warnings": []}
    items = parse_rientro(raw.decode("utf-8"))
    try:
        report = import_items(store, items, str(path).rsplit("/", 1)[-1], dry_run=dry_run)
    except _DryRun as d:
        d.report["dry_run"] = True
        return d.report
    with transaction(store.conn):
        store.conn.execute(
            "INSERT INTO rete_imports (source, sha256, accepted, rejected, report, imported_at) VALUES (?,?,?,?,?,?)",
            (report["source"], digest, len(report["accepted"]), len(report["rejected"]), dumps(report), now()))
    return report


def import_base(store, data, source):
    """Rete base esportata dall'HTML: {"radici": [...], "nodi": [...]} con livelli
    radice/mossa/bersaglio. Non applica la regola var ≥ 20."""
    with transaction(store.conn):
        for r in data.get("radici", []):
            ensure_root(store, r["code"], source, provisional=False, name=r.get("name"),
                        definition=r.get("definition"))
            store.conn.execute("UPDATE rete_roots SET provisional=0, name=COALESCE(?, name), "
                               "definition=COALESCE(?, definition) WHERE code=?",
                               (r.get("name"), r.get("definition"), r["code"]))
        n_new = 0
        for n in data.get("nodi", []):
            if store.conn.execute("SELECT 1 FROM rete_nodes WHERE id=?", (n["id"],)).fetchone():
                continue
            insert_node(store, n, source, livello=n.get("livello", "variazione"), actor="rete:base")
            n_new += 1
    return {"radici": len(data.get("radici", [])), "nodi_nuovi": n_new}


def stats(store):
    c = store.conn
    return {
        "radici": c.execute("SELECT COUNT(*) FROM rete_roots WHERE provisional=0").fetchone()[0],
        "radici_provvisorie": c.execute("SELECT COUNT(*) FROM rete_roots WHERE provisional=1").fetchone()[0],
        "nodi": c.execute("SELECT COUNT(*) FROM rete_nodes").fetchone()[0],
        "per_livello": dict(c.execute("SELECT livello, COUNT(*) FROM rete_nodes GROUP BY livello").fetchall()),
        "per_esito": dict(c.execute("SELECT esito, COUNT(*) FROM rete_nodes WHERE esito IS NOT NULL "
                                    "GROUP BY esito").fetchall()),
        "per_stato": dict(c.execute("SELECT stato, COUNT(*) FROM rete_nodes GROUP BY stato").fetchall()),
        "ponti": c.execute("SELECT COUNT(*) FROM rete_ponti").fetchone()[0],
        "ponti_pendenti": c.execute("SELECT COUNT(*) FROM rete_ponti p LEFT JOIN rete_nodes n ON n.id=p.target_id "
                                    "WHERE n.id IS NULL").fetchone()[0],
        "compiti": c.execute("SELECT COUNT(*) FROM rete_compiti").fetchone()[0],
        "importazioni": c.execute("SELECT COUNT(*) FROM rete_imports").fetchone()[0],
    }


def next_free_id(store, genitore):
    """Primo numero V libero da 20 in su sotto un genitore (MASTER §5)."""
    used = {int(r[0].rsplit("-V", 1)[1]) for r in store.conn.execute(
        "SELECT id FROM rete_nodes WHERE genitore=?", (genitore,)) if "-V" in r[0]}
    v = 20
    while v in used:
        v += 1
    return f"{genitore}-V{v}"


def export_nodes(store, autore=None):
    """Nodi nel formato del MASTER §5 (per consegna o confronto con l'HTML)."""
    q, args = "SELECT id FROM rete_nodes WHERE livello='variazione'", []
    if autore:
        q += " AND autore=?"
        args.append(autore)
    out = []
    for (nid,) in store.conn.execute(q + " ORDER BY id", args).fetchall():
        n = node(store, nid)
        d = {"id": n["id"], "radice": n["radice"]}
        for f in NODE_FIELDS:
            if n[f] not in (None, ""):
                d[f] = n[f]
        if n["ponti"]:
            d["ponti"] = n["ponti"]
        d.update(n["extra"])
        out.append(d)
    return out
