"""Importazione della rete completa dall'HTML "rete-variazioni.html".

L'HTML contiene due blocchi <script type="application/json">:
  * "dati": la rete base (radici, mosse, primo livello, varianti, checkpoint,
    compiti, chiusi);
  * "rientri": gli array JSON consegnati dagli agenti, ciascuno preceduto da
    una riga di commento "// autore data".

Le regole replicano quelle della pagina (buildBase, normalize, checkNode,
applyOp), così il database contiene gli stessi nodi che la pagina mostra:
  * gli errori di checkNode scartano il nodo, gli avvisi no (var < 20,
    autore mancante, ...);
  * l'autore mancante si ricava dall'etichetta del blocco;
  * un id già presente o ripetuto è scartato: entra il primo.
In più vale la regola del MASTER §10: un autore non verifica un proprio nodo.
I rientri nuovi, consegnati come file, passano invece dal validatore stretto
di schema.py (importer.import_file).
"""

import hashlib
import json
import re

from mda.core.db import dumps, now, transaction
from mda.rete.importer import _apply_op, ensure_root, insert_node, node
from mda.rete.schema import ESITI, MOSSE, STATI

ID_RE = re.compile(r"^[A-Z0-9]+-M\d{1,2}-V\d{1,3}$")


def _script_block(html, block_id):
    m = re.search(r'<script type="application/json" id="%s">' % re.escape(block_id), html)
    if not m:
        return None
    end = html.find("</script>", m.end())
    return html[m.end():end]


def extract(html):
    """Restituisce (dati, testo dei rientri)."""
    dati = _script_block(html, "dati")
    if dati is None:
        raise ValueError('blocco <script id="dati"> non trovato')
    return json.loads(dati), _script_block(html, "rientri") or ""


def scan_blocks(txt):
    """Porta Python di scanBlocks: righe "//" danno l'etichetta, ogni valore
    JSON di primo livello è un blocco."""
    blocks, errors, label, i, n = [], [], "", 0, len(txt)
    while i < n:
        c = txt[i]
        if c == "/" and txt.startswith("//", i):
            e = txt.find("\n", i)
            e = n if e < 0 else e
            label = txt[i + 2:e].strip()
            i = e
            continue
        if c in "[{":
            depth, in_s, j = 0, False, i
            while j < n:
                ch = txt[j]
                if in_s:
                    if ch == "\\":
                        j += 1
                    elif ch == '"':
                        in_s = False
                elif ch == '"':
                    in_s = True
                elif ch in "[{":
                    depth += 1
                elif ch in "]}":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            chunk = txt[i:j + 1]
            try:
                v = json.loads(chunk)
                blocks.append({"label": label, "items": v if isinstance(v, list) else [v]})
            except json.JSONDecodeError as err:
                errors.append({"label": label, "errore": str(err)})
            i = j + 1
            continue
        i += 1
    return blocks, errors


def _parent_of(nid):
    return re.sub(r"-V\d+$", "", str(nid))


def normalize(r, label):
    n = dict(r)
    p = n.get("ponti")
    if isinstance(p, str):
        n["ponti"] = [x for x in re.split(r"[\s,;]+", p) if x]
    elif not isinstance(p, list):
        n["ponti"] = [p] if p else []
    if isinstance(n.get("var"), str) and n["var"].isdigit():
        n["var"] = int(n["var"])
    if not n.get("autore") and label:
        n["autore"] = label.split()[0].lower()
    nid = str(n.get("id") or "")
    if not n.get("genitore") and nid:
        n["genitore"] = _parent_of(nid)
    if not n.get("radice") and nid:
        n["radice"] = nid.split("-")[0]
    if not n.get("mossa") and n.get("genitore"):
        parts = str(n["genitore"]).split("-")
        n["mossa"] = parts[1] if len(parts) > 1 else None
    n["ritorno"] = n.get("ritorno") or None
    n["stato"] = n.get("stato") or "proposto"
    n["fonte"] = n.get("fonte") or label or "rientro"
    return n


def check(n, roots, known, pending):
    """Porta di checkNode: (errori, avvisi)."""
    e, w = [], []
    nid = str(n.get("id") or "")
    if not ID_RE.match(nid):
        e.append("id non nel formato RADICE-Mx-Vy")
    if n.get("radice") not in roots:
        e.append(f"radice {n.get('radice')} inesistente")
    if nid in known:
        e.append("id già presente nella rete")
    if nid in pending:
        e.append("id ripetuto nello stesso rientro")
    if n.get("genitore") != _parent_of(nid):
        e.append("genitore diverso dall'id")
    if n.get("mossa") not in MOSSE:
        e.append("mossa fuori da M1-M18")
    gp = str(n.get("genitore")).split("-")
    if (gp[1] if len(gp) > 1 else None) != n.get("mossa"):
        e.append("mossa diversa da quella del genitore")
    if n.get("esito") not in ESITI:
        e.append(f"esito {n.get('esito')} fuori vocabolario")
    for f, msg in (("titolo", "titolo mancante"), ("dopo", "campo dopo mancante"),
                   ("motivo", "riga di verifica (motivo) mancante")):
        if not n.get(f):
            e.append(msg)
    if n.get("esito") == "ritorno" and not n.get("ritorno"):
        e.append("ritorno senza nodo di destinazione")
    if n.get("stato") not in STATI:
        e.append(f"stato {n.get('stato')} fuori vocabolario")
    if not isinstance(n.get("var"), int) or n["var"] < 20:
        w.append("var mancante o < 20")
    for f in ("autore", "variante", "cambio", "prova"):
        if not n.get(f):
            w.append(f"{f} mancante")
    return e, w


def _ensure_move(store, genitore, dati, source):
    """Crea al bisogno il nodo mossa (la pagina crea solo M1-M12)."""
    if node(store, genitore) is None:
        radice, mossa = genitore.rsplit("-", 1)
        insert_node(store, {"id": genitore, "radice": radice, "genitore": radice, "mossa": mossa,
                            "titolo": dati["mosse"].get(mossa, mossa), "esito": None,
                            "creato_per": "nodo di rientro"},
                    source, livello="mossa", actor="rete:base")


def _import_base(store, dati, source):
    zone = {z["id"]: z["nome"] for z in dati.get("zone", [])}
    for r in dati["radici"]:
        ensure_root(store, r["id"], source, provisional=False, name=r["nome"], definition=r.get("def"))
        store.conn.execute("UPDATE rete_roots SET provisional=0, name=?, definition=? WHERE code=?",
                           (r["nome"], r.get("def"), r["id"]))
        insert_node(store, {"id": r["id"], "radice": r["id"], "titolo": r["nome"], "dopo": r.get("def"),
                            "zona": r.get("zona"), "zona_nome": zone.get(r.get("zona"))},
                    source, livello="radice", actor="rete:base")
        titoli = (dati.get("primo", {}).get(r["id"]) or "").split(";")
        for m in range(1, 13):
            t = titoli[m - 1] if m <= len(titoli) and titoli[m - 1] else f"mossa {m}"
            insert_node(store, {"id": f"{r['id']}-M{m}", "radice": r["id"], "genitore": r["id"],
                                "mossa": f"M{m}", "titolo": t.lstrip("≈"),
                                "ricostruito": t.startswith("≈")},
                        source, livello="mossa", actor="rete:base")
    for v in dati.get("varianti", []):
        v = normalize(v, v.get("fonte") or "base")
        _ensure_move(store, v["genitore"], dati, source)
        insert_node(store, v, source, livello="variazione", actor="rete:base")
    checkmove = dati.get("checkmove", [])
    for c in dati.get("check", []):
        padre = node(store, c[0])
        if padre is None:
            continue
        for m in range(1, 13):
            insert_node(store, {"id": f"{c[0]}-C{m}", "radice": padre["radice"], "genitore": c[0],
                                "mossa": f"M{m}", "titolo": dati["mosse"].get(f"M{m}"),
                                "dopo": checkmove[m - 1] if m <= len(checkmove) else None,
                                "motivo": f"Nodo padre: {c[1]}. {c[3]}",
                                "fonte": "checkpoint ChatGPT"},
                        source, livello="checkpoint", actor="rete:base")
    for t in dati.get("tasks", []):
        _apply_op(store, {"op": "compito", "id": t["id"], "agente": t.get("agent"), "titolo": t["titolo"],
                          "desc": t.get("desc"), "acc": t.get("acc"), "stato": t.get("stato"),
                          "prio": t.get("prio")}, source)


def _op(store, o, label, report):
    o = dict(o)
    kind = o.get("op")
    if kind not in ("stato", "chiude", "compito"):
        return f"operazione {kind} sconosciuta"
    if kind == "compito":
        if not o.get("id") or not o.get("titolo"):
            return "op compito: servono id e titolo"
        o["agente"] = o.get("agente") or o.get("agent")
        o["stato"] = o.get("stato") or "da fare"
        o["prio"] = o.get("prio") or 2
        return _apply_op(store, o, label)
    o["autore"] = o.get("autore") or (label.split()[0].lower() if label else "?")
    t = node(store, o.get("id") or "")
    if kind == "stato":
        if t is None or t["livello"] != "variazione":
            return f"op stato: nodo {o.get('id')} inesistente"
        if o.get("stato") not in STATI:
            return f"op stato: stato {o.get('stato')} fuori vocabolario"
        for f in ("letteratura", "prossima"):
            if o.get(f):
                store.conn.execute(f"UPDATE rete_nodes SET {f}=? WHERE id=?", (o[f], o["id"]))
    elif t is None:
        return f"op chiude: nodo {o.get('id')} inesistente"
    elif o.get("da") and node(store, o["da"]) is None:
        return f"op chiude: nodo {o['da']} inesistente"
    err = _apply_op(store, o, label)
    if err and " è già " in err:
        report["warnings"].append(err)
        return None
    return err


def import_html(store, path, force=False):
    raw = open(path, "rb").read()
    digest = hashlib.sha256(raw).hexdigest()
    source = str(path).rsplit("/", 1)[-1]
    if not force and store.conn.execute("SELECT 1 FROM rete_imports WHERE sha256=?", (digest,)).fetchone():
        return {"source": source, "skipped": "file già importato"}
    dati, rientri = extract(raw.decode("utf-8"))
    blocks, parse_errors = scan_blocks(rientri)
    report = {"source": source, "blocchi": [], "rejected": [], "warnings": [], "parse_errors": parse_errors}
    with transaction(store.conn):
        if store.conn.execute("SELECT COUNT(*) FROM rete_nodes").fetchone()[0]:
            raise ValueError("la rete nel database non è vuota: l'importazione dall'HTML parte da una rete vuota")
        _import_base(store, dati, source)
        roots = {r["id"] for r in dati["radici"]}
        known = {r[0] for r in store.conn.execute("SELECT id FROM rete_nodes")}
        for b in blocks:
            label, pending = b["label"], set()
            br = {"label": label, "accettati": 0, "scartati": 0, "operazioni": 0}
            for k, r in enumerate(b["items"]):
                if not isinstance(r, dict):
                    report["rejected"].append({"blocco": label, "item": f"#{k}", "errors": ["elemento non oggetto"]})
                    br["scartati"] += 1
                    continue
                if r.get("op"):
                    err = _op(store, r, label, report)
                    if err:
                        report["rejected"].append({"blocco": label, "item": f"op {r.get('op')} {r.get('id')}",
                                                   "errors": [err]})
                        br["scartati"] += 1
                    else:
                        br["operazioni"] += 1
                    continue
                n = normalize(r, label)
                errs, warns = check(n, roots, known, pending)
                if errs:
                    report["rejected"].append({"blocco": label, "item": n.get("id"), "errors": errs})
                    br["scartati"] += 1
                    continue
                pending.add(n["id"])
                _ensure_move(store, n["genitore"], dati, source)
                insert_node(store, n, f"{source} :: {label}")
                if warns:
                    report["warnings"].append(f"{n['id']}: {'; '.join(warns)}")
                br["accettati"] += 1
            known |= pending
            report["blocchi"].append(br)
        for vid, da in (dati.get("chiusi") or {}).items():
            err = _op(store, {"op": "chiude", "id": vid, "da": da, "autore": "base"}, "base", report)
            if err:
                report["rejected"].append({"blocco": "chiusi", "item": vid, "errors": [err]})
        accepted = sum(b["accettati"] + b["operazioni"] for b in report["blocchi"])
        store.conn.execute(
            "INSERT INTO rete_imports (source, sha256, accepted, rejected, report, imported_at) VALUES (?,?,?,?,?,?)",
            (source, digest, accepted, len(report["rejected"]), dumps(report), now()))
    return report
