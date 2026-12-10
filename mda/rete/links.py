"""Collegamenti fra la rete delle variazioni e la base di MDA.

Due regole automatiche, entrambe da rivedere (reviewed = 0):
  * stessa_nozione: le radici che coincidono con una proprietà o una
    costruzione di MDA (T0, T1, T2, CONN, COMP, SUBS, PROD, FINA);
  * cita_esempio: un nodo il cui testo nomina uno spazio del banco di prova;
    per i nodi con esito "errata" il tipo è controesempio_citato.
La ricerca è per parole chiave: un collegamento dice che il nodo nomina lo
spazio, non che lo usa nel senso di MDA.
"""

import re

from mda.core.db import now, transaction

ROOT_TO_OBJECT = {"T0": "T0", "T1": "T1", "T2": "T2", "CONN": "connected", "COMP": "compact"}
ROOT_TO_TRANSFORMATION = {"SUBS": "subspace", "PROD": "product", "FINA": "quotient"}

BENCH_PATTERNS = {
    "cofinita": r"cofinit|co-finit",
    "conumerabile": r"conumerabil|co-numerabil",
    "punto-particolare": r"punto particolare",
    "punto-escluso": r"punto escluso",
    "reale": r"retta reale|ℝ euclide|euclidea",
    "razionali": r"ℚ",
    "sorgenfrey": r"sorgenfrey",
    "piano-sorgenfrey": r"piano di sorgenfrey",
    "k-topologia": r"k-topologia|ℝ_k\b|r_k\b",
    "pendenza-irrazionale": r"pendenza irrazionale",
}
TEXT_FIELDS = ("titolo", "variante", "cambio", "dopo", "definizione", "motivo")


def _add(store, node_id, ttype, tid, kind, note):
    cur = store.conn.execute(
        "INSERT OR IGNORE INTO rete_links (node_id, target_type, target_id, kind, origin, note, created_at) "
        "VALUES (?,?,?,?, 'automatico', ?, ?)", (node_id, ttype, tid, kind, note, now()))
    return cur.rowcount


def link_auto(store, actor="linker:rete"):
    counts = {"stessa_nozione": 0, "cita_esempio": 0, "controesempio_citato": 0}
    bench_ids = {}
    for key in BENCH_PATTERNS:
        o = store.object_by_spec({"base": "topological_space", "example": key})
        if o:
            bench_ids[key] = o["id"]
    with transaction(store.conn):
        for code, axiom in ROOT_TO_OBJECT.items():
            o = store.object_by_spec({"base": "topological_space", "axioms": [axiom]})
            if o and store.conn.execute("SELECT 1 FROM rete_nodes WHERE id=?", (code,)).fetchone():
                counts["stessa_nozione"] += _add(store, code, "object", o["id"], "stessa_nozione", "radice")
        for code, tkey in ROOT_TO_TRANSFORMATION.items():
            t = store.conn.execute("SELECT id FROM transformations WHERE key=?", (tkey,)).fetchone()
            if t and store.conn.execute("SELECT 1 FROM rete_nodes WHERE id=?", (code,)).fetchone():
                counts["stessa_nozione"] += _add(store, code, "transformation", t[0], "stessa_nozione", "radice")
        rx = {k: re.compile(p, re.IGNORECASE) for k, p in BENCH_PATTERNS.items() if k in bench_ids}
        for row in store.conn.execute(
                f"SELECT id, esito, {', '.join(TEXT_FIELDS)} FROM rete_nodes WHERE livello='variazione'").fetchall():
            text = " ".join(row[f] or "" for f in TEXT_FIELDS)
            hits = {k for k, r in rx.items() if r.search(text)}
            if "piano-sorgenfrey" in hits:
                hits.discard("sorgenfrey")
            kind = "controesempio_citato" if row["esito"] == "errata" else "cita_esempio"
            for k in sorted(hits):
                counts[kind] += _add(store, row["id"], "object", bench_ids[k], kind,
                                     f"il testo nomina: {BENCH_PATTERNS[k]}")
        store.log("rete_link_auto", "rete_links", None, counts, actor=actor)
    return counts


def links_for_node(store, node_id):
    return [dict(r) for r in store.conn.execute(
        "SELECT * FROM rete_links WHERE node_id=? ORDER BY id", (node_id,))]


def nodes_for(store, target_type, target_id):
    return [dict(r) for r in store.conn.execute(
        "SELECT * FROM rete_links WHERE target_type=? AND target_id=? ORDER BY node_id", (target_type, target_id))]


def set_reviewed(store, link_id, keep, actor="human"):
    with transaction(store.conn):
        if keep:
            store.conn.execute("UPDATE rete_links SET reviewed=1 WHERE id=?", (link_id,))
        else:
            store.conn.execute("DELETE FROM rete_links WHERE id=?", (link_id,))
        store.log("rete_link_review", "rete_link", link_id, {"keep": keep}, actor=actor)
