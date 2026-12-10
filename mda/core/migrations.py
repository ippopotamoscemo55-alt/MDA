"""Migrazioni dello schema. Mai modificare una migrazione già rilasciata:
aggiungerne una nuova in coda a MIGRATIONS."""

import re
import unicodedata

from mda.core.db import dumps, now


def slugify(text: str) -> str:
    text = unicodedata.normalize("NFKD", text).encode("ascii", "ignore").decode()
    text = re.sub(r"[^a-zA-Z0-9]+", "-", text.lower()).strip("-")
    return text or "oggetto"


# --------------------------------------------------------------------- v1
LEGACY_TABLES = ("concepts", "relations", "transformations", "variations",
                 "review_history", "formalizations")


def m001_legacy_baseline(conn):
    """Schema originale degli script in core/ (commit 7d6e4e6), reso esplicito."""
    conn.execute("""CREATE TABLE IF NOT EXISTS concepts (
        id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE NOT NULL,
        description TEXT, created_at TEXT)""")
    conn.execute("""CREATE TABLE IF NOT EXISTS relations (
        id INTEGER PRIMARY KEY AUTOINCREMENT, source_id INTEGER NOT NULL,
        target_id INTEGER NOT NULL, relation TEXT NOT NULL)""")
    conn.execute("""CREATE TABLE IF NOT EXISTS transformations (
        id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT NOT NULL, description TEXT,
        source_id INTEGER NOT NULL, result_id INTEGER NOT NULL, created_at TEXT)""")
    conn.execute("""CREATE TABLE IF NOT EXISTS variations (
        id INTEGER PRIMARY KEY AUTOINCREMENT, source_id INTEGER NOT NULL,
        generated_name TEXT NOT NULL, transformation TEXT NOT NULL, description TEXT,
        status TEXT DEFAULT 'da esaminare', created_at TEXT)""")
    conn.execute("""CREATE TABLE IF NOT EXISTS review_history (
        id INTEGER PRIMARY KEY AUTOINCREMENT, variation_id INTEGER NOT NULL,
        old_status TEXT, new_status TEXT NOT NULL, note TEXT, reviewed_at TEXT NOT NULL)""")
    conn.execute("""CREATE TABLE IF NOT EXISTS formalizations (
        id INTEGER PRIMARY KEY AUTOINCREMENT, variation_id INTEGER NOT NULL,
        definition TEXT NOT NULL, assumptions TEXT, target_property TEXT, notes TEXT,
        status TEXT DEFAULT 'draft', created_at TEXT NOT NULL)""")


# --------------------------------------------------------------------- v2
RELATION_TYPES = [
    # key, etichetta, descrizione, inversa, simmetrica
    ("is_a", "è un caso di", "A è una specializzazione di B (ogni A è un B)", "generalizes", 0),
    ("generalizes", "generalizza", "A generalizza B (ogni B è un A)", "is_a", 0),
    ("derived_from", "derivato da", "A è ottenuto da B tramite una trasformazione registrata", None, 0),
    ("uses", "usa", "la definizione di A usa B", None, 0),
    ("equivalent_to", "equivalente a", "A e B hanno definizioni equivalenti", "equivalent_to", 1),
    ("possible_duplicate_of", "possibile duplicato di",
     "A sembra coincidere con B; da confermare o smentire", None, 0),
    ("dual_of", "duale di", "A è il duale di B", "dual_of", 1),
    ("analogous_to", "analogo a", "A e B condividono una struttura (analogia, non equivalenza)",
     "analogous_to", 1),
    ("legacy_untyped", "relazione non tipizzata (legacy)",
     "relazione importata dal vecchio schema; l'etichetta originale è nella nota", None, 0),
]

OBJECT_STATUS_CHECK = "('generated','formalized','known_in_literature','rejected')"
STATEMENT_STATUS_CHECK = ("('hypothesis','conjecture','verified','proved',"
                          "'known_in_literature','refuted')")


def m002_core_schema(conn):
    stmts = [
        """CREATE TABLE relation_types (
            key TEXT PRIMARY KEY, label TEXT NOT NULL, description TEXT NOT NULL,
            inverse_key TEXT, symmetric INTEGER NOT NULL DEFAULT 0)""",
        f"""CREATE TABLE objects (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            slug TEXT UNIQUE NOT NULL,
            name TEXT NOT NULL,
            kind TEXT NOT NULL CHECK (kind IN ('concept','structure','property','construction','example')),
            definition TEXT,
            domain TEXT NOT NULL DEFAULT 'general_topology',
            structure TEXT,
            hypotheses TEXT NOT NULL DEFAULT '[]',
            known_properties TEXT NOT NULL DEFAULT '[]',
            properties_to_check TEXT NOT NULL DEFAULT '[]',
            spec TEXT,
            fingerprint TEXT UNIQUE,
            provenance TEXT NOT NULL,
            status TEXT NOT NULL DEFAULT 'generated' CHECK (status IN {OBJECT_STATUS_CHECK}),
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL)""",
        """CREATE TABLE relations (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            source_id INTEGER NOT NULL REFERENCES objects(id),
            target_id INTEGER NOT NULL REFERENCES objects(id),
            type TEXT NOT NULL REFERENCES relation_types(key),
            note TEXT, provenance TEXT NOT NULL, created_at TEXT NOT NULL,
            UNIQUE (source_id, target_id, type),
            CHECK (source_id <> target_id))""",
        """CREATE TABLE transformations (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            key TEXT UNIQUE NOT NULL,
            name TEXT NOT NULL,
            family TEXT NOT NULL,
            description TEXT,
            domain TEXT NOT NULL DEFAULT 'general_topology',
            applicability TEXT NOT NULL DEFAULT '[]',
            inputs TEXT NOT NULL DEFAULT '[]',
            outputs TEXT NOT NULL DEFAULT '[]',
            preserves TEXT NOT NULL DEFAULT '[]',
            may_lose TEXT NOT NULL DEFAULT '[]',
            refs TEXT NOT NULL DEFAULT '[]',
            extra_conditions TEXT,
            created_at TEXT NOT NULL)""",
        """CREATE TABLE runs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            kind TEXT NOT NULL, parameters TEXT NOT NULL DEFAULT '{}',
            started_at TEXT NOT NULL, finished_at TEXT, summary TEXT)""",
        """CREATE TABLE derivations (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            transformation_id INTEGER NOT NULL REFERENCES transformations(id),
            source_ids TEXT NOT NULL,
            parameters TEXT NOT NULL DEFAULT '{}',
            result_id INTEGER NOT NULL REFERENCES objects(id),
            run_id INTEGER REFERENCES runs(id),
            note TEXT, created_at TEXT NOT NULL,
            UNIQUE (transformation_id, source_ids, parameters))""",
        f"""CREATE TABLE statements (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            text TEXT NOT NULL,
            form TEXT,
            fingerprint TEXT UNIQUE,
            subject_id INTEGER REFERENCES objects(id),
            hypotheses TEXT NOT NULL DEFAULT '[]',
            scope TEXT NOT NULL DEFAULT 'general',
            status TEXT NOT NULL DEFAULT 'hypothesis' CHECK (status IN {STATEMENT_STATUS_CHECK}),
            provenance TEXT NOT NULL,
            run_id INTEGER REFERENCES runs(id),
            created_at TEXT NOT NULL, updated_at TEXT NOT NULL)""",
        """CREATE TABLE evidence (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            target_type TEXT NOT NULL CHECK (target_type IN ('object','statement')),
            target_id INTEGER NOT NULL,
            kind TEXT NOT NULL,
            verdict TEXT NOT NULL CHECK (verdict IN ('supports','refutes','inconclusive')),
            method TEXT, details TEXT NOT NULL DEFAULT '{}', reference TEXT,
            actor TEXT NOT NULL, run_id INTEGER REFERENCES runs(id), created_at TEXT NOT NULL)""",
        """CREATE TABLE formalizations (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            object_id INTEGER REFERENCES objects(id),
            statement_id INTEGER REFERENCES statements(id),
            language TEXT NOT NULL DEFAULT 'informal' CHECK (language IN ('informal','lean4','sympy')),
            definition TEXT NOT NULL, assumptions TEXT, target_property TEXT, notes TEXT,
            status TEXT NOT NULL DEFAULT 'draft' CHECK (status IN ('draft','reviewed','lean_checked','failed')),
            provenance TEXT NOT NULL, created_at TEXT NOT NULL,
            CHECK ((object_id IS NULL) <> (statement_id IS NULL)))""",
        """CREATE TABLE status_history (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            target_type TEXT NOT NULL, target_id INTEGER NOT NULL,
            old_status TEXT, new_status TEXT NOT NULL, note TEXT,
            actor TEXT NOT NULL, created_at TEXT NOT NULL)""",
        """CREATE TABLE events (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            ts TEXT NOT NULL, actor TEXT NOT NULL, action TEXT NOT NULL,
            entity TEXT, entity_id INTEGER, payload TEXT NOT NULL DEFAULT '{}')""",
        """CREATE TABLE tasks (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            parent_id INTEGER REFERENCES tasks(id),
            role TEXT NOT NULL, kind TEXT NOT NULL,
            payload TEXT NOT NULL DEFAULT '{}',
            status TEXT NOT NULL DEFAULT 'pending' CHECK (status IN ('pending','running','done','failed')),
            result TEXT, created_at TEXT NOT NULL, updated_at TEXT NOT NULL)""",
        """CREATE TABLE literature (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            source TEXT NOT NULL, external_id TEXT NOT NULL,
            title TEXT NOT NULL, authors TEXT NOT NULL DEFAULT '[]', year INTEGER,
            url TEXT, abstract TEXT, fetched_at TEXT NOT NULL,
            UNIQUE (source, external_id))""",
        """CREATE TABLE literature_links (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            literature_id INTEGER NOT NULL REFERENCES literature(id),
            target_type TEXT NOT NULL CHECK (target_type IN ('object','statement')),
            target_id INTEGER NOT NULL, relevance REAL, note TEXT, created_at TEXT NOT NULL,
            UNIQUE (literature_id, target_type, target_id))""",
        "CREATE INDEX idx_evidence_target ON evidence(target_type, target_id)",
        "CREATE INDEX idx_events_entity ON events(entity, entity_id)",
        "CREATE INDEX idx_relations_target ON relations(target_id)",
    ]
    # Rinomina prima le tabelle legacy, poi crea le nuove.
    for t in LEGACY_TABLES:
        conn.execute(f"ALTER TABLE {t} RENAME TO legacy_{t}")
    for s in stmts:
        conn.execute(s)
    conn.executemany("INSERT INTO relation_types VALUES (?,?,?,?,?)", RELATION_TYPES)
    _migrate_legacy_data(conn)
    # Le tabelle legacy vuote (database nuovi) non contengono nulla da conservare.
    for t in LEGACY_TABLES:
        if conn.execute(f"SELECT COUNT(*) FROM legacy_{t}").fetchone()[0] == 0:
            conn.execute(f"DROP TABLE legacy_{t}")


def _event(conn, action, entity=None, entity_id=None, payload=None):
    conn.execute(
        "INSERT INTO events (ts, actor, action, entity, entity_id, payload) VALUES (?,?,?,?,?,?)",
        (now(), "migration:v2", action, entity, entity_id, dumps(payload or {})))


def _unique_slug(conn, base):
    slug, n = base, 2
    while conn.execute("SELECT 1 FROM objects WHERE slug=?", (slug,)).fetchone():
        slug, n = f"{base}-{n}", n + 1
    return slug


def _insert_object(conn, name, kind, definition, provenance, created_at):
    ts = created_at or now()
    cur = conn.execute(
        """INSERT INTO objects (slug, name, kind, definition, fingerprint, provenance,
           status, created_at, updated_at) VALUES (?,?,?,?,?,?,'generated',?,?)""",
        (_unique_slug(conn, slugify(name)), name, kind, definition,
         "name:" + slugify(name), provenance, ts, ts))
    return cur.lastrowid


LEGACY_TRANSFORMATION_KEYS = {
    # etichetta legacy normalizzata -> trasformazione del nuovo schema
    "quoziente": "quotient",
    "quoziente-test": "quotient",
    "identificazione": "quotient",
}


def _ensure_quotient(conn):
    row = conn.execute("SELECT id FROM transformations WHERE key='quotient'").fetchone()
    if row:
        return row[0]
    cur = conn.execute(
        """INSERT INTO transformations (key, name, family, description, inputs, outputs, created_at)
           VALUES ('quotient', 'Quoziente', 'quotient',
           'Spazio quoziente X/~ rispetto a una relazione di equivalenza, con la topologia quoziente.',
           '["spazio topologico X", "relazione di equivalenza ~ su X"]', '["spazio X/~"]', ?)""",
        (now(),))
    return cur.lastrowid


def _migrate_legacy_data(conn):
    concept_map, variation_map = {}, {}

    for r in conn.execute("SELECT * FROM legacy_concepts ORDER BY id").fetchall():
        oid = _insert_object(conn, r["name"], "concept", r["description"],
                             f"legacy:concepts:{r['id']}", r["created_at"])
        concept_map[r["id"]] = oid
        _event(conn, "migrate_row", "object", oid, {"legacy": f"concepts:{r['id']}"})

    def add_derivation(key_label, src_legacy, result_oid, note, created_at, legacy_ref):
        key = LEGACY_TRANSFORMATION_KEYS.get(slugify(key_label))
        if key is None:
            _event(conn, "legacy_transformation_unmapped", None, None,
                   {"legacy": legacy_ref, "label": key_label})
            return None
        tid = _ensure_quotient(conn)
        src = concept_map.get(src_legacy)
        if src is None:
            _event(conn, "legacy_dangling_reference", None, None, {"legacy": legacy_ref})
            return None
        existing = conn.execute(
            "SELECT id, result_id FROM derivations WHERE transformation_id=? AND source_ids=? AND parameters='{}'",
            (tid, dumps([src]))).fetchone()
        if existing:
            _event(conn, "legacy_duplicate_derivation", "derivation", existing["id"],
                   {"legacy": legacy_ref, "label": key_label, "result_id": result_oid})
            return existing
        cur = conn.execute(
            """INSERT INTO derivations (transformation_id, source_ids, parameters, result_id, note, created_at)
               VALUES (?, ?, '{}', ?, ?, ?)""",
            (tid, dumps([src]), result_oid, note, created_at or now()))
        _event(conn, "migrate_row", "derivation", cur.lastrowid, {"legacy": legacy_ref})
        return None

    for r in conn.execute("SELECT * FROM legacy_transformations ORDER BY id").fetchall():
        result = concept_map.get(r["result_id"])
        if result is None:
            _event(conn, "legacy_dangling_reference", None, None, {"legacy": f"transformations:{r['id']}"})
            continue
        add_derivation(r["name"], r["source_id"], result,
                       f"legacy: '{r['name']}' - {r['description']}", r["created_at"],
                       f"transformations:{r['id']}")

    for r in conn.execute("SELECT * FROM legacy_variations ORDER BY id").fetchall():
        oid = _insert_object(conn, r["generated_name"], "construction", r["description"],
                             f"legacy:variations:{r['id']}", r["created_at"])
        variation_map[r["id"]] = oid
        _event(conn, "migrate_row", "object", oid, {
            "legacy": f"variations:{r['id']}",
            "legacy_status": r["status"],
            "note": "lo stato legacy non è valido per un oggetto; impostato 'generated'",
        })
        src = concept_map.get(r["source_id"])
        if src is not None:
            conn.execute(
                "INSERT OR IGNORE INTO relations (source_id, target_id, type, note, provenance, created_at) "
                "VALUES (?,?,?,?,?,?)",
                (oid, src, "derived_from", f"legacy: trasformazione '{r['transformation']}'",
                 f"legacy:variations:{r['id']}", now()))
        dup = add_derivation(r["transformation"], r["source_id"], oid,
                             f"legacy: '{r['transformation']}'", r["created_at"],
                             f"variations:{r['id']}")
        if dup is not None and dup["result_id"] != oid:
            conn.execute(
                "INSERT OR IGNORE INTO relations (source_id, target_id, type, note, provenance, created_at) "
                "VALUES (?,?,?,?,?,?)",
                (oid, dup["result_id"], "possible_duplicate_of",
                 "stessa trasformazione applicata allo stesso oggetto di partenza",
                 "migration:v2", now()))
        # La storia legacy delle revisioni resta leggibile.
        for h in conn.execute("SELECT * FROM legacy_review_history WHERE variation_id=? ORDER BY id",
                              (r["id"],)).fetchall():
            conn.execute(
                "INSERT INTO status_history (target_type, target_id, old_status, new_status, note, actor, created_at) "
                "VALUES ('object', ?, ?, ?, ?, 'legacy', ?)",
                (oid, h["old_status"], h["new_status"],
                 f"[legacy, stato non conforme al nuovo vocabolario] {h['note']}", h["reviewed_at"]))

    for r in conn.execute("SELECT * FROM legacy_relations ORDER BY id").fetchall():
        s, t = concept_map.get(r["source_id"]), concept_map.get(r["target_id"])
        ref = f"relations:{r['id']}"
        if s is None or t is None:
            _event(conn, "legacy_dangling_reference", None, None, {"legacy": ref})
        elif s == t:
            _event(conn, "legacy_self_relation_skipped", "object", s,
                   {"legacy": ref, "label": r["relation"]})
        elif r["relation"].startswith("trasformazione:"):
            # A -> B "trasformazione: X" diventa B derived_from A
            conn.execute(
                "INSERT OR IGNORE INTO relations (source_id, target_id, type, note, provenance, created_at) "
                "VALUES (?,?,?,?,?,?)", (t, s, "derived_from", f"legacy: {r['relation']}", f"legacy:{ref}", now()))
        else:
            conn.execute(
                "INSERT OR IGNORE INTO relations (source_id, target_id, type, note, provenance, created_at) "
                "VALUES (?,?,?,?,?,?)", (s, t, "legacy_untyped", r["relation"], f"legacy:{ref}", now()))

    for r in conn.execute("SELECT * FROM legacy_formalizations ORDER BY id").fetchall():
        oid = variation_map.get(r["variation_id"])
        if oid is None:
            _event(conn, "legacy_dangling_reference", None, None, {"legacy": f"formalizations:{r['id']}"})
            continue
        status = r["status"] if r["status"] in ("draft", "reviewed") else "draft"
        cur = conn.execute(
            """INSERT INTO formalizations (object_id, language, definition, assumptions, target_property,
               notes, status, provenance, created_at) VALUES (?, 'informal', ?, ?, ?, ?, ?, ?, ?)""",
            (oid, r["definition"], r["assumptions"], r["target_property"], r["notes"], status,
             f"legacy:formalizations:{r['id']}", r["created_at"]))
        _event(conn, "migrate_row", "formalization", cur.lastrowid, {"legacy": f"formalizations:{r['id']}"})


# --------------------------------------------------------------------- v3
def m003_rete(conn):
    """Rete delle variazioni (MASTER MESSAGE del 4 dicembre 2026)."""
    for s in [
        """CREATE TABLE rete_roots (
            code TEXT PRIMARY KEY, name TEXT, definition TEXT,
            provisional INTEGER NOT NULL DEFAULT 0, source TEXT NOT NULL, created_at TEXT NOT NULL)""",
        """CREATE TABLE rete_nodes (
            id TEXT PRIMARY KEY,
            radice TEXT NOT NULL REFERENCES rete_roots(code),
            genitore TEXT, mossa TEXT, var INTEGER,
            livello TEXT NOT NULL DEFAULT 'variazione'
                CHECK (livello IN ('radice','mossa','bersaglio','variazione','checkpoint')),
            autore TEXT, variante TEXT, titolo TEXT, cambio TEXT, dopo TEXT, definizione TEXT,
            esito TEXT, motivo TEXT, prova TEXT, ritorno TEXT,
            stato TEXT NOT NULL DEFAULT 'proposto',
            letteratura TEXT, prossima TEXT,
            extra TEXT NOT NULL DEFAULT '{}',
            source TEXT NOT NULL, created_at TEXT NOT NULL, updated_at TEXT NOT NULL)""",
        """CREATE TABLE rete_ponti (
            source_id TEXT NOT NULL REFERENCES rete_nodes(id), target_id TEXT NOT NULL,
            PRIMARY KEY (source_id, target_id))""",
        """CREATE TABLE rete_state_changes (
            id INTEGER PRIMARY KEY AUTOINCREMENT, node_id TEXT NOT NULL REFERENCES rete_nodes(id),
            old_stato TEXT, new_stato TEXT NOT NULL, autore TEXT NOT NULL, nota TEXT, da TEXT,
            source TEXT NOT NULL, created_at TEXT NOT NULL)""",
        """CREATE TABLE rete_compiti (
            id TEXT PRIMARY KEY, agente TEXT, titolo TEXT NOT NULL, descrizione TEXT, accettazione TEXT,
            stato TEXT, priorita INTEGER, source TEXT NOT NULL, updated_at TEXT NOT NULL)""",
        """CREATE TABLE rete_imports (
            id INTEGER PRIMARY KEY AUTOINCREMENT, source TEXT NOT NULL, sha256 TEXT NOT NULL,
            accepted INTEGER NOT NULL, rejected INTEGER NOT NULL, report TEXT NOT NULL,
            imported_at TEXT NOT NULL)""",
        "CREATE INDEX idx_rete_nodes_genitore ON rete_nodes(genitore)",
        "CREATE INDEX idx_rete_ponti_target ON rete_ponti(target_id)",
    ]:
        conn.execute(s)


# --------------------------------------------------------------------- v4
def m004_rete_links(conn):
    """Collegamenti fra i nodi della rete e gli oggetti, gli enunciati e le
    trasformazioni di MDA. I collegamenti automatici nascono da rivedere."""
    for s in [
        """CREATE TABLE rete_links (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            node_id TEXT NOT NULL REFERENCES rete_nodes(id),
            target_type TEXT NOT NULL CHECK (target_type IN ('object','statement','transformation')),
            target_id INTEGER NOT NULL,
            kind TEXT NOT NULL CHECK (kind IN ('stessa_nozione','cita_esempio','controesempio_citato')),
            origin TEXT NOT NULL CHECK (origin IN ('automatico','umano')),
            reviewed INTEGER NOT NULL DEFAULT 0, note TEXT, created_at TEXT NOT NULL,
            UNIQUE (node_id, target_type, target_id, kind))""",
        "CREATE INDEX idx_rete_links_target ON rete_links(target_type, target_id)",
    ]:
        conn.execute(s)


MIGRATIONS = [
    (1, "legacy_baseline", m001_legacy_baseline),
    (2, "core_schema", m002_core_schema),
    (3, "rete_variazioni", m003_rete),
    (4, "rete_links", m004_rete_links),
]
