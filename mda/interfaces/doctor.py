"""Controlli di integrità del database e di coerenza epistemica."""


def run_checks(store):
    c = store.conn
    out = []

    def add(level, message):
        out.append({"level": level, "message": message})

    res = c.execute("PRAGMA integrity_check").fetchone()[0]
    if res != "ok":
        add("errore", f"integrity_check: {res}")
    for row in c.execute("PRAGMA foreign_key_check").fetchall():
        add("errore", f"chiave esterna non valida: {tuple(row)}")

    for t, table in (("object", "objects"), ("statement", "statements")):
        for row in c.execute(f"""SELECT e.id FROM evidence e LEFT JOIN {table} x ON x.id = e.target_id
                                 WHERE e.target_type=? AND x.id IS NULL""", (t,)):
            add("errore", f"evidenza #{row[0]} punta a un {t} inesistente")

    for row in c.execute("""SELECT s.id FROM statements s WHERE s.status IN ('verified','proved','known_in_literature')
                            AND EXISTS (SELECT 1 FROM evidence e WHERE e.target_type='statement'
                                        AND e.target_id=s.id AND e.verdict='refutes')"""):
        add("errore", f"enunciato #{row[0]} accettato ma con evidenza contraria: richiede revisione umana")

    for table, t in (("objects", "object"), ("statements", "statement")):
        for row in c.execute(f"""SELECT x.id FROM {table} x WHERE x.status='known_in_literature'
                                 AND NOT EXISTS (SELECT 1 FROM evidence e WHERE e.target_type=? AND e.target_id=x.id
                                                 AND e.kind='literature' AND e.reference IS NOT NULL)""", (t,)):
            add("errore", f"{t} #{row[0]} segnato come noto senza riferimento bibliografico")

    for row in c.execute("""SELECT r.source_id, r.target_id, s.name, t.name FROM relations r
                            JOIN objects s ON s.id=r.source_id JOIN objects t ON t.id=r.target_id
                            WHERE r.type='possible_duplicate_of'"""):
        add("avviso", f"possibile duplicato da decidere: #{row[0]} '{row[2]}' ~ #{row[1]} '{row[3]}'")

    n = c.execute("SELECT COUNT(*) FROM events WHERE action='inconsistency'").fetchone()[0]
    if n:
        add("errore", f"{n} eventi di incoerenza registrati (vedi `mda history`)")

    n = c.execute("SELECT COUNT(*) FROM formalizations WHERE status='draft'").fetchone()[0]
    if n:
        add("info", f"{n} formalizzazioni in bozza")
    return out
