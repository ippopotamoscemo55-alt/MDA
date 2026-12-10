"""API interna di persistenza. Ogni scrittura registra un evento nella
stessa transazione, così la cronologia è completa e coerente."""

import json

from mda import epistemic
from mda.core.db import connect, dumps, now, transaction
from mda.core.migrations import slugify


class NotFound(LookupError):
    pass


class Duplicate(ValueError):
    def __init__(self, message, existing_id):
        super().__init__(message)
        self.existing_id = existing_id


JSON_FIELDS = {"hypotheses", "known_properties", "properties_to_check", "spec", "form",
               "applicability", "inputs", "outputs", "preserves", "may_lose", "refs",
               "source_ids", "parameters", "details", "payload", "result", "summary", "authors"}


def row_to_dict(row):
    if row is None:
        return None
    d = dict(row)
    for k in JSON_FIELDS & d.keys():
        if isinstance(d[k], str):
            try:
                d[k] = json.loads(d[k])
            except json.JSONDecodeError:
                pass
    return d


def spec_fingerprint(spec) -> str:
    return "spec:" + dumps(spec)


class Store:
    def __init__(self, path=None, conn=None):
        self.conn = conn if conn is not None else connect(path)

    def close(self):
        self.conn.close()

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    # ------------------------------------------------------------ eventi
    def log(self, action, entity=None, entity_id=None, payload=None, actor="system"):
        self.conn.execute(
            "INSERT INTO events (ts, actor, action, entity, entity_id, payload) VALUES (?,?,?,?,?,?)",
            (now(), actor, action, entity, entity_id, dumps(payload or {})))

    def events(self, entity=None, entity_id=None, limit=200):
        q, args = "SELECT * FROM events", []
        if entity:
            q += " WHERE entity=?"
            args.append(entity)
            if entity_id is not None:
                q += " AND entity_id=?"
                args.append(entity_id)
        q += " ORDER BY id DESC LIMIT ?"
        args.append(limit)
        return [row_to_dict(r) for r in self.conn.execute(q, args)]

    # ------------------------------------------------------------ oggetti
    def add_object(self, name, kind="concept", *, definition=None, domain="general_topology",
                   structure=None, hypotheses=(), known_properties=(), properties_to_check=(),
                   spec=None, provenance="user", status="generated", actor="system"):
        fp = spec_fingerprint(spec) if spec is not None else "name:" + slugify(name)
        existing = self.conn.execute("SELECT id FROM objects WHERE fingerprint=?", (fp,)).fetchone()
        if existing:
            raise Duplicate(f"oggetto già presente (id {existing[0]})", existing[0])
        if status not in ("generated",):
            raise epistemic.EpistemicError("un nuovo oggetto nasce 'generated'; usa set_status con evidenza")
        base = slugify(name)
        slug, n = base, 2
        while self.conn.execute("SELECT 1 FROM objects WHERE slug=?", (slug,)).fetchone():
            slug, n = f"{base}-{n}", n + 1
        ts = now()
        with transaction(self.conn):
            cur = self.conn.execute(
                """INSERT INTO objects (slug, name, kind, definition, domain, structure, hypotheses,
                   known_properties, properties_to_check, spec, fingerprint, provenance, status,
                   created_at, updated_at) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (slug, name, kind, definition, domain, structure, dumps(list(hypotheses)),
                 dumps(list(known_properties)), dumps(list(properties_to_check)),
                 dumps(spec) if spec is not None else None, fp, provenance, status, ts, ts))
            oid = cur.lastrowid
            self.log("add_object", "object", oid, {"name": name, "provenance": provenance}, actor)
        return oid

    def get_or_add_object(self, name, **kw):
        try:
            return self.add_object(name, **kw), True
        except Duplicate as d:
            return d.existing_id, False

    def object(self, ref):
        if isinstance(ref, int) or (isinstance(ref, str) and ref.isdigit()):
            row = self.conn.execute("SELECT * FROM objects WHERE id=?", (int(ref),)).fetchone()
        else:
            row = self.conn.execute("SELECT * FROM objects WHERE slug=?", (ref,)).fetchone()
        if row is None:
            raise NotFound(f"oggetto '{ref}' non trovato")
        return row_to_dict(row)

    def object_by_spec(self, spec):
        row = self.conn.execute("SELECT * FROM objects WHERE fingerprint=?",
                                (spec_fingerprint(spec),)).fetchone()
        return row_to_dict(row)

    def objects(self, status=None, kind=None):
        q, args = "SELECT * FROM objects WHERE 1=1", []
        if status:
            q += " AND status=?"
            args.append(status)
        if kind:
            q += " AND kind=?"
            args.append(kind)
        return [row_to_dict(r) for r in self.conn.execute(q + " ORDER BY id", args)]

    def attach_spec(self, oid, spec, actor="system"):
        """Associa una specifica strutturata a un oggetto che non ne ha (es. oggetti legacy)."""
        obj = self.object(oid)
        if obj["spec"] is not None:
            raise ValueError("l'oggetto ha già una specifica")
        fp = spec_fingerprint(spec)
        other = self.conn.execute("SELECT id FROM objects WHERE fingerprint=?", (fp,)).fetchone()
        if other:
            raise Duplicate(f"specifica già usata dall'oggetto {other[0]}", other[0])
        with transaction(self.conn):
            self.conn.execute("UPDATE objects SET spec=?, fingerprint=?, updated_at=? WHERE id=?",
                              (dumps(spec), fp, now(), oid))
            self.log("attach_spec", "object", oid, {"spec": spec}, actor)

    def update_object(self, oid, actor="system", **fields):
        allowed = {"name", "definition", "domain", "structure", "hypotheses", "known_properties",
                   "properties_to_check"}
        bad = set(fields) - allowed
        if bad:
            raise ValueError(f"campi non modificabili: {', '.join(sorted(bad))}")
        self.object(oid)
        with transaction(self.conn):
            for k, v in fields.items():
                val = dumps(list(v)) if k in JSON_FIELDS else v
                self.conn.execute(f"UPDATE objects SET {k}=?, updated_at=? WHERE id=?", (val, now(), oid))
            self.log("update_object", "object", oid, {"fields": sorted(fields)}, actor)

    # ------------------------------------------------------------ relazioni
    def relation_types(self):
        return [dict(r) for r in self.conn.execute("SELECT * FROM relation_types ORDER BY key")]

    def relate(self, source_id, target_id, rtype, note=None, provenance="user", actor="system"):
        if not self.conn.execute("SELECT 1 FROM relation_types WHERE key=?", (rtype,)).fetchone():
            raise ValueError(f"tipo di relazione sconosciuto: {rtype}")
        self.object(source_id)
        self.object(target_id)
        if source_id == target_id:
            raise ValueError("una relazione non può collegare un oggetto a se stesso")
        with transaction(self.conn):
            cur = self.conn.execute(
                "INSERT OR IGNORE INTO relations (source_id, target_id, type, note, provenance, created_at) "
                "VALUES (?,?,?,?,?,?)", (source_id, target_id, rtype, note, provenance, now()))
            if cur.rowcount:
                self.log("relate", "relation", cur.lastrowid,
                         {"source": source_id, "target": target_id, "type": rtype}, actor)
                return cur.lastrowid
        return None

    def relations(self, object_id=None):
        q = ("SELECT r.*, s.name AS source_name, t.name AS target_name FROM relations r "
             "JOIN objects s ON s.id=r.source_id JOIN objects t ON t.id=r.target_id")
        args = []
        if object_id is not None:
            q += " WHERE r.source_id=? OR r.target_id=?"
            args = [object_id, object_id]
        return [dict(r) for r in self.conn.execute(q + " ORDER BY r.id", args)]

    # ------------------------------------------------------------ trasformazioni
    def upsert_transformation(self, key, name, family, *, description=None, domain="general_topology",
                              applicability=(), inputs=(), outputs=(), preserves=(), may_lose=(),
                              refs=(), extra_conditions=None, actor="system"):
        values = dict(name=name, family=family, description=description, domain=domain,
                      applicability=dumps(list(applicability)), inputs=dumps(list(inputs)),
                      outputs=dumps(list(outputs)), preserves=dumps(list(preserves)),
                      may_lose=dumps(list(may_lose)), refs=dumps(list(refs)),
                      extra_conditions=extra_conditions)
        with transaction(self.conn):
            row = self.conn.execute("SELECT id FROM transformations WHERE key=?", (key,)).fetchone()
            if row:
                sets = ", ".join(f"{k}=?" for k in values)
                self.conn.execute(f"UPDATE transformations SET {sets} WHERE id=?", (*values.values(), row[0]))
                tid = row[0]
            else:
                cols = ", ".join(values)
                cur = self.conn.execute(
                    f"INSERT INTO transformations (key, {cols}, created_at) VALUES (?, {', '.join('?' * len(values))}, ?)",
                    (key, *values.values(), now()))
                tid = cur.lastrowid
            self.log("upsert_transformation", "transformation", tid, {"key": key}, actor)
        return tid

    def transformation(self, key):
        row = self.conn.execute("SELECT * FROM transformations WHERE key=?", (key,)).fetchone()
        if row is None:
            raise NotFound(f"trasformazione '{key}' non trovata")
        return row_to_dict(row)

    def transformations(self):
        return [row_to_dict(r) for r in self.conn.execute("SELECT * FROM transformations ORDER BY family, key")]

    def find_derivation(self, key, source_ids, parameters=None):
        t = self.transformation(key)
        row = self.conn.execute(
            "SELECT * FROM derivations WHERE transformation_id=? AND source_ids=? AND parameters=?",
            (t["id"], dumps(list(source_ids)), dumps(parameters or {}))).fetchone()
        return row_to_dict(row)

    def record_derivation(self, key, source_ids, result_id, parameters=None, run_id=None,
                          note=None, actor="system"):
        t = self.transformation(key)
        with transaction(self.conn):
            cur = self.conn.execute(
                """INSERT OR IGNORE INTO derivations (transformation_id, source_ids, parameters,
                   result_id, run_id, note, created_at) VALUES (?,?,?,?,?,?,?)""",
                (t["id"], dumps(list(source_ids)), dumps(parameters or {}), result_id, run_id, note, now()))
            if not cur.rowcount:
                return None
            did = cur.lastrowid
            for s in source_ids:
                if s != result_id:
                    self.relate(result_id, s, "derived_from", note=f"trasformazione: {key}",
                                provenance=f"derivation:{did}", actor=actor)
            self.log("derive", "derivation", did, {"transformation": key, "sources": list(source_ids),
                                                   "result": result_id, "parameters": parameters or {}},
                     actor)
        return did

    def derivations(self, result_id=None):
        q = ("SELECT d.*, t.key AS transformation_key, t.name AS transformation_name "
             "FROM derivations d JOIN transformations t ON t.id=d.transformation_id")
        args = []
        if result_id is not None:
            q += " WHERE d.result_id=?"
            args.append(result_id)
        return [row_to_dict(r) for r in self.conn.execute(q + " ORDER BY d.id", args)]

    # ------------------------------------------------------------ enunciati
    def add_statement(self, text, *, form=None, subject_id=None, hypotheses=(), scope="general",
                      status="hypothesis", provenance="user", run_id=None, actor="system"):
        if status not in ("hypothesis", "conjecture"):
            raise epistemic.EpistemicError("un nuovo enunciato nasce come 'hypothesis' o 'conjecture'")
        fp = "form:" + dumps(form) if form is not None else "text:" + slugify(text)
        existing = self.conn.execute("SELECT id FROM statements WHERE fingerprint=?", (fp,)).fetchone()
        if existing:
            raise Duplicate(f"enunciato già presente (id {existing[0]})", existing[0])
        ts = now()
        with transaction(self.conn):
            cur = self.conn.execute(
                """INSERT INTO statements (text, form, fingerprint, subject_id, hypotheses, scope, status,
                   provenance, run_id, created_at, updated_at) VALUES (?,?,?,?,?,?,?,?,?,?,?)""",
                (text, dumps(form) if form is not None else None, fp, subject_id,
                 dumps(list(hypotheses)), scope, status, provenance, run_id, ts, ts))
            sid = cur.lastrowid
            self.log("add_statement", "statement", sid, {"text": text, "provenance": provenance}, actor)
        return sid

    def get_or_add_statement(self, text, **kw):
        try:
            return self.add_statement(text, **kw), True
        except Duplicate as d:
            return d.existing_id, False

    def set_statement_subject(self, sid, subject_id, actor="system"):
        self.statement(sid)
        self.object(subject_id)
        with transaction(self.conn):
            self.conn.execute("UPDATE statements SET subject_id=?, updated_at=? WHERE id=?",
                              (subject_id, now(), sid))
            self.log("set_subject", "statement", sid, {"subject_id": subject_id}, actor)

    def statement(self, sid):
        row = self.conn.execute("SELECT * FROM statements WHERE id=?", (sid,)).fetchone()
        if row is None:
            raise NotFound(f"enunciato {sid} non trovato")
        return row_to_dict(row)

    def statements(self, status=None, subject_id=None):
        q, args = "SELECT * FROM statements WHERE 1=1", []
        if status:
            q += " AND status=?"
            args.append(status)
        if subject_id is not None:
            q += " AND subject_id=?"
            args.append(subject_id)
        return [row_to_dict(r) for r in self.conn.execute(q + " ORDER BY id", args)]

    # ------------------------------------------------------------ evidenze e stati
    def add_evidence(self, target_type, target_id, kind, verdict, *, method=None, details=None,
                     reference=None, actor="system", run_id=None):
        if kind not in epistemic.EVIDENCE_KINDS:
            raise ValueError(f"tipo di evidenza sconosciuto: {kind}")
        if verdict not in epistemic.VERDICTS:
            raise ValueError(f"esito non valido: {verdict}")
        if kind == "lean_proof" and not actor.startswith("lean"):
            raise epistemic.EpistemicError("le evidenze 'lean_proof' sono registrate solo dal verificatore Lean")
        if kind in ("literature", "human_proof") and verdict != "inconclusive" and not reference:
            raise epistemic.EpistemicError(f"un'evidenza '{kind}' richiede un riferimento")
        (self.object if target_type == "object" else self.statement)(target_id)
        with transaction(self.conn):
            cur = self.conn.execute(
                """INSERT INTO evidence (target_type, target_id, kind, verdict, method, details, reference,
                   actor, run_id, created_at) VALUES (?,?,?,?,?,?,?,?,?,?)""",
                (target_type, target_id, kind, verdict, method, dumps(details or {}), reference, actor,
                 run_id, now()))
            self.log("add_evidence", target_type, target_id,
                     {"evidence_id": cur.lastrowid, "kind": kind, "verdict": verdict}, actor)
        return cur.lastrowid

    def evidence(self, target_type, target_id):
        return [row_to_dict(r) for r in self.conn.execute(
            "SELECT * FROM evidence WHERE target_type=? AND target_id=? ORDER BY id", (target_type, target_id))]

    def set_status(self, target_type, target_id, new_status, *, note=None, actor="system"):
        table = "objects" if target_type == "object" else "statements"
        current = (self.object if target_type == "object" else self.statement)(target_id)
        ev = [epistemic.Evidence(e["kind"], e["verdict"], e["reference"])
              for e in self.evidence(target_type, target_id)]
        reviewed = False
        if target_type == "object":
            reviewed = bool(self.conn.execute(
                "SELECT 1 FROM formalizations WHERE object_id=? AND status IN ('reviewed','lean_checked')",
                (target_id,)).fetchone())
        epistemic.check_transition(target_type, current["status"], new_status, ev, actor=actor,
                                   note=note, has_reviewed_formalization=reviewed)
        with transaction(self.conn):
            self.conn.execute(f"UPDATE {table} SET status=?, updated_at=? WHERE id=?",
                              (new_status, now(), target_id))
            self.conn.execute(
                """INSERT INTO status_history (target_type, target_id, old_status, new_status, note, actor,
                   created_at) VALUES (?,?,?,?,?,?,?)""",
                (target_type, target_id, current["status"], new_status, note, actor, now()))
            self.log("set_status", target_type, target_id,
                     {"old": current["status"], "new": new_status, "note": note}, actor)

    def status_history(self, target_type, target_id):
        return [dict(r) for r in self.conn.execute(
            "SELECT * FROM status_history WHERE target_type=? AND target_id=? ORDER BY id",
            (target_type, target_id))]

    # ------------------------------------------------------------ formalizzazioni
    def add_formalization(self, definition, *, object_id=None, statement_id=None, language="informal",
                          assumptions=None, target_property=None, notes=None, provenance="user",
                          actor="system"):
        if (object_id is None) == (statement_id is None):
            raise ValueError("indica esattamente uno fra object_id e statement_id")
        if object_id is not None:
            self.object(object_id)
        else:
            self.statement(statement_id)
        with transaction(self.conn):
            cur = self.conn.execute(
                """INSERT INTO formalizations (object_id, statement_id, language, definition, assumptions,
                   target_property, notes, status, provenance, created_at)
                   VALUES (?,?,?,?,?,?,?,'draft',?,?)""",
                (object_id, statement_id, language, definition, assumptions, target_property, notes,
                 provenance, now()))
            self.log("add_formalization", "formalization", cur.lastrowid,
                     {"object_id": object_id, "statement_id": statement_id, "language": language}, actor)
        return cur.lastrowid

    def formalizations(self, object_id=None, statement_id=None):
        q, args = "SELECT * FROM formalizations WHERE 1=1", []
        if object_id is not None:
            q += " AND object_id=?"
            args.append(object_id)
        if statement_id is not None:
            q += " AND statement_id=?"
            args.append(statement_id)
        return [dict(r) for r in self.conn.execute(q + " ORDER BY id", args)]

    def set_formalization_status(self, fid, status, note=None, actor="system"):
        if status not in ("draft", "reviewed", "lean_checked", "failed"):
            raise ValueError(f"stato di formalizzazione non valido: {status}")
        if status == "lean_checked" and not actor.startswith("lean"):
            raise epistemic.EpistemicError("'lean_checked' può essere assegnato solo dal verificatore Lean")
        with transaction(self.conn):
            cur = self.conn.execute("UPDATE formalizations SET status=? WHERE id=?", (status, fid))
            if not cur.rowcount:
                raise NotFound(f"formalizzazione {fid} non trovata")
            self.log("set_formalization_status", "formalization", fid, {"status": status, "note": note}, actor)

    # ------------------------------------------------------------ esecuzioni
    def start_run(self, kind, parameters=None):
        with transaction(self.conn):
            cur = self.conn.execute("INSERT INTO runs (kind, parameters, started_at) VALUES (?,?,?)",
                                    (kind, dumps(parameters or {}), now()))
            self.log("start_run", "run", cur.lastrowid, {"kind": kind, "parameters": parameters or {}})
        return cur.lastrowid

    def finish_run(self, run_id, summary):
        with transaction(self.conn):
            self.conn.execute("UPDATE runs SET finished_at=?, summary=? WHERE id=?",
                              (now(), dumps(summary), run_id))
            self.log("finish_run", "run", run_id, summary)

    def runs(self):
        return [row_to_dict(r) for r in self.conn.execute("SELECT * FROM runs ORDER BY id")]

    # ------------------------------------------------------------ viste
    def graph(self):
        import networkx as nx

        g = nx.MultiDiGraph()
        for o in self.objects():
            g.add_node(o["id"], **{k: o[k] for k in ("name", "kind", "status", "slug")})
        for r in self.relations():
            g.add_edge(r["source_id"], r["target_id"], type=r["type"], note=r["note"])
        return g

    def derivation_path(self, object_id):
        """Catena di derivazioni che ha prodotto l'oggetto, dalla radice."""
        path, seen, current = [], set(), object_id
        while current not in seen:
            seen.add(current)
            ds = self.derivations(result_id=current)
            if not ds:
                break
            d = ds[0]
            path.append(d)
            current = d["source_ids"][0]
        return list(reversed(path))

    def counts(self):
        out = {}
        for t in ("objects", "relations", "transformations", "derivations", "statements", "evidence",
                  "formalizations", "events", "runs", "tasks", "literature"):
            out[t] = self.conn.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
        out["objects_by_status"] = dict(self.conn.execute(
            "SELECT status, COUNT(*) FROM objects GROUP BY status").fetchall())
        out["statements_by_status"] = dict(self.conn.execute(
            "SELECT status, COUNT(*) FROM statements GROUP BY status").fetchall())
        return out
