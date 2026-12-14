"""Interfaccia a riga di comando: `python -m mda <comando>` oppure `./mda <comando>`."""

import argparse
import json
import sys
from pathlib import Path

from mda import __version__, config, epistemic
from mda.core.db import backup_database, current_version
from mda.core.store import Duplicate, NotFound, Store


def _print_json(data):
    print(json.dumps(data, ensure_ascii=False, indent=2, default=str))


def _label(entity, status):
    return epistemic.statuses_for(entity).get(status, status)


def cmd_init(store, args):
    from mda.topology import kb
    report = kb.seed(store)
    print(f"Database: {config.db_path()} (schema v{current_version(store.conn)})")
    print(f"Seed topologia: {report}")


def cmd_status(store, args):
    from mda.verification.lean import lean_available
    c = store.counts()
    print(f"MDA {__version__} - database {config.db_path()} (schema v{current_version(store.conn)})")
    for k in ("objects", "relations", "transformations", "derivations", "statements", "evidence",
              "formalizations", "literature", "runs", "tasks", "events"):
        print(f"  {k:16} {c[k]}")
    print("  oggetti per stato:   " + ", ".join(f"{_label('object', k)}: {v}"
                                               for k, v in sorted(c["objects_by_status"].items())))
    print("  enunciati per stato: " + ", ".join(f"{_label('statement', k)}: {v}"
                                               for k, v in sorted(c["statements_by_status"].items())))
    print(f"  Lean 4 disponibile: {'sì' if lean_available() else 'no'}")


def cmd_backup(store, args):
    print(backup_database(config.db_path(), "manual"))


def cmd_objects(store, args):
    for o in store.objects(status=args.status, kind=args.kind):
        print(f"{o['id']:4} [{_label('object', o['status'])}] {o['name']}  ({o['slug']})")


def cmd_object(store, args):
    o = store.object(args.ref)
    print(f"#{o['id']} {o['name']}  [{_label('object', o['status'])}]")
    for k in ("slug", "kind", "domain", "structure", "definition", "provenance", "created_at"):
        if o[k]:
            print(f"  {k}: {o[k]}")
    for k in ("hypotheses", "known_properties", "properties_to_check"):
        if o[k]:
            print(f"  {k}: " + "; ".join(o[k]))
    if o["spec"]:
        print(f"  spec: {json.dumps(o['spec'], ensure_ascii=False)}")
    rels = store.relations(o["id"])
    if rels:
        print("  relazioni:")
        for r in rels:
            print(f"    {r['source_name']} --{r['type']}--> {r['target_name']}" + (f"  ({r['note']})" if r["note"] else ""))
    path = store.derivation_path(o["id"])
    if path:
        print("  derivazione: " + " -> ".join(f"{d['transformation_key']}{d['parameters'] or ''}" for d in path))
    for f in store.formalizations(object_id=o["id"]):
        print(f"  formalizzazione #{f['id']} [{f['status']}, {f['language']}]: {f['definition']}")
    for e in store.evidence("object", o["id"]):
        print(f"  evidenza #{e['id']} {e['kind']}/{e['verdict']}: {e['reference'] or ''}")
    for st in store.statements(subject_id=o["id"]):
        print(f"  enunciato #{st['id']} [{_label('statement', st['status'])}] {st['text']}")
    for h in store.status_history("object", o["id"]):
        print(f"  storico {h['created_at']}: {h['old_status']} -> {h['new_status']} ({h['actor']}) {h['note'] or ''}")


def cmd_add_object(store, args):
    oid = store.add_object(args.name, args.kind, definition=args.definition, structure=args.structure,
                           hypotheses=args.hypothesis or [], properties_to_check=args.check or [],
                           provenance="user", actor="human")
    print(f"Oggetto #{oid} registrato come 'generato' (non è un risultato).")


def cmd_relate(store, args):
    rid = store.relate(store.object(args.source)["id"], store.object(args.target)["id"], args.type,
                       note=args.note, actor="human")
    print("Relazione registrata." if rid else "Relazione già presente.")


def cmd_relation_types(store, args):
    for r in store.relation_types():
        print(f"{r['key']:22} {r['label']}: {r['description']}")


def cmd_transformations(store, args):
    for t in store.transformations():
        print(f"{t['key']:16} [{t['family']}] {t['name']}")
        if t["applicability"]:
            print(f"    condizioni: {'; '.join(t['applicability'])}")
        if t["preserves"]:
            print(f"    preserva (noto): {', '.join(t['preserves'])}")
        if t["may_lose"]:
            print(f"    può perdere (noto): {', '.join(t['may_lose'])}")


def cmd_statements(store, args):
    for st in store.statements(status=args.status):
        print(f"{st['id']:4} [{_label('statement', st['status'])}] {st['text']}")


def cmd_statement(store, args):
    st = store.statement(args.id)
    print(f"#{st['id']} [{_label('statement', st['status'])}] {st['text']}")
    print(f"  portata: {st['scope']}  provenienza: {st['provenance']}")
    if st["form"]:
        print(f"  forma: {json.dumps(st['form'], ensure_ascii=False)}")
    if st["subject_id"]:
        print(f"  oggetto: {store.object(st['subject_id'])['name']}")
    for e in store.evidence("statement", st["id"]):
        d = e["details"] or {}
        extra = d.get("scope") or d.get("reason") or ""
        print(f"  evidenza #{e['id']} {e['kind']}/{e['verdict']} ({e['actor']}) {e['reference'] or ''} {extra}")
        if args.verbose and d.get("counterexample"):
            print("    controesempio: " + json.dumps(d["counterexample"], ensure_ascii=False))
    for f in store.formalizations(statement_id=st["id"]):
        print(f"  formalizzazione #{f['id']} [{f['status']}, {f['language']}]")
        if args.verbose:
            print("    " + f["definition"].replace("\n", "\n    "))
    for h in store.status_history("statement", st["id"]):
        print(f"  storico {h['created_at']}: {h['old_status']} -> {h['new_status']} ({h['actor']}) {h['note'] or ''}")


def _parse_form(args):
    if args.implication:
        prem, concl = args.implication.split(":")
        return {"type": "implication", "premises": sorted(prem.split(",")), "conclusion": concl}
    if args.preservation:
        prop, constr = args.preservation.split(":")
        return {"type": "preservation", "property": prop, "construction": constr}
    return None


def cmd_add_statement(store, args):
    form = _parse_form(args)
    if form:
        from mda.topology.finite import CONSTRUCTIONS, PROPERTIES
        keys = form.get("premises", []) + [form.get("conclusion") or form.get("property")]
        unknown = [k for k in keys if k not in PROPERTIES]
        if unknown or (form["type"] == "preservation" and form["construction"] not in CONSTRUCTIONS):
            raise ValueError(f"proprietà o costruzione sconosciuta; proprietà: {', '.join(PROPERTIES)}; "
                             f"costruzioni: {', '.join(CONSTRUCTIONS)}")
    sid = store.add_statement(args.text, form=form, status=args.status, scope=args.scope,
                              hypotheses=args.hypothesis or [], provenance="user", actor="human")
    print(f"Enunciato #{sid} registrato come '{_label('statement', args.status)}'.")


def cmd_evidence(store, args):
    eid = store.add_evidence(args.target, args.id, args.kind, args.verdict, reference=args.reference,
                             method="manual", details={"note": args.note} if args.note else {}, actor="human")
    print(f"Evidenza #{eid} registrata.")


def cmd_set_status(store, args):
    store.set_status(args.target, args.id, args.status, note=args.note, actor="human")
    print("Stato aggiornato.")


def cmd_formalize(store, args):
    definition = args.definition or input("Definizione: ").strip()
    if not definition:
        raise ValueError("la definizione non può essere vuota")
    kw = {"object_id": args.id} if args.target == "object" else {"statement_id": args.id}
    fid = store.add_formalization(definition, language=args.language, assumptions=args.assumptions,
                                  target_property=args.target_property, notes=args.notes,
                                  actor="human", **kw)
    print(f"Formalizzazione #{fid} registrata (bozza).")


def cmd_review_formalization(store, args):
    store.set_formalization_status(args.id, args.status, note=args.note, actor="human")
    print("Formalizzazione aggiornata.")


def cmd_explore(store, args):
    from mda.exploration import engine
    from mda.topology import kb
    kb.seed(store)
    lat = engine.explore_axiom_lattice(store, depth=args.depth, max_n=args.max_n)
    conj = engine.generate_conjectures(store)
    print(f"Run {lat['run']}: {lat['created']} nuove classi di spazi, {lat['reused']} già presenti.")
    print(f"Run {conj['run']}: {conj['new']} nuove congetture, {conj['already_present']} già presenti.")


def cmd_verify(store, args):
    from mda.verification import entailment, finite_search
    ids = [args.id] if args.id else [s["id"] for s in store.statements() if s["status"] in ("hypothesis", "conjecture")]
    tally = {}
    for sid in ids:
        r = entailment.verify_by_entailment(store, sid)
        if r["outcome"] != "verified":
            r = finite_search.verify_statement(store, sid, max_n=args.max_n)
        tally[r["outcome"]] = tally.get(r["outcome"], 0) + 1
        if args.id:
            _print_json(r)
    print(tally)


def cmd_cycle(store, args):
    from mda.agents.roles import Coordinator
    _print_json(Coordinator(store).cycle(max_n=args.max_n, depth=args.depth, online=args.online))


def cmd_lit(store, args):
    from mda.literature import arxiv
    _print_json(arxiv.search_for_statement(store, args.id, max_results=args.max_results))
    for l in arxiv.links(store, "statement", args.id):
        print(f"  [{l['relevance']}] {l['title']} ({l['year']}) {l['url']}")


def cmd_lean(store, args):
    from mda.verification import lean
    st = store.statement(args.id)
    if args.file:
        _print_json(lean.verify_proof(store, args.id, Path(args.file).read_text(encoding="utf-8")))
    else:
        print(lean.HEADER + lean.render_statement(st["form"], f"mda_statement_{st['id']}"))


def cmd_lean_import(store, args):
    from mda.verification import lean_import
    report = lean_import.parse_log(Path(args.log).read_text(encoding="utf-8"))
    reviewed = set(args.reviewed or [])
    if not args.apply:
        _print_json(lean_import.plan(store, report, reviewed))
        print("Anteprima: nessuna modifica. Usa --apply per registrare.")
        return
    print("backup:", backup_database(config.db_path(), "lean-import"))
    _print_json(lean_import.apply(store, report, reviewed))


def cmd_export(store, args):
    from mda.interfaces.export import export_html
    out = export_html(store, Path(args.out) if args.out else None)
    print(out)
    if store.conn.execute("SELECT 1 FROM rete_nodes LIMIT 1").fetchone():
        from mda.interfaces.export import export_rete_html
        print(export_rete_html(store, out.with_name("rete.html")))


def cmd_history(store, args):
    for e in reversed(store.events(limit=args.limit)):
        print(f"{e['ts']} {e['actor']:22} {e['action']:24} {e['entity'] or ''} {e['entity_id'] or ''}")


def cmd_doctor(store, args):
    from mda.interfaces.doctor import run_checks
    problems = run_checks(store)
    for p in problems:
        print(f"[{p['level']}] {p['message']}")
    if not problems:
        print("Nessun problema rilevato.")
    return 1 if any(p["level"] == "errore" for p in problems) else 0


def _print_report(r):
    if r.get("skipped"):
        print(f"{r['source']}: {r['skipped']}")
        return
    tag = " (prova, nulla salvato)" if r.get("dry_run") else ""
    print(f"{r['source']}{tag}: {len(r['accepted'])} accettati, {len(r['rejected'])} respinti")
    for x in r["rejected"]:
        print(f"  RESPINTO {x['item']}: " + "; ".join(x["errors"]))
    for w in r["warnings"]:
        print(f"  avviso: {w}")


def cmd_rete_import(store, args):
    from mda.rete import importer
    bad = 0
    for f in args.files:
        r = importer.import_file(store, f, dry_run=args.dry_run, force=args.force)
        _print_report(r)
        bad += len(r["rejected"])
    return 3 if bad and args.strict else 0


def cmd_rete_base(store, args):
    from mda.rete import importer
    data = json.loads(Path(args.file).read_text(encoding="utf-8"))
    _print_json(importer.import_base(store, data, Path(args.file).name))


def cmd_rete_html(store, args):
    from mda.rete import html_extract
    r = html_extract.import_html(store, args.file, force=args.force)
    if r.get("skipped"):
        print(f"{r['source']}: {r['skipped']}")
        return 0
    for b in r["blocchi"]:
        print(f"{b['label']}: {b['accettati']} nodi, {b['operazioni']} operazioni, {b['scartati']} scartati")
    for x in r["rejected"]:
        print(f"  RESPINTO [{x['blocco']}] {x['item']}: " + "; ".join(x["errors"]))
    for e in r["parse_errors"]:
        print(f"  ERRORE JSON [{e['label']}]: {e['errore']}")
    print(f"{len(r['warnings'])} avvisi (dettaglio in rete_imports.report)")
    return 3 if r["rejected"] and args.strict else 0


def cmd_rete_link(store, args):
    from mda.rete import links
    _print_json(links.link_auto(store))


def cmd_rete_links(store, args):
    from mda.rete import links
    if args.object:
        rows = links.nodes_for(store, "object", int(args.object))
    elif args.id:
        rows = links.links_for_node(store, args.id)
    else:
        rows = [dict(r) for r in store.conn.execute("SELECT * FROM rete_links ORDER BY node_id")]
    for r in rows:
        mark = "rivisto" if r["reviewed"] else "da rivedere"
        print(f"#{r['id']:<5} {r['node_id']:16} {r['kind']:20} {r['target_type']} {r['target_id']} [{mark}]")


def cmd_rete_link_review(store, args):
    from mda.rete import links
    links.set_reviewed(store, args.link, keep=not args.remove, actor="human")
    print("tenuto e segnato come rivisto" if not args.remove else "rimosso")


def cmd_rete_stats(store, args):
    from mda.rete import importer
    _print_json(importer.stats(store))


def cmd_rete_list(store, args):
    q, a = "SELECT id, esito, stato, titolo FROM rete_nodes WHERE 1=1", []
    for col in ("radice", "stato", "esito", "autore", "livello"):
        v = getattr(args, col)
        if v:
            q += f" AND {col}=?"
            a.append(v)
    for r in store.conn.execute(q + " ORDER BY id", a):
        print(f"{r['id']:16} [{r['esito'] or '-'} | {r['stato']}] {r['titolo'] or ''}")


def cmd_rete_show(store, args):
    from mda.rete import importer
    n = importer.node(store, args.id)
    if n is None:
        raise NotFound(f"nodo {args.id} non presente")
    _print_json(n)


def cmd_rete_next_id(store, args):
    from mda.rete import importer
    print(importer.next_free_id(store, args.genitore))


def cmd_rete_export(store, args):
    from mda.rete import importer
    data = importer.export_nodes(store, autore=args.autore)
    text = json.dumps(data, ensure_ascii=False, indent=1)
    if args.out:
        Path(args.out).write_text(text, encoding="utf-8")
        print(f"{len(data)} nodi in {args.out}")
    else:
        print(text)


def cmd_lab(store, args):
    from mda.exploration.separation import run
    _print_json(run(store, args.max_n, args.out or config.exports_dir() / "lab"))


def build_parser():
    p = argparse.ArgumentParser(prog="mda", description="MDA - Mathematical Discovery Agent")
    p.add_argument("--db", help="percorso del database (default: database/mda.db o $MDA_DB)")
    sub = p.add_subparsers(dest="command", required=True)

    def add(name, fn, help_):
        sp = sub.add_parser(name, help=help_)
        sp.set_defaults(fn=fn)
        return sp

    sp = add("lab", cmd_lab, "laboratorio degli assiomi di separazione")
    sp.add_argument("--max-n", type=int, choices=range(1, 6), default=4)
    sp.add_argument("--out", type=Path, help="directory dei resoconti")
    add("init", cmd_init, "migra il database e carica la base di conoscenza")
    add("status", cmd_status, "riepilogo del database")
    add("backup", cmd_backup, "copia di sicurezza del database")
    sp = add("objects", cmd_objects, "elenca gli oggetti")
    sp.add_argument("--status")
    sp.add_argument("--kind")
    sp = add("object", cmd_object, "scheda di un oggetto")
    sp.add_argument("ref", help="id o slug")
    sp = add("add-object", cmd_add_object, "registra un oggetto")
    sp.add_argument("name")
    sp.add_argument("--kind", default="concept",
                    choices=["concept", "structure", "property", "construction", "example"])
    sp.add_argument("--definition")
    sp.add_argument("--structure")
    sp.add_argument("--hypothesis", action="append")
    sp.add_argument("--check", action="append", help="proprietà da verificare")
    sp = add("relate", cmd_relate, "collega due oggetti con una relazione tipizzata")
    sp.add_argument("source")
    sp.add_argument("target")
    sp.add_argument("type")
    sp.add_argument("--note")
    add("relation-types", cmd_relation_types, "tipi di relazione disponibili")
    add("transformations", cmd_transformations, "trasformazioni registrate")
    sp = add("statements", cmd_statements, "elenca gli enunciati")
    sp.add_argument("--status")
    sp = add("statement", cmd_statement, "scheda di un enunciato")
    sp.add_argument("id", type=int)
    sp.add_argument("-v", "--verbose", action="store_true")
    sp = add("add-statement", cmd_add_statement, "registra un enunciato")
    sp.add_argument("text")
    sp.add_argument("--implication", help="P1,P2:Q")
    sp.add_argument("--preservation", help="P:costruzione")
    sp.add_argument("--status", default="hypothesis", choices=["hypothesis", "conjecture"])
    sp.add_argument("--scope", default="general")
    sp.add_argument("--hypothesis", action="append")
    sp = add("evidence", cmd_evidence, "registra un'evidenza")
    sp.add_argument("target", choices=["object", "statement"])
    sp.add_argument("id", type=int)
    sp.add_argument("--kind", required=True, choices=sorted(epistemic.EVIDENCE_KINDS))
    sp.add_argument("--verdict", required=True, choices=epistemic.VERDICTS)
    sp.add_argument("--reference")
    sp.add_argument("--note")
    sp = add("set-status", cmd_set_status, "cambia stato epistemico (con controlli)")
    sp.add_argument("target", choices=["object", "statement"])
    sp.add_argument("id", type=int)
    sp.add_argument("status")
    sp.add_argument("--note")
    sp = add("formalize", cmd_formalize, "aggiunge una formalizzazione")
    sp.add_argument("target", choices=["object", "statement"])
    sp.add_argument("id", type=int)
    sp.add_argument("--definition")
    sp.add_argument("--assumptions")
    sp.add_argument("--target-property")
    sp.add_argument("--notes")
    sp.add_argument("--language", default="informal", choices=["informal", "lean4", "sympy"])
    sp = add("review-formalization", cmd_review_formalization, "cambia stato a una formalizzazione")
    sp.add_argument("id", type=int)
    sp.add_argument("status", choices=["draft", "reviewed", "failed"])
    sp.add_argument("--note")
    sp = add("explore", cmd_explore, "esplorazione sistematica")
    sp.add_argument("--depth", type=int, default=2)
    sp.add_argument("--max-n", type=int, default=4)
    sp = add("verify", cmd_verify, "verifica gli enunciati aperti (o uno solo)")
    sp.add_argument("id", type=int, nargs="?")
    sp.add_argument("--max-n", type=int, default=4)
    sp = add("cycle", cmd_cycle, "ciclo completo degli agenti")
    sp.add_argument("--depth", type=int, default=2)
    sp.add_argument("--max-n", type=int, default=4)
    sp.add_argument("--online", action="store_true", help="abilita la ricerca su arXiv")
    sp = add("lit", cmd_lit, "cerca letteratura su arXiv per un enunciato")
    sp.add_argument("id", type=int)
    sp.add_argument("--max-results", type=int, default=10)
    sp = add("lean", cmd_lean, "mostra l'enunciato Lean o verifica una prova")
    sp.add_argument("id", type=int)
    sp.add_argument("--file", help="file .lean con la prova completa")
    sp = add("lean-import", cmd_lean_import, "importa le prove Lean + Mathlib dal registro di GitHub Actions")
    sp.add_argument("log", help="registro del job check")
    sp.add_argument("--reviewed", type=int, nargs="*", help="prove manuali revisionate da promuovere")
    sp.add_argument("--apply", action="store_true", help="scrive nel database (dopo un backup)")
    sp = add("export", cmd_export, "esporta la mappa HTML navigabile")
    sp.add_argument("--out")
    sp = add("history", cmd_history, "cronologia degli eventi")
    sp.add_argument("--limit", type=int, default=50)
    add("doctor", cmd_doctor, "controlli di integrità")
    sp = add("rete-import", cmd_rete_import, "importa rientri JSON della rete delle variazioni")
    sp.add_argument("files", nargs="+")
    sp.add_argument("--dry-run", action="store_true", help="valida senza salvare")
    sp.add_argument("--strict", action="store_true", help="codice di uscita 3 se qualcosa è respinto")
    sp.add_argument("--force", action="store_true", help="rielabora anche un file già importato")
    sp = add("rete-base", cmd_rete_base, "importa la rete base (radici, mosse, bersagli) da JSON")
    sp.add_argument("file")
    sp = add("rete-html", cmd_rete_html, "importa la rete completa (base e rientri) da rete-variazioni.html")
    sp.add_argument("file")
    sp.add_argument("--strict", action="store_true", help="codice di uscita 3 se qualcosa è respinto")
    sp.add_argument("--force", action="store_true", help="rielabora anche un file già importato")
    add("rete-link", cmd_rete_link, "collega automaticamente la rete agli oggetti di MDA (da rivedere)")
    sp = add("rete-links", cmd_rete_links, "elenca i collegamenti rete-MDA")
    sp.add_argument("id", nargs="?", help="nodo della rete")
    sp.add_argument("--object", help="oggetto di MDA: nodi che lo citano")
    sp = add("rete-link-review", cmd_rete_link_review, "conferma o rimuove un collegamento")
    sp.add_argument("link", type=int)
    sp.add_argument("--remove", action="store_true")
    add("rete-stats", cmd_rete_stats, "statistiche della rete")
    sp = add("rete-list", cmd_rete_list, "elenca i nodi della rete")
    for col in ("radice", "stato", "esito", "autore", "livello"):
        sp.add_argument(f"--{col}")
    sp = add("rete-show", cmd_rete_show, "scheda di un nodo della rete")
    sp.add_argument("id")
    sp = add("rete-next-id", cmd_rete_next_id, "primo id libero (V ≥ 20) sotto un genitore")
    sp.add_argument("genitore")
    sp = add("rete-export", cmd_rete_export, "esporta i nodi nel formato del MASTER")
    sp.add_argument("--autore")
    sp.add_argument("--out")
    return p


def main(argv=None):
    args = build_parser().parse_args(argv)
    if args.db:
        import os
        os.environ["MDA_DB"] = args.db
    try:
        with Store(config.db_path()) as store:
            rc = args.fn(store, args)
            return rc or 0
    except (NotFound, Duplicate, epistemic.EpistemicError, ValueError) as e:
        print(f"Errore: {e}", file=sys.stderr)
        return 2
