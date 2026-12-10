"""Ricerca bibliografica su arXiv (API pubblica e gratuita, nessuna chiave).

Un risultato di ricerca non dimostra che un enunciato sia noto: i collegamenti
vengono registrati con un punteggio di pertinenza e richiedono revisione
umana prima di diventare evidenza 'literature'.
"""

import re
import time
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

from mda.core.db import dumps, now, transaction

API = "https://export.arxiv.org/api/query"
ATOM = {"a": "http://www.w3.org/2005/Atom"}
USER_AGENT = "MDA-research-prototype/0.2"

# Termini inglesi per costruire le query.
TERMS = {
    "T0": "T0 space", "T1": "T1 space", "T2": "Hausdorff", "regular": "regular space",
    "normal": "normal space", "connected": "connected", "compact": "compact",
    "discrete": "discrete space", "indiscrete": "indiscrete space",
    "subspace": "subspace", "open_subspace": "open subspace", "closed_subspace": "closed subspace",
    "quotient": "quotient space", "product": "product space", "disjoint_union": "disjoint union",
}

_last_call = [0.0]


def query_for(form):
    if form["type"] == "preservation":
        words = [TERMS[form["property"]], TERMS[form["construction"]]]
    else:
        words = [TERMS[p] for p in form["premises"]] + [TERMS[form["conclusion"]]]
    return " AND ".join(f'all:"{w}"' for w in words)


def parse_feed(xml_text):
    root = ET.fromstring(xml_text)
    out = []
    for e in root.findall("a:entry", ATOM):
        ident = (e.findtext("a:id", default="", namespaces=ATOM) or "").strip()
        published = e.findtext("a:published", default="", namespaces=ATOM) or ""
        out.append({
            "source": "arxiv",
            "external_id": ident.rsplit("/abs/", 1)[-1],
            "title": " ".join((e.findtext("a:title", default="", namespaces=ATOM) or "").split()),
            "authors": [a.findtext("a:name", default="", namespaces=ATOM) for a in e.findall("a:author", ATOM)],
            "year": int(published[:4]) if published[:4].isdigit() else None,
            "url": ident,
            "abstract": " ".join((e.findtext("a:summary", default="", namespaces=ATOM) or "").split()),
        })
    return out


def fetch(query, max_results=10, timeout=30):
    # arXiv chiede al massimo una richiesta ogni 3 secondi.
    wait = 3 - (time.time() - _last_call[0])
    if wait > 0:
        time.sleep(wait)
    url = API + "?" + urllib.parse.urlencode(
        {"search_query": query, "start": 0, "max_results": max_results})
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        text = r.read().decode("utf-8")
    _last_call[0] = time.time()
    return parse_feed(text)


def relevance(entry, form):
    text = (entry["title"] + " " + entry["abstract"]).lower()
    keys = [form.get("property"), form.get("construction")] if form["type"] == "preservation" \
        else list(form["premises"]) + [form["conclusion"]]
    terms = [TERMS[k].lower() for k in keys if k]
    hits = sum(1 for t in terms if re.search(re.escape(t.split()[0]), text))
    return round(hits / len(terms), 2) if terms else 0.0


def store_entries(store, entries, target_type=None, target_id=None, form=None, actor="agent:bibliographer"):
    ids = []
    with transaction(store.conn):
        for e in entries:
            store.conn.execute(
                """INSERT OR IGNORE INTO literature (source, external_id, title, authors, year, url, abstract,
                   fetched_at) VALUES (?,?,?,?,?,?,?,?)""",
                (e["source"], e["external_id"], e["title"], dumps(e["authors"]), e["year"], e["url"],
                 e["abstract"], now()))
            lid = store.conn.execute("SELECT id FROM literature WHERE source=? AND external_id=?",
                                     (e["source"], e["external_id"])).fetchone()[0]
            ids.append(lid)
            if target_id is not None:
                store.conn.execute(
                    """INSERT OR IGNORE INTO literature_links (literature_id, target_type, target_id, relevance,
                       note, created_at) VALUES (?,?,?,?,?,?)""",
                    (lid, target_type, target_id, relevance(e, form) if form else None,
                     "collegamento automatico, da revisionare", now()))
        store.log("literature_search", target_type, target_id, {"results": len(entries)}, actor)
    return ids


def search_for_statement(store, sid, max_results=10, fetcher=fetch):
    st = store.statement(sid)
    form = st["form"]
    q = query_for(form)
    entries = fetcher(q, max_results)
    ids = store_entries(store, entries, "statement", sid, form)
    return {"statement": sid, "query": q, "found": len(ids)}


def links(store, target_type, target_id):
    return [dict(r) for r in store.conn.execute(
        """SELECT l.*, k.relevance, k.note FROM literature_links k JOIN literature l ON l.id = k.literature_id
           WHERE k.target_type=? AND k.target_id=? ORDER BY k.relevance DESC""", (target_type, target_id))]
