"""MDA Studio. Single-user HTTP UI, local history and bounded background work."""
from contextlib import closing, contextmanager
import json
import os
import re
import secrets
import sqlite3
import subprocess
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlencode, urlsplit
from urllib.request import Request, urlopen
from build import ROOT, render
from lean_service import verify_request

HOME = Path(os.environ.get("MDA_STUDIO_HOME", Path.home()/".mda-studio"))
HOME.mkdir(mode=0o700, parents=True, exist_ok=True)
DB = HOME/"runs.sqlite3"
LOCK = threading.Lock()
ACTIVE = {}


@contextmanager
def db():
    # SQLite gestisce la transazione, closing rilascia anche il file su Windows.
    with closing(sqlite3.connect(DB, timeout=10)) as conn, conn:
        yield conn


def save(job):
    payload = json.dumps(job, ensure_ascii=False)
    with db() as c:
        c.execute("INSERT OR REPLACE INTO runs VALUES (?, ?, ?)", (job["id"], job["created"], payload))


def init():
    with db() as c:
        c.execute("CREATE TABLE IF NOT EXISTS runs(id TEXT PRIMARY KEY, created INTEGER, payload TEXT)")
        for (raw,) in c.execute("SELECT payload FROM runs").fetchall():
            j = json.loads(raw)
            if j["status"] == "running":
                j["status"] = "interrupted"
                c.execute("UPDATE runs SET payload=? WHERE id=?", (json.dumps(j), j["id"]))


def lookup(query):
    if not isinstance(query, str) or not 1 <= len(query.strip()) <= 180:
        raise ValueError("Inserisci da 1 a 180 caratteri per Crossref.")
    url = "https://api.crossref.org/works?" + urlencode({"query.bibliographic": query,
        "rows": 6, "select": "title,DOI,issued,author,container-title"})
    req = Request(url, headers={"User-Agent": "MDAStudio/1.0", "Accept": "application/json"})
    with urlopen(req, timeout=15) as res:
        return json.load(res)["message"]["items"][:6]


def compute(job, stop):
    key = job["id"]
    proc = None
    try:
        proc = subprocess.Popen(["node", "--max-old-space-size=128", str(ROOT/"runner.js")],
                                stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                text=True, encoding="utf-8", cwd=ROOT)
        proc.stdin.write(json.dumps(job["config"]))
        proc.stdin.close()
        def terminator():
            if proc.poll() is None:
                proc.kill()
        timer = threading.Timer(150, terminator)
        timer.start()
        try:
            for line in proc.stdout:
                if stop.is_set():
                    break
                msg = json.loads(line)
                if "error" in msg:
                    raise ValueError(msg["error"])
                if "row" in msg:
                    job["rows"].append(msg["row"])
                    job["queued"] = msg["queued"]
                    if len(job["rows"]) % 8 == 1:
                        save(job)
                elif msg.get("done"):
                    job["summary"] = msg
            if stop.is_set():
                job["status"] = "stopped"
            elif proc.wait() or "summary" not in job:
                raise ValueError("Calcolo interrotto o tempo massimo raggiunto.")
            else:
                job["status"] = "done"
        finally:
            timer.cancel()
            terminator()
            proc.wait()
        if job["status"] == "done" and job["config"].get("online") is True and not stop.is_set():
            try:
                job["papers"] = lookup(job["config"]["query"])
            except Exception:
                job["searchError"] = "Crossref non disponibile. Riprova dalla scheda Fonti."
    except Exception as exc:
        job.update(status="error", error=str(exc)[:280])
    finally:
        if proc and proc.poll() is None:
            proc.kill()
            proc.wait()
        save(job)
        with LOCK:
            ACTIVE.pop(key, None)


def launch(config):
    if not isinstance(config, dict) or not all(isinstance(config.get(k, ""), str) for k in ("name", "source", "goal", "rules", "grammar", "query")):
        raise ValueError("Configurazione errata.")
    if config.get("online") is True and not 1 <= len(config.get("query","").strip()) <= 180:
        raise ValueError("Servono parole chiave per Crossref.")
    job = dict(id=secrets.token_hex(10), created=int(time.time()*1000), config=config,
               rows=[], status="running")
    with LOCK:
        if ACTIVE:
            raise ValueError("È già in corso una ricerca. Attendi o fermala.")
        stop = threading.Event()
        save(job)
        ACTIVE[job["id"]] = stop
    threading.Thread(target=compute, args=(job, stop), daemon=True).start()
    return job["id"]


class Handler(BaseHTTPRequestHandler):
    def reply(self, body, code=200, html=False):
        data = (body if html else json.dumps(body)).encode()
        self.send_response(code)
        self.send_header("Content-Type", ("text/html" if html else "application/json")+"; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def do_GET(self):
        path = urlsplit(self.path).path
        if path == "/":
            return self.reply(render().replace('<html lang="it">','<html lang="it" data-runtime="server">',1), html=True)
        if path == "/api/history":
            with db() as c:
                rows = c.execute("SELECT payload FROM runs ORDER BY created DESC LIMIT 100").fetchall()
            out = []
            for (raw,) in rows:
                j = json.loads(raw)
                out.append({k:j[k] for k in ("id","created","status","config")})
            return self.reply(out)
        if re.fullmatch(r"/api/run/[a-f0-9]{20}", path):
            with db() as c:
                row = c.execute("SELECT payload FROM runs WHERE id=?", (path.split("/")[-1],)).fetchone()
            if row:
                return self.reply(json.loads(row[0]))
        self.reply({"error":"Risorsa assente"},404)

    def do_POST(self):
        if self.headers.get("X-MDA") != "studio" or self.headers.get("Sec-Fetch-Site","same-origin") not in ("same-origin","none"):
            return self.reply({"error":"Origine non valida"},403)
        try:
            length = int(self.headers.get("Content-Length","0"))
            if not 0 < length <= 32000:
                raise ValueError("Richiesta troppo grande.")
            j = json.loads(self.rfile.read(length))
            if not isinstance(j,dict):
                raise ValueError("Richiesta non valida.")
            if self.path == "/api/lean":
                return self.reply(verify_request(j))
            if self.path == "/api/start":
                return self.reply({"id":launch(j)})
            if self.path == "/api/stop":
                with LOCK:
                    event = ACTIVE.get(j.get("id"))
                    if event:
                        event.set()
                return self.reply({"stopping":bool(event)})
            if self.path == "/api/search":
                return self.reply(lookup(j["query"]))
            self.reply({"error":"Risorsa assente"},404)
        except (ValueError, KeyError) as err:
            self.reply({"error":str(err)[:280]},400)
        except Exception:
            self.reply({"error":"Servizio non disponibile. Riprova."},502)


if __name__ == "__main__":
    port = int(os.environ.get("PORT","8765"))
    httpd = ThreadingHTTPServer(("127.0.0.1",port),Handler)
    init()
    print(f"MDA Studio http://127.0.0.1:{port}", flush=True)
    httpd.serve_forever()
