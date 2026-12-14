"""Prove Lean controllate da GitHub Actions.

Flusso (DECISIONS D-018):
  1. `mda lean-skeletons` scrive in lean/proofs/ un file S<id>.lean con
     l'enunciato e `sorry` per ogni enunciato aperto esprimibile in Lean;
  2. chi scrive la prova sostituisce `sorry` (l'enunciato non va toccato);
  3. a ogni push il workflow .github/workflows/lean.yml esegue
     `mda lean-ci`, che compila ogni file senza `sorry` e scrive
     lean/report.json (impronta SHA-256, esito, output, commit, run);
  4. `mda lean-sync` legge il rapporto e registra come prova Lean solo i file
     che hanno passato il controllo, che sono identici a quelli compilati e
     il cui enunciato coincide con quello del database.
"""

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

from mda import config
from mda.core.db import now
from mda.verification import lean

PROOFS_DIR = config.ROOT / "lean" / "proofs"
REPORT = config.ROOT / "lean" / "report.json"
FILE_RE = re.compile(r"^S(\d+)\.lean$")
OPEN = ("hypothesis", "conjecture", "verified")


def theorem_name(sid):
    return f"mda_s{sid}"


def _sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def write_skeletons(store, proofs_dir=PROOFS_DIR):
    proofs_dir = Path(proofs_dir)
    proofs_dir.mkdir(parents=True, exist_ok=True)
    written = []
    for st in store.statements():
        form = st["form"]
        if st["status"] not in OPEN or not form or form.get("type") not in ("implication", "preservation"):
            continue
        try:
            body = lean.render_statement(form, theorem_name(st["id"]))
        except ValueError:
            continue
        f = proofs_dir / f"S{st['id']}.lean"
        if f.exists():
            continue
        f.write_text(lean.render_header(form) + body, encoding="utf-8")
        written.append(f.name)
    return written


def run_ci(proofs_dir=PROOFS_DIR, out=REPORT, timeout=900):
    """Compila ogni prova senza `sorry`. Usato dal workflow; richiede Lean."""
    entries = []
    for f in sorted(Path(proofs_dir).glob("S*.lean"), key=lambda p: int(FILE_RE.match(p.name).group(1))):
        src = f.read_text(encoding="utf-8")
        entry = {"file": f.name, "statement_id": int(FILE_RE.match(f.name).group(1)), "sha256": _sha(src)}
        if lean.FORBIDDEN.search(src):
            entry["outcome"] = "skipped"
            entry["reason"] = "contiene sorry/admit/axiom"
        else:
            r = lean.check_source(src, timeout=timeout)
            entry["outcome"] = r["outcome"]
            if r.get("output"):
                entry["output"] = r["output"][-3000:]
        entries.append(entry)
    try:
        version = subprocess.run(["lean", "--version"], capture_output=True, text=True,
                                 cwd=os.environ.get("MDA_LEAN_PROJECT")).stdout.strip()
    except OSError:
        version = None
    server, repo, run_id = (os.environ.get(k) for k in ("GITHUB_SERVER_URL", "GITHUB_REPOSITORY", "GITHUB_RUN_ID"))
    report = {"generated_at": now(), "lean_version": version, "commit": os.environ.get("GITHUB_SHA"),
              "run_url": f"{server}/{repo}/actions/runs/{run_id}" if run_id else None, "entries": entries}
    Path(out).write_text(json.dumps(report, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return report


def sync(store, report_path=REPORT, proofs_dir=PROOFS_DIR, actor="lean:ci"):
    report = json.loads(Path(report_path).read_text(encoding="utf-8"))
    result = {"proved": [], "already": [], "stale": [], "mismatch": [], "failed": [], "skipped": []}
    for e in report["entries"]:
        sid = e["statement_id"]
        if e["outcome"] != "passed":
            result["skipped" if e["outcome"] == "skipped" else "failed"].append(sid)
            continue
        f = Path(proofs_dir) / e["file"]
        src = f.read_text(encoding="utf-8") if f.exists() else ""
        if _sha(src) != e["sha256"]:
            result["stale"].append(sid)
            continue
        st = store.statement(sid)
        if not lean.proof_matches_statement(st["form"], theorem_name(sid), src):
            result["mismatch"].append(sid)
            continue
        if any(ev["kind"] == "lean_proof" and ev["details"].get("sha256") == e["sha256"]
               for ev in store.evidence("statement", sid)):
            result["already"].append(sid)
            continue
        store.add_evidence("statement", sid, "lean_proof", "supports", method="lean ci (GitHub Actions)",
                           details={"sha256": e["sha256"], "file": f"lean/proofs/{e['file']}",
                                    "commit": report.get("commit"), "run_url": report.get("run_url"),
                                    "lean_version": report.get("lean_version"), "source": src},
                           actor=actor)
        if st["status"] in OPEN:
            store.set_status("statement", sid, "proved", note="prova Lean 4 controllata da GitHub Actions",
                             actor=actor)
        result["proved"].append(sid)
    return result
