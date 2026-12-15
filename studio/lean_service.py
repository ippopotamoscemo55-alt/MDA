"""Local certificate checking. No raw proof, path or command from HTTP."""
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading

ROOT = Path(__file__).resolve().parent
SLOT = threading.BoundedSemaphore(1)


@lru_cache(maxsize=128)
def check_source(binary, version, source, expected):
    with tempfile.TemporaryDirectory(prefix="mda-") as work:
        Path(work, "Check.lean").write_bytes(source)
        result = subprocess.run([binary, "-j1", "Check.lean"], cwd=work,
                                capture_output=True, timeout=25)
    log = (result.stdout + result.stderr).decode(errors="replace")
    if result.returncode or "sorry" in log or ("'"+expected+"'") not in log:
        return "unverified"
    return "verified"


def verify_request(data):
    if not isinstance(data, dict) or data.get("kind") not in ("finite", "cofinite", "logic", "general", "transfer", "decision", "path", "gap", "sample"):
        raise ValueError("Tipo di verifica non supportato.")
    if set(data) != ({"kind","source"} if data["kind"] == "gap"
                     else {"kind","left","right","size"} if data["kind"] == "sample"
                     else {"kind","sources"} if data["kind"] == "path"
                     else {"kind","index","n","opens","source","value"} if data["kind"] == "decision"
                     else {"kind","left","right","witness"} if data["kind"] in ("finite","transfer")
                     else {"kind","left","right"}):
        raise ValueError("Sono ammessi solo i dati della formula e del modello.")
    if not SLOT.acquire(timeout=30):
        return {"status":"busy"}
    try:
        built = subprocess.run(["node", "--max-old-space-size=128", str(ROOT/"lean/emit.js")],
                               input=json.dumps(data).encode(), capture_output=True, timeout=8)
        if built.returncode or not 0 < len(built.stdout) <= 256000:
            return {"status":"unsupported"}
        binary = os.environ.get("LEAN", "lean")
        version = subprocess.run([binary, "--version"], capture_output=True, text=True,
                                 timeout=5, check=True).stdout.strip()
        expected = {"sample":"MDASample.result","gap":"MDAGap.result","path":"MDAPath.result","decision":"MDAResult.result","transfer":"MDAWitness.refutation","general":"MDA.General.selected","logic":"general","cofinite":"experiment","finite":"MDAWitness.certificate"}[data["kind"]]
        status = check_source(binary, version, built.stdout, expected)
        return {"status":status, "version":version, "theorem":expected,
                "sha256":hashlib.sha256(built.stdout).hexdigest()}
    except subprocess.TimeoutExpired:
        return {"status":"timeout"}
    except (OSError, subprocess.CalledProcessError):
        return {"status":"unavailable"}
    finally:
        SLOT.release()
