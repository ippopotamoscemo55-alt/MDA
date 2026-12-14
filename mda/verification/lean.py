"""Integrazione con Lean 4 (+ Mathlib) come verificatore formale.

Lean non gira nel container di sviluppo e probabilmente nemmeno in Termux:
il modulo rileva se è disponibile e, se non lo è, lo dichiara senza
simulare esiti. Una prova è accettata solo se Lean termina con codice 0,
il sorgente non contiene `sorry`/`admit` e l'output non segnala `sorry`.

Configurazione:
  MDA_LEAN_CMD      comando (default: "lake env lean")
  MDA_LEAN_PROJECT  progetto Lean con Mathlib in cui eseguire il comando
"""

import os
import re
import shlex
import shutil
import subprocess
import tempfile
from pathlib import Path

MATHLIB_CLASS = {
    "T0": "T0Space", "T1": "T1Space", "T2": "T2Space",
    "regular": "RegularSpace",   # in Mathlib RegularSpace non include T1, come in MDA
    "normal": "NormalSpace",     # in Mathlib NormalSpace non include T1 (T4Space = T1 + normale)
    "connected": "ConnectedSpace", "compact": "CompactSpace", "discrete": "DiscreteTopology",
    "indiscrete": "MdaIndiscrete",  # Mathlib non ha una classe: definita nel preambolo
}

# Definizione di "indiscreto" usata quando l'enunciato la richiede. Fa parte
# dell'enunciato: chi rivede una prova deve rivedere anche questa definizione.
INDISCRETE_PRELUDE = """/-- Spazio indiscreto: gli unici aperti sono ∅ e X. -/
class MdaIndiscrete (X : Type*) [TopologicalSpace X] : Prop where
  isOpen_trivial : ∀ s : Set X, IsOpen s → s = ∅ ∨ s = Set.univ

"""


def lean_command():
    return shlex.split(os.environ.get("MDA_LEAN_CMD", "lake env lean"))


def lean_available():
    cmd = lean_command()
    return shutil.which(cmd[0]) is not None


def _cls(p):
    if p not in MATHLIB_CLASS:
        raise ValueError(f"nessuna classe Mathlib associata a '{p}'")
    return MATHLIB_CLASS[p]


def render_statement(form, name):
    """Enunciato Lean 4 con `sorry` al posto della prova."""
    if form["type"] == "implication":
        hyps = " ".join(f"[{_cls(p)} X]" for p in form["premises"])
        return (f"theorem {name} (X : Type*) [TopologicalSpace X] {hyps} :\n"
                f"    {_cls(form['conclusion'])} X := by\n  sorry\n")
    p, c = _cls(form["property"]), form["construction"]
    if c == "subspace":
        return f"theorem {name} (X : Type*) [TopologicalSpace X] [{p} X] (s : Set X) :\n    {p} s := by\n  sorry\n"
    if c in ("open_subspace", "closed_subspace"):
        h = "IsOpen" if c == "open_subspace" else "IsClosed"
        return (f"theorem {name} (X : Type*) [TopologicalSpace X] [{p} X] (s : Set X) (hs : {h} s) :\n"
                f"    {p} s := by\n  sorry\n")
    if c == "quotient":
        return (f"theorem {name} (X : Type*) [TopologicalSpace X] [{p} X] (r : Setoid X) :\n"
                f"    {p} (Quotient r) := by\n  sorry\n")
    if c in ("product", "disjoint_union"):
        op = "×" if c == "product" else "⊕"
        return (f"theorem {name} (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] [{p} X] [{p} Y] :\n"
                f"    {p} (X {op} Y) := by\n  sorry\n")
    raise ValueError(f"costruzione non supportata: {c}")


HEADER = "import Mathlib\n\n"


def involved(form):
    return list(form["premises"]) + [form["conclusion"]] if form["type"] == "implication" else [form["property"]]


def render_header(form):
    return HEADER + (INDISCRETE_PRELUDE if "indiscrete" in involved(form) else "")


def statement_prefix(form, name):
    """Testo che una prova deve contenere all'inizio: preambolo ed enunciato fino a ":= by"."""
    st = render_statement(form, name)
    return render_header(form) + st[:st.index(":= by") + len(":= by")]


def proof_matches_statement(form, name, source):
    return source.startswith(statement_prefix(form, name)) and not FORBIDDEN.search(source)
FORBIDDEN = re.compile(r"\b(sorry|admit)\b|^\s*axiom\s", re.MULTILINE)


def check_source(source, timeout=600):
    """Esegue Lean sul sorgente. Restituisce dict con 'outcome' in
    {'unavailable', 'rejected_source', 'passed', 'failed', 'timeout'}."""
    if FORBIDDEN.search(source):
        return {"outcome": "rejected_source", "reason": "il sorgente contiene sorry/admit/axiom"}
    if not lean_available():
        return {"outcome": "unavailable", "reason": f"comando non trovato: {lean_command()[0]}"}
    project = os.environ.get("MDA_LEAN_PROJECT")
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "MdaCheck.lean"
        f.write_text(source, encoding="utf-8")
        try:
            proc = subprocess.run([*lean_command(), str(f)], capture_output=True, text=True,
                                  timeout=timeout, cwd=project or None)
        except subprocess.TimeoutExpired:
            return {"outcome": "timeout"}
    out = (proc.stdout + proc.stderr)[-4000:]
    if proc.returncode == 0 and "sorry" not in out:
        return {"outcome": "passed", "output": out}
    return {"outcome": "failed", "returncode": proc.returncode, "output": out}


def verify_proof(store, sid, proof_source, actor="lean"):
    """proof_source: file Lean completo (senza `sorry`) che dimostra l'enunciato."""
    result = check_source(proof_source)
    if result["outcome"] == "unavailable":
        return result
    verdict = "supports" if result["outcome"] == "passed" else "inconclusive"
    store.add_evidence("statement", sid, "lean_proof", verdict, method=" ".join(lean_command()),
                       details={**result, "source": proof_source}, actor=actor)
    if verdict == "supports" and store.statement(sid)["status"] in ("hypothesis", "conjecture", "verified"):
        store.set_status("statement", sid, "proved", note="prova Lean 4 accettata", actor=actor)
    return result
