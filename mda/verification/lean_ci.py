"""Controllo Lean + Mathlib delle congetture, pensato per GitHub Actions.

Legge il database in sola lettura e non cambia alcuno stato. Per ogni
congettura con forma supportata compila l'enunciato del modello
`mda lean ID` seguito da una tattica candidata e da `#print axioms`.
Il rapporto JSON distingue le prove nel sottoinsieme automatico di
`lean.verify_proof` da quelle manuali, che richiedono revisione prima di
qualsiasi promozione. Due controlli fissi verificano il banco:
T2 => T1 deve compilare, T1 => T2 deve fallire.

Uso: MDA_LEAN_PROJECT=lean python3 -m mda.verification.lean_ci --out report.json
"""

import argparse
import json
import os
import re
import sqlite3
import sys

from mda.verification import lean

AUTOMATIC = ("infer_instance",)
# Prove manuali per forma (proprietà, costruzione). Vanno rilette a mano.
MANUAL = {
    ("normal", "closed_subspace"): "exact hs.isClosedEmbedding_subtypeVal.normalSpace",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

POSITIVE = ("theorem mda_control_pos (X : Type*) [TopologicalSpace X] [T2Space X] :\n"
            "    T1Space X := by\n  infer_instance\n")
NEGATIVE = ("theorem mda_control_neg (X : Type*) [TopologicalSpace X] [T1Space X] :\n"
            "    T2Space X := by\n  infer_instance\n")


def axioms(output, name):
    m = re.search(rf"'{name}' depends on axioms: \[([^\]]*)\]", output)
    if m:
        return sorted(a.strip() for a in m.group(1).split(",") if a.strip())
    if f"'{name}' does not depend on any axioms" in output:
        return []
    return None


def attempt(body, name):
    source = lean.HEADER + body + f"\n#print axioms {name}\n"
    res = lean.check_source(source)
    out = res.get("output", "")
    ax = axioms(out, name) if res["outcome"] == "passed" else None
    ok = res["outcome"] == "passed" and ax is not None and set(ax) <= STANDARD_AXIOMS
    return dict(outcome=res["outcome"], axioms=ax, accepted=ok, output=out[-1500:], source=source)


def candidates(db):
    conn = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
    rows = conn.execute("SELECT id, form, hypotheses, scope FROM statements "
                        "WHERE status = 'conjecture' ORDER BY id").fetchall()
    conn.close()
    for sid, form, hyps, scope in rows:
        f = json.loads(form or "null") or {}
        if f.get("type") not in ("implication", "preservation") or scope != "general" or json.loads(hyps):
            continue
        try:
            template = lean.render_statement(f, f"mda_statement_{sid}")
        except (ValueError, KeyError, TypeError):
            continue
        yield sid, f, template.removesuffix("  sorry\n")


def run(db):
    if not lean.lean_available():
        sys.exit("Lean non disponibile: nessun esito registrato")
    report = {"controls": {}, "statements": []}
    pos, neg = attempt(POSITIVE, "mda_control_pos"), attempt(NEGATIVE, "mda_control_neg")
    report["controls"] = {"T2=>T1": pos, "T1=>T2": neg}
    report["bench_ok"] = pos["accepted"] and neg["outcome"] == "failed"
    for sid, form, prefix in candidates(db):
        key = form.get("property"), form.get("construction")
        tactics = list(AUTOMATIC) + ([MANUAL[key]] if key in MANUAL else [])
        entry = {"id": sid, "form": form, "tries": []}
        for tactic in tactics:
            r = attempt(prefix + "  " + tactic + "\n", f"mda_statement_{sid}")
            entry["tries"].append({"tactic": tactic, **r})
            if r["accepted"]:
                entry["result"] = "automatic" if tactic in AUTOMATIC else "manual_review"
                break
        entry.setdefault("result", "open")
        report["statements"].append(entry)
        print(sid, key, entry["result"], flush=True)
    return report


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--db", default=os.environ.get("MDA_DB", "database/mda.db"))
    ap.add_argument("--out", default="lean-report.json")
    args = ap.parse_args(argv)
    report = run(args.db)
    with open(args.out, "w", encoding="utf-8") as fh:
        json.dump(report, fh, ensure_ascii=False, indent=1)
    print("banco:", "ok" if report["bench_ok"] else "NON valido")
    return 0 if report["bench_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
