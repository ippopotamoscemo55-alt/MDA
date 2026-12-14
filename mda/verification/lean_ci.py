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
# Prove manuali per forma (proprietà, costruzione), in ordine di tentativo.
# Vanno rilette a mano prima di qualsiasi promozione.
_SUM_T0 = """rw [t0Space_iff_inseparable]
rintro (a | a) (b | b) h
· rw [Topology.IsEmbedding.inl.toIsInducing.inseparable_iff] at h; rw [h.eq]
· exact absurd ((h.mem_open_iff isOpen_range_inl).1 ⟨a, rfl⟩) (by simp)
· exact absurd ((h.mem_open_iff isOpen_range_inr).1 ⟨a, rfl⟩) (by simp)
· rw [Topology.IsEmbedding.inr.toIsInducing.inseparable_iff] at h; rw [h.eq]"""
_SUM_T1 = """refine ⟨fun z => ?_⟩
rcases z with x | y <;> rw [isClosed_sum_iff]
· refine ⟨?_, ?_⟩
  · have e : (Sum.inl ⁻¹' {Sum.inl x} : Set X) = {x} := by ext; simp
    rw [e]; exact isClosed_singleton
  · have e : (Sum.inr ⁻¹' {(Sum.inl x : X ⊕ Y)} : Set Y) = ∅ := by ext; simp
    rw [e]; exact isClosed_empty
· refine ⟨?_, ?_⟩
  · have e : (Sum.inl ⁻¹' {(Sum.inr y : X ⊕ Y)} : Set X) = ∅ := by ext; simp
    rw [e]; exact isClosed_empty
  · have e : (Sum.inr ⁻¹' {Sum.inr y} : Set Y) = {y} := by ext; simp
    rw [e]; exact isClosed_singleton"""
_SUM_REG = """apply RegularSpace.of_exists_mem_nhds_isClosed_subset
rintro (x | x) s hs
· obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset (continuous_inl.continuousAt.preimage_mem_nhds hs)
  exact ⟨Sum.inl '' t, Topology.IsOpenEmbedding.inl.isOpenMap.image_mem_nhds ht,
    Topology.IsClosedEmbedding.inl.isClosedMap _ htc, by rintro _ ⟨y, hy, rfl⟩; exact hts hy⟩
· obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset (continuous_inr.continuousAt.preimage_mem_nhds hs)
  exact ⟨Sum.inr '' t, Topology.IsOpenEmbedding.inr.isOpenMap.image_mem_nhds ht,
    Topology.IsClosedEmbedding.inr.isClosedMap _ htc, by rintro _ ⟨y, hy, rfl⟩; exact hts hy⟩"""
_SUM_NOR = """refine ⟨fun s t hs ht hst => ?_⟩
obtain ⟨U1, V1, hU1, hV1, hsU1, htV1, hUV1⟩ :=
  normal_separation (hs.preimage continuous_inl) (ht.preimage continuous_inl) (hst.preimage _)
obtain ⟨U2, V2, hU2, hV2, hsU2, htV2, hUV2⟩ :=
  normal_separation (hs.preimage continuous_inr) (ht.preimage continuous_inr) (hst.preimage _)
unfold SeparatedNhds
refine ⟨Sum.inl '' U1 ∪ Sum.inr '' U2, Sum.inl '' V1 ∪ Sum.inr '' V2,
  (Topology.IsOpenEmbedding.inl.isOpenMap _ hU1).union (Topology.IsOpenEmbedding.inr.isOpenMap _ hU2),
  (Topology.IsOpenEmbedding.inl.isOpenMap _ hV1).union (Topology.IsOpenEmbedding.inr.isOpenMap _ hV2),
  ?_, ?_, ?_⟩
· rintro (x | x) hx
  · exact Or.inl ⟨x, hsU1 hx, rfl⟩
  · exact Or.inr ⟨x, hsU2 hx, rfl⟩
· rintro (x | x) hx
  · exact Or.inl ⟨x, htV1 hx, rfl⟩
  · exact Or.inr ⟨x, htV2 hx, rfl⟩
· rw [Set.disjoint_left]
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) (⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩)
  · cases hxy; exact Set.disjoint_left.1 hUV1 hx hy
  · cases hxy
  · cases hxy
  · cases hxy; exact Set.disjoint_left.1 hUV2 hx hy"""
MANUAL = {
    ("normal", "closed_subspace"): ["exact hs.isClosedEmbedding_subtypeVal.normalSpace"],
    ("T0", "disjoint_union"): [_SUM_T0],
    ("T1", "disjoint_union"): [
        """refine ⟨fun z => ?_⟩
rcases z with x | y
· rw [← Set.image_singleton]; exact Topology.IsClosedEmbedding.inl.isClosedMap _ isClosed_singleton
· rw [← Set.image_singleton]; exact Topology.IsClosedEmbedding.inr.isClosedMap _ isClosed_singleton""",
        _SUM_T1],
    ("regular", "disjoint_union"): [_SUM_REG],
    ("normal", "disjoint_union"): [_SUM_NOR],
    ("discrete", "quotient"): [
        "exact ⟨eq_bot_of_singletons_open fun q => isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_discrete _)⟩",
        "exact ⟨eq_bot_of_singletons_open fun q => (isOpen_coinduced).2 (isOpen_discrete _)⟩",
    ],
}


def indent(tactic):
    return "".join("  " + line + "\n" for line in tactic.splitlines())


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Regole di compattezza usate dal laboratorio (COMPACT_RULES in separation.py).
RULES = {
    "compact+T2=>regular": ("theorem mda_rule_1 (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :\n"
                            "    RegularSpace X := by\n  infer_instance\n", "mda_rule_1"),
    "compact+regular=>normal": ("theorem mda_rule_2 (X : Type*) [TopologicalSpace X] [CompactSpace X] [RegularSpace X] :\n"
                                "    NormalSpace X := by\n  infer_instance\n", "mda_rule_2"),
}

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


def environment():
    """Provenienza: run di Actions, commit, versione di Lean e revisione di Mathlib."""
    import subprocess
    env = {k.lower(): os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_SHA")}
    try:
        env["lean"] = subprocess.run([*lean.lean_command(), "--version"], capture_output=True, text=True,
                                     cwd=os.environ.get("MDA_LEAN_PROJECT") or None, timeout=120).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        env["lean"] = None
    manifest = os.path.join(os.environ.get("MDA_LEAN_PROJECT", "."), "lake-manifest.json")
    if os.path.exists(manifest):
        with open(manifest, encoding="utf-8") as fh:
            env["mathlib"] = next((p.get("rev") for p in json.load(fh).get("packages", [])
                                   if p.get("name") == "mathlib"), None)
    return env


def compact(report):
    """Rapporto senza i registri di compilazione, da stampare nel log del job."""
    out = {k: v for k, v in report.items() if k != "statements"}
    out["statements"] = [{**e, "tries": [{k: v for k, v in t.items() if k != "output"} for t in e["tries"]]}
                         for e in report["statements"]]
    for group in ("controls", "rules"):
        out[group] = {k: {x: y for x, y in v.items() if x != "output"} for k, v in report.get(group, {}).items()}
    return out


MARK = "MDA-LEAN-REPORT "


def run(db):
    if not lean.lean_available():
        sys.exit("Lean non disponibile: nessun esito registrato")
    report = {"controls": {}, "statements": [], "environment": environment()}
    pos, neg = attempt(POSITIVE, "mda_control_pos"), attempt(NEGATIVE, "mda_control_neg")
    report["controls"] = {"T2=>T1": pos, "T1=>T2": neg}
    report["bench_ok"] = pos["accepted"] and neg["outcome"] == "failed"
    for key, (body, name) in RULES.items():
        report.setdefault("rules", {})[key] = r = attempt(body, name)
        print("regola", key, "accettata" if r["accepted"] else "non accettata", flush=True)
    for sid, form, prefix in candidates(db):
        key = form.get("property"), form.get("construction")
        tactics = list(AUTOMATIC) + MANUAL.get(key, [])
        entry = {"id": sid, "form": form, "tries": []}
        for tactic in tactics:
            r = attempt(prefix + indent(tactic), f"mda_statement_{sid}")
            entry["tries"].append({"tactic": tactic, **r})
            if not r["accepted"] and tactic not in AUTOMATIC:
                err = [l for l in r["output"].splitlines() if "error" in l][:3]
                print("  tentativo manuale fallito:", " | ".join(err)[:600], flush=True)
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
    print(MARK + json.dumps(compact(report), ensure_ascii=False, separators=(",", ":")), flush=True)
    return 0 if report["bench_ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
