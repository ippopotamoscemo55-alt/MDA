"""Reproduce the formal checks from any directory. Requires Node and Lean 4.19."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")


def verify(phase="all"):
    if phase not in ("all", "proofs", "conformance"):
        raise ValueError(phase)
    print(f"Verification phase: {phase}", flush=True)
    if phase != "proofs":
        for path in (root/"emit.js", root.parent/"gap.js", root.parent/"corpus.json",
                     root/"trees.js", root/"Sierpinski.lean", root.parent/"examples"/"campagna-T1.json"):
            if not path.is_file():
                raise FileNotFoundError(path)

    # DecideJs, ValidateJs, ParseJs, ConcreteJs, CompareJs, SignatureJs e WitnessJs sono generati da engine.js: i file nel repository devono coincidere.
    for preset, target in (("decide", "DecideJs.lean"), ("validate", "ValidateJs.lean"), ("parse", "ParseJs.lean"),
                           ("concrete", "ConcreteJs.lean"), ("compare", "CompareJs.lean"),
                           ("signature", "SignatureJs.lean"), ("witness", "WitnessJs.lean")):
        generated = subprocess.run(["node", str(root / "extract.js")], check=True, capture_output=True, text=True,
                                   env=dict(os.environ, MDA_EXTRACT=preset)).stdout
        if generated != (root / target).read_text():
            raise RuntimeError(f"{target} non corrisponde a engine.js: rigenera con MDA_EXTRACT={preset} node studio/lean/extract.js")
        print(f"{target} rigenerato da engine.js: identico", flush=True)
    generated = subprocess.run(["node", str(root.parent.parent/"experiments"/"operators.js"), "--lean"],
                               check=True, capture_output=True, text=True).stdout
    if generated != (root/"OperatorTable.lean").read_text():
        raise RuntimeError("OperatorTable.lean does not match the discovered transitions")
    generated = subprocess.run(["node", str(root.parent.parent/"experiments"/"order.js"), "--lean"],
                               check=True, capture_output=True, text=True).stdout
    if generated != (root/"OperatorOrder.lean").read_text():
        raise RuntimeError("OperatorOrder.lean does not match the derived inclusions")
    with tempfile.TemporaryDirectory(prefix="mda-lean-") as work:
        env = dict(os.environ, LEAN_PATH=work)
        for name in ("Semantics", "Moves", "Neighborhood", "Masks", "Binding", "Families",
                     "Basis", "Cofinite", "Core", "Extensional", "Separation", "General", "Substitution", "ParallelSubst", "Alpha", "Discovery", "Modal", "Reindex", "Projection", "Filtration", "FiniteLaw", "OperatorRules", "OperatorTable", "OperatorOrder", "LocalConnection", "CoverPoint", "MoveProof", "FiniteGap", "Encoding", "Transfer", "Sample", "Decision", "DecisionChecks", "Budget", "Word32", "Store", "NeighborhoodFold", "Mutable", "Validate", "Tables", "Bits", "Parse", "Lex", "Visits", "JsLib", "JsRun", "DecideJs", "DecideLink", "ValidateJs", "ValidateLink", "ValidateQuant", "ParseJs", "ParseLink", "Pipeline", "QuantBody", "ParseTV", "ConcreteJs", "GenLink", "GenQuant", "PipelineGen", "ConcreteTerm", "CompareJs", "CompareLink", "Signature", "ExtractedScan", "VisitStability", "Campaign",
                     "SignatureJs", "SignatureLink", "WitnessJs", "WitnessLink"):
            # All conformance scripts still run. Omit only modules outside
            # their import closure when resuming after the proof phase.
            if phase == "conformance" and name in {
                "ValidateQuant", "ParseLink", "Pipeline", "QuantBody", "ParseTV",
                "GenLink", "GenQuant", "PipelineGen", "ConcreteTerm", "VisitStability",
                "Campaign", "SignatureLink"
            }:
                continue
            cmd = [lean]
            if name in ("Core", "Masks", "Families", "Separation", "Cofinite", "General", "Substitution", "ParallelSubst", "Alpha", "Discovery", "Modal", "Reindex", "Projection", "Filtration", "FiniteLaw", "OperatorRules", "OperatorTable", "Extensional", "Encoding", "Transfer", "Decision", "Budget", "Word32", "Store", "NeighborhoodFold", "Mutable", "Validate", "Tables", "Parse", "Lex", "Visits", "JsLib", "JsRun", "DecideJs", "DecideLink", "ValidateJs", "ValidateLink", "ValidateQuant", "ParseJs", "ParseLink", "Pipeline", "ConcreteJs", "GenLink", "GenQuant", "PipelineGen", "CompareJs", "CompareLink", "Signature", "ExtractedScan", "VisitStability", "Campaign", "SignatureJs", "WitnessJs", "WitnessLink"):
                cmd.extend(["-o", str(Path(work)/(name + ".olean"))])
            report = subprocess.run([*cmd, name + ".lean"], cwd=root, env=env,
                                    text=True, capture_output=True, timeout=1800)
            log = report.stdout + report.stderr
            print(log, flush=True)
            if report.returncode or "sorry" in log or "axioms" not in log:
                raise RuntimeError(f"Unverified Lean module: {name}")
        if phase == "proofs":
            print("Proof phase only. Conformance tests not run.", flush=True)
            return
        subprocess.run(["node", "--test", str(root.parent.parent / "experiments" / "test_alpha.js")],
                       env=dict(env, MDA_ALPHA_LEAN=lean), check=True)
        for script in ("store_conformance.js", "table_conformance.js", "path_conformance.js"):
            subprocess.run(["node", str(root/script)],env=env,check=True)
        subprocess.run(["node", str(root/"budget_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"validate_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"validatejs_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"parsejs_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"gens_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"compare_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"signaturejs_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"witness_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"signature_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"tables_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"parse_conformance.js")],env=env,check=True)
        subprocess.run(["node", str(root/"visits_conformance.js")],env=env,check=True)
        # Reuse the compiled transfer theorem for every historical witness.
        cases = Path(work)/"cases"
        subprocess.run(["node", str(root/"replay.js"), str(root.parent/"examples/campagna-T1.json"),
                        str(cases)],check=True)
        batch = ["import Transfer"]
        for file in sorted(cases.glob("Case*.lean")):
            source = file.read_text()
            if not source.startswith((root/"Core.lean").read_text()):
                raise RuntimeError("Unexpected certificate prelude")
            batch.extend(["namespace "+file.stem,source[source.index("namespace MDAWitness"):],
                          "open MDAWitness",
                          "example : ¬ (∀ (X : Type) (s : MDA.Space X), MDA.General.satisfies s premise → MDA.General.satisfies s conclusion) := MDA.Transfer.reject certificate",
                          "end "+file.stem])
        if len(batch)!=1+66*5:
            raise RuntimeError("Unexpected transfer count")
        suite = Path(work)/"Refutations.lean"
        suite.write_text("\n".join(batch))
        result = subprocess.run([lean,str(suite)],env=env,capture_output=True,text=True,timeout=120)
        if result.returncode or "sorry" in result.stdout+result.stderr:
            raise RuntimeError((result.stdout+result.stderr)[:900])
        print("66 universal implications refuted from finite certificates",flush=True)
    subprocess.run(["node", str(root / "conformance.js")], check=True)
    subprocess.run(["node", str(root / "core_conformance.js")], check=True)
    subprocess.run([sys.executable, str(root / "check.py"), "--lean", lean], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--phase", choices=("all", "proofs", "conformance"), default="all")
    verify(parser.parse_args().phase)
