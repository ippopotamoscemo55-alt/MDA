"""Reproduce the formal checks from any directory. Requires Node and Lean 4.19."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
lean = os.environ.get("LEAN", "lean")


def verify():
    with tempfile.TemporaryDirectory(prefix="mda-lean-") as work:
        env = dict(os.environ, LEAN_PATH=work)
        for name in ("Semantics", "Moves", "Neighborhood", "Masks", "Binding", "Families",
                     "Basis", "Cofinite", "Core", "Extensional", "Separation", "General", "Encoding"):
            cmd = [lean]
            if name in ("Core", "Masks", "Families", "Separation", "Cofinite"):
                cmd.extend(["-o", str(Path(work)/(name + ".olean"))])
            report = subprocess.run([*cmd, name + ".lean"], cwd=root, env=env,
                                    text=True, capture_output=True, timeout=90)
            log = report.stdout + report.stderr
            print(log, flush=True)
            if report.returncode or "sorry" in log or "axioms" not in log:
                raise RuntimeError(f"Unverified Lean module: {name}")
    subprocess.run(["node", str(root / "conformance.js")], check=True)
    subprocess.run(["node", str(root / "core_conformance.js")], check=True)
    subprocess.run([sys.executable, str(root / "check.py"), "--lean", lean], check=True)


if __name__ == "__main__":
    verify()
