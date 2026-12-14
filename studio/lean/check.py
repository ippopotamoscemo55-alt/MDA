"""Rebuild and check a reference campaign with a local Lean 4 installation."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SAMPLE = ROOT.parent/'examples'/'campagna-T1.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_one(exe, path):
    proc = subprocess.run([exe, str(path)], capture_output=True, text=True, timeout=60, cwd=ROOT)
    log = proc.stdout + proc.stderr
    if proc.returncode or 'sorry' in log or 'depends on axioms' not in log or (path.name.startswith('Case') and "'MDAWitness.certificate'" not in log):
        raise RuntimeError(f'{path.name}: {log[:400]}')
    return {'sha256': sha(path), 'axioms': [line for line in log.splitlines() if 'depends on axioms' in line]}


def audit(exe):
    version = subprocess.check_output([exe,'--version'],text=True).strip()
    general = compile_one(exe, ROOT/'Separation.lean')
    example = compile_one(exe, ROOT/'Sierpinski.lean')
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        # Negative control: reject a certificate whose conclusion equals its premise.
        bad = folder/'Invalid.lean'
        bad.write_text((ROOT/'Sierpinski.lean').read_text().replace('(!conclusion)', '(!premise)'))
        proc = subprocess.run([exe,str(bad)],capture_output=True,text=True,timeout=60)
        if not proc.returncode or 'decide' not in proc.stdout + proc.stderr:
            raise RuntimeError("The negative control did not fail as expected")
        dest = folder/'certs'
        subprocess.run(['node',str(ROOT/'replay.js'),str(SAMPLE),str(dest)],check=True)
        # Keep the executable formulas, corrupt only the claimed input text.
        first = (dest/'Case001.lean').read_text()
        changed = first.replace('theorem certificate : Refuted model premise conclusion "', 'theorem certificate : Refuted model premise conclusion "wrong ', 1)
        if changed == first:
            raise RuntimeError("Missing canonical statement")
        bad.write_text(changed)
        proc = subprocess.run([exe,str(bad)],capture_output=True,text=True,timeout=60)
        if proc.returncode != 1 or 'type mismatch' not in proc.stdout + proc.stderr:
            raise RuntimeError("Statement mismatch was not rejected as expected")
        checks = json.loads((dest/'index.json').read_text())
        if len(checks)!=66:
            raise RuntimeError("Unexpected number of reference witnesses")
        for item in checks:
            item.update(compile_one(exe,dest/item['name']))
        return dict(version=version, sample_sha256=sha(SAMPLE),general=general,example=example,
                    negative_control='rejected',checks=checks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--lean',default='lean')
    parser.add_argument('--save',action='store_true',help='write checked receipts to audit.json')
    args = parser.parse_args()
    result = audit(args.lean)
    if args.save:
        (ROOT/'audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['version'],len(result['checks']),'witnesses accepted; negative control rejected')


def verify_receipts(receipts):
    """Check exact sources and witness coordinates, without trusting file names."""
    if (receipts['sample_sha256'] != sha(SAMPLE)
            or receipts['general']['sha256'] != sha(ROOT/'Separation.lean')
            or receipts['example']['sha256'] != sha(ROOT/'Sierpinski.lean')
            or receipts['negative_control'] != 'rejected'):
        raise ValueError('Lean source or campaign changed. Repeat the Lean audit.')
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)/'certs'
        subprocess.run(['node',str(ROOT/'replay.js'),str(SAMPLE),str(dest)],
                       check=True, capture_output=True)
        cases = json.loads((dest/'index.json').read_text())
        if len(cases) != 66 or len(receipts['checks']) != len(cases):
            raise ValueError('Incomplete Lean receipts')
        for case, receipt in zip(cases,receipts['checks']):
            if (any(receipt[k] != v for k,v in case.items())
                    or sha(dest/case['name']) != receipt['sha256']):
                raise ValueError('Mismatched Lean receipt '+case['name'])
