"""Integration with MDA Python and the portable application's actual JS engine."""
from pathlib import Path
import json
import shutil
import subprocess
import pytest
from mda.topology import finite

STUDIO = Path(__file__).resolve().parents[1] / "studio"


def test_space_snapshot_and_portable_build():
    models = json.loads((STUDIO / 'spaces.json').read_text())
    assert models == [list(s.minimal_opens) for s in finite.spaces_up_to(5, min_n=0)]
    import runpy
    render = runpy.run_path(str(STUDIO / 'build.py'))['render']
    assert (STUDIO / 'MDA-Studio.html').read_text(encoding="utf-8") == render()


@pytest.mark.skipif(not shutil.which("node"), reason="Node required")
def test_studio_against_python():
    tests = {
        "T0": "(all x X (all y X (ex U O (imp (not (eq x y)) (not (iff (in x U) (in y U)))))))",
        "T1": "(all x X (closed (sing x)))",
        "T2": "(all x X (all y X (ex U O (ex V O (imp (not (eq x y)) (and (in x U) (and (in y V) (disj U V))))))))",
        "regular": "(all x X (all F C (ex U O (ex V O (imp (not (in x F)) (and (in x U) (and (sub F V) (disj U V))))))))",
        "normal": "(all A C (all B C (ex U O (ex V O (imp (disj A B) (and (sub A U) (and (sub B V) (disj U V))))))))",
        "discrete": "(all A S (open A))",
    }
    for key, source in tests.items():
        cmd = subprocess.run(["node", "runner.js"], cwd=STUDIO, capture_output=True, text=True,
                             input=json.dumps(dict(source=source, depth=0, size=5, max=1)),
                             timeout=20, check=True)
        row = json.loads(cmd.stdout.splitlines()[0])["row"]
        expected = ''.join(str(int(finite.has(s, key))) for s in finite.spaces_up_to(5, min_n=0))
        assert row["bits"] == expected, key


def test_changed_lean_receipt_rejected():
    import runpy
    verify = runpy.run_path(str(STUDIO / 'lean/check.py'))['verify_receipts']
    audit = json.loads((STUDIO / 'lean/audit.json').read_text())
    audit['checks'][0]['direction'] = 'back'
    with pytest.raises(ValueError, match='Mismatched'):
        verify(audit)
    audit['general']['sha256'] = '0'*64
    with pytest.raises(ValueError, match='source'):
        verify(audit)
