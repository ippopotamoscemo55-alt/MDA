import pytest

from mda.verification import lean_ci, lean_import


def _report(store, sid, tactic="infer_instance"):
    src = lean_import.expected_source(store, sid, tactic)
    return {"bench_ok": True,
            "environment": {"github_run_id": "1", "github_sha": "abc", "lean": "Lean 4.19.0", "mathlib": "v4.19.0"},
            "statements": [{"id": sid, "tries": [{"tactic": tactic, "accepted": True,
                                                   "axioms": ["propext"], "source": src}]}]}


@pytest.fixture
def store(tmp_path):
    import shutil, sqlite3
    from pathlib import Path
    from mda.core.store import Store
    dst = tmp_path / "copy.db"
    src = sqlite3.connect(f"file:{Path(__file__).parent.parent / 'database' / 'mda.db'}?mode=ro", uri=True)
    out = sqlite3.connect(dst)
    src.backup(out)
    out.close(); src.close()
    s = Store(dst)
    yield s
    s.close()


def _conjecture(store):
    return 45


def test_plan_promotes_only_automatic(store):
    sid = _conjecture(store)
    assert lean_import.plan(store, _report(store, sid))[0]["promote"]
    manual = _report(store, sid, "exact foo")
    assert not lean_import.plan(store, manual)[0]["promote"]


def test_plan_rejects_altered_source_and_bad_bench(store):
    sid = _conjecture(store)
    r = _report(store, sid)
    r["statements"][0]["tries"][0]["source"] += "-- altro\n"
    with pytest.raises(ValueError):
        lean_import.plan(store, r)
    r = _report(store, sid)
    r["bench_ok"] = False
    with pytest.raises(ValueError):
        lean_import.plan(store, r)


def test_parse_log_reads_marker():
    assert lean_import.parse_log("x\n2026 " + lean_ci.MARK + '{"a":1}\n') == {"a": 1}
