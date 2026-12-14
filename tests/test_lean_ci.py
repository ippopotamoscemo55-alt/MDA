from mda.verification import lean, lean_ci


def fake(source, timeout=600):
    name = source.rsplit("#print axioms ", 1)[1].strip()
    if "[T1Space X] :\n    T2Space" in source or "sorry" in source:
        return {"outcome": "failed", "output": "error"}
    return {"outcome": "passed", "output": f"'{name}' depends on axioms: [propext, Quot.sound]"}


def test_report_uses_db_readonly(monkeypatch, tmp_path):
    monkeypatch.setattr(lean, "check_source", fake)
    monkeypatch.setattr(lean, "lean_available", lambda: True)
    report = lean_ci.run("database/mda.db")
    assert report["bench_ok"]
    by_id = {e["id"]: e for e in report["statements"]}
    assert by_id[45]["result"] == "automatic"
    assert by_id[45]["tries"][0]["source"].startswith(lean.HEADER + "theorem mda_statement_45")


def test_axioms_parsing():
    assert lean_ci.axioms("'a' depends on axioms: [propext, sorryAx]", "a") == ["propext", "sorryAx"]
    assert lean_ci.axioms("'a' does not depend on any axioms", "a") == []
    assert lean_ci.axioms("", "a") is None
