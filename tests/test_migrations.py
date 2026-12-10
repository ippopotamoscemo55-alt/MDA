import sqlite3

from mda.core.db import connect, current_version
from mda.core.migrations import MIGRATIONS
from mda.core.store import Store


def tables(conn):
    return {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'")}


def test_fresh_database_has_latest_schema_and_no_legacy_tables(tmp_path):
    conn = connect(tmp_path / "x.db")
    assert current_version(conn) == MIGRATIONS[-1][0]
    t = tables(conn)
    assert {"objects", "statements", "evidence", "events", "relation_types"} <= t
    assert not any(name.startswith("legacy_") for name in t)


def test_migrations_are_idempotent(tmp_path):
    connect(tmp_path / "x.db").close()
    conn = connect(tmp_path / "x.db")
    assert conn.execute("SELECT COUNT(*) FROM schema_version").fetchone()[0] == len(MIGRATIONS)


def test_legacy_database_is_backed_up_and_fully_migrated(legacy_copy):
    raw = sqlite3.connect(legacy_copy)
    legacy_counts = {t: raw.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
                     for t in ("concepts", "variations", "formalizations", "review_history")}
    raw.close()

    s = Store(legacy_copy)
    backups = list((legacy_copy.parent / "backups").glob("*.db"))
    assert len(backups) == 1

    # i dati originali restano intatti nelle tabelle legacy_*
    for t, n in legacy_counts.items():
        assert s.conn.execute(f"SELECT COUNT(*) FROM legacy_{t}").fetchone()[0] == n

    objs = {o["name"]: o for o in s.objects()}
    assert {"Spazio topologico", "Spazio quoziente", "Spazio topologico quoziente"} <= set(objs)
    assert all(o["status"] == "generated" for o in objs.values())
    assert objs["Spazio topologico quoziente"]["provenance"] == "legacy:variations:1"

    # 'Quoziente' e 'Quoziente test' sono la stessa derivazione: una sola riga
    assert len(s.derivations()) == 1
    rels = {(r["source_name"], r["type"], r["target_name"]) for r in s.relations()}
    assert ("Spazio topologico quoziente", "possible_duplicate_of", "Spazio quoziente") in rels
    # la relazione riflessiva legacy non è migrata ma è registrata
    assert s.conn.execute("SELECT COUNT(*) FROM events WHERE action='legacy_self_relation_skipped'").fetchone()[0] == 1

    f = s.formalizations(object_id=objs["Spazio topologico quoziente"]["id"])
    assert len(f) == 1 and f[0]["status"] == "draft"
    hist = s.status_history("object", objs["Spazio topologico quoziente"]["id"])
    assert hist[0]["new_status"] == "conjecture" and hist[0]["actor"] == "legacy"


def test_failed_migration_rolls_back(tmp_path, monkeypatch):
    from mda.core import migrations

    def boom(conn):
        conn.execute("CREATE TABLE should_not_exist (x)")
        raise RuntimeError("boom")

    latest = migrations.MIGRATIONS[-1][0]
    monkeypatch.setattr(migrations, "MIGRATIONS", migrations.MIGRATIONS + [(99, "boom", boom)])
    import pytest
    with pytest.raises(RuntimeError):
        connect(tmp_path / "y.db")
    conn = connect(tmp_path / "y.db", migrate=False)
    assert "should_not_exist" not in tables(conn)
    assert current_version(conn) == latest
