import shutil
from pathlib import Path

import pytest

from mda.core.store import Store

ROOT = Path(__file__).resolve().parent.parent
LEGACY_DB = ROOT / "database" / "backups" / "mda-legacy-initial-import.db"


@pytest.fixture(autouse=True)
def isolated_env(tmp_path, monkeypatch):
    monkeypatch.setenv("MDA_DB", str(tmp_path / "db" / "mda.db"))
    monkeypatch.setenv("MDA_EXPORTS", str(tmp_path / "exports"))
    monkeypatch.setenv("MDA_LEAN_CMD", "mda-lean-not-installed")


@pytest.fixture
def store(tmp_path):
    s = Store(tmp_path / "db" / "mda.db")
    yield s
    s.close()


@pytest.fixture
def seeded(store):
    from mda.topology import kb
    kb.seed(store)
    return store


@pytest.fixture
def legacy_copy(tmp_path):
    dest = tmp_path / "legacy" / "mda.db"
    dest.parent.mkdir()
    shutil.copy(LEGACY_DB, dest)
    return dest
