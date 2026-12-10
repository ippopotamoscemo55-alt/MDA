"""Connessione SQLite, backup e migrazioni versionate.

Ogni modifica allo schema è una funzione in MIGRATIONS. Prima di applicare
migrazioni a un database che contiene dati viene creato un backup.
"""

import json
import shutil
import sqlite3
from datetime import datetime, timezone
from pathlib import Path

from mda import config


def now() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def dumps(value) -> str:
    return json.dumps(value, ensure_ascii=False, sort_keys=True)


def connect(path=None, *, migrate=True, backup=True) -> sqlite3.Connection:
    path = Path(path) if path is not None else config.db_path()
    if str(path) != ":memory:":
        path.parent.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(path), isolation_level=None)  # transazioni esplicite
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA foreign_keys = ON")
    if migrate:
        apply_migrations(conn, path if backup else None)
    return conn


class transaction:
    """Contesto transazionale annidabile (usa SAVEPOINT)."""

    _counter = 0

    def __init__(self, conn):
        self.conn = conn
        transaction._counter += 1
        self.name = f"sp{transaction._counter}"

    def __enter__(self):
        self.conn.execute(f"SAVEPOINT {self.name}")
        return self.conn

    def __exit__(self, exc_type, exc, tb):
        if exc_type is None:
            self.conn.execute(f"RELEASE {self.name}")
        else:
            self.conn.execute(f"ROLLBACK TO {self.name}")
            self.conn.execute(f"RELEASE {self.name}")
        return False


def backup_database(path: Path, label: str = "manual") -> Path:
    """Copia coerente del database tramite l'API di backup di SQLite."""
    path = Path(path)
    dest_dir = config.backup_dir(path)
    dest_dir.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    dest = dest_dir / f"{path.stem}-{label}-{stamp}.db"
    src = sqlite3.connect(str(path))
    try:
        dst = sqlite3.connect(str(dest))
        with dst:
            src.backup(dst)
        dst.close()
    finally:
        src.close()
    return dest


def current_version(conn) -> int:
    has = conn.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='schema_version'").fetchone()
    if not has:
        return 0
    row = conn.execute("SELECT MAX(version) FROM schema_version").fetchone()
    return row[0] or 0


def _has_user_tables(conn) -> bool:
    row = conn.execute(
        "SELECT COUNT(*) FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%'").fetchone()
    return row[0] > 0


def apply_migrations(conn, path=None) -> list:
    """Applica le migrazioni mancanti. Restituisce le versioni applicate."""
    from mda.core.migrations import MIGRATIONS

    version = current_version(conn)
    pending = [m for m in MIGRATIONS if m[0] > version]
    if not pending:
        return []
    if path is not None and str(path) != ":memory:" and Path(path).exists() and _has_user_tables(conn):
        backup_database(Path(path), f"pre-v{pending[0][0]}")
    applied = []
    for number, name, fn in pending:
        try:
            conn.execute("BEGIN")
            fn(conn)
            conn.execute(
                "CREATE TABLE IF NOT EXISTS schema_version ("
                "version INTEGER PRIMARY KEY, name TEXT NOT NULL, applied_at TEXT NOT NULL)")
            conn.execute("INSERT INTO schema_version VALUES (?, ?, ?)", (number, name, now()))
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
        applied.append(number)
    return applied
