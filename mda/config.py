"""Percorsi e impostazioni. Nessun percorso è cablato sulla home dell'utente."""

import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def db_path() -> Path:
    """Database attivo: variabile MDA_DB, altrimenti database/mda.db nel repository."""
    env = os.environ.get("MDA_DB")
    return Path(env).expanduser() if env else ROOT / "database" / "mda.db"


def backup_dir(db: Path) -> Path:
    return db.parent / "backups"


def exports_dir() -> Path:
    env = os.environ.get("MDA_EXPORTS")
    return Path(env).expanduser() if env else ROOT / "exports"
