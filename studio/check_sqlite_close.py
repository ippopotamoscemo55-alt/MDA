"""Verifica il rilascio del file SQLite anche senza garbage collection."""
import os
import sqlite3
import tempfile
from pathlib import Path


def check():
    with tempfile.TemporaryDirectory() as home:
        os.environ["MDA_STUDIO_HOME"] = home
        import server
        server.init()
        with server.db() as connection:
            connection.execute("INSERT INTO runs VALUES ('ok', 1, '{}')")
        closed(connection)
        try:
            with server.db() as failed:
                failed.execute("INSERT INTO runs VALUES ('rollback', 2, '{}')")
                raise ValueError("errore simulato")
        except ValueError as exc:
            if str(exc) != "errore simulato":
                raise
        closed(failed)
        with server.db() as reader:
            assert reader.execute("SELECT id FROM runs").fetchall() == [('ok',)]
        closed(reader)
        Path(home, "runs.sqlite3").unlink()
    print("SQLite OK: commit, rollback, chiusura e rimozione del database temporaneo")


def closed(connection):
    try:
        connection.execute("SELECT 1")
    except sqlite3.ProgrammingError:
        return
    raise AssertionError("Connessione SQLite ancora aperta")


if __name__ == "__main__":
    check()
