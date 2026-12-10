import sqlite3
from pathlib import Path
from datetime import datetime

DB = Path.home() / "MDA" / "database" / "mda.db"


class TransformationEngine:

    def __init__(self):
        self.connection = sqlite3.connect(DB)
        self.create_tables()

    def create_tables(self):
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS transformations (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT NOT NULL,
                description TEXT,
                source_id INTEGER NOT NULL,
                result_id INTEGER NOT NULL,
                created_at TEXT
            )
        """)
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS relations (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                source_id INTEGER NOT NULL,
                target_id INTEGER NOT NULL,
                relation TEXT NOT NULL
            )
        """)
        self.connection.commit()

    def apply(self, name, description, source, result):
        cursor = self.connection.cursor()

        source_id = cursor.execute(
            "SELECT id FROM concepts WHERE name = ?", (source,)
        ).fetchone()

        result_id = cursor.execute(
            "SELECT id FROM concepts WHERE name = ?", (result,)
        ).fetchone()

        if source_id is None or result_id is None:
            print("Errore: uno dei concetti non esiste.")
            return

        cursor.execute("""
            INSERT INTO transformations
            (name, description, source_id, result_id, created_at)
            VALUES (?, ?, ?, ?, ?)
        """, (
            name, description, source_id[0], result_id[0],
            datetime.now().isoformat()
        ))

        cursor.execute("""
            INSERT INTO relations (source_id, target_id, relation)
            VALUES (?, ?, ?)
        """, (
            source_id[0], result_id[0],
            f"trasformazione: {name}"
        ))

        self.connection.commit()
        print(f"Trasformazione registrata: {name}")
        print("Relazione aggiunta automaticamente alla rete.")

    def show(self):
        results = self.connection.execute("""
            SELECT transformations.name,
                   transformations.description,
                   source.name,
                   target.name
            FROM transformations
            JOIN concepts AS source
                ON transformations.source_id = source.id
            JOIN concepts AS target
                ON transformations.result_id = target.id
        """).fetchall()

        print("\n--- TRASFORMAZIONI MATEMATICHE ---")
        for name, description, source, target in results:
            print(f"\n{name}: {source} → {target}")
            print(description)

    def close(self):
        self.connection.close()
