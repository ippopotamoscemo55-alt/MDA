import sqlite3
from pathlib import Path
from datetime import datetime

DB = Path.home() / "MDA" / "database" / "mda.db"


class VariationGenerator:

    def __init__(self):
        self.connection = sqlite3.connect(DB)
        self.create_table()

    def create_table(self):
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS variations (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                source_id INTEGER NOT NULL,
                generated_name TEXT NOT NULL,
                transformation TEXT NOT NULL,
                description TEXT,
                status TEXT DEFAULT 'da esaminare',
                created_at TEXT
            )
        """)
        self.connection.commit()

    def generate(self, source, name, transformation, description):
        cursor = self.connection.cursor()

        source_id = cursor.execute(
            "SELECT id FROM concepts WHERE name = ?",
            (source,)
        ).fetchone()

        if source_id is None:
            print("Errore: concetto di partenza non trovato.")
            return

        cursor.execute("""
            INSERT INTO variations
            (source_id, generated_name, transformation,
             description, created_at)
            VALUES (?, ?, ?, ?, ?)
        """, (
            source_id[0],
            name,
            transformation,
            description,
            datetime.now().isoformat()
        ))

        self.connection.commit()
        print(f"Variazione generata: {name}")
        print("Stato: da esaminare (non è un risultato dimostrato).")

    def show(self):
        results = self.connection.execute("""
            SELECT concepts.name, variations.generated_name,
                   variations.transformation, variations.description,
                   variations.status
            FROM variations
            JOIN concepts ON variations.source_id = concepts.id
        """).fetchall()

        print("\n--- VARIAZIONI MATEMATICHE ---")

        for source, name, transformation, description, status in results:
            print(f"\n{source} → {name}")
            print(f"Trasformazione: {transformation}")
            print(f"Descrizione: {description}")
            print(f"Stato: {status}")

    def close(self):
        self.connection.close()


if __name__ == "__main__":
    generator = VariationGenerator()

    generator.generate(
        "Spazio topologico",
        "Spazio topologico quoziente",
        "Identificazione",
        "Possibile spazio ottenuto identificando punti tramite una relazione di equivalenza."
    )

    generator.show()
    generator.close()
