import sqlite3
import argparse
from pathlib import Path
from datetime import datetime

DB = Path.home() / "MDA" / "database" / "mda.db"


class MathematicalFormalizer:

    def __init__(self):
        self.connection = sqlite3.connect(DB)
        self.create_table()

    def create_table(self):
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS formalizations (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                variation_id INTEGER NOT NULL,
                definition TEXT NOT NULL,
                assumptions TEXT,
                target_property TEXT,
                notes TEXT,
                status TEXT DEFAULT 'draft',
                created_at TEXT NOT NULL
            )
        """)
        self.connection.commit()

    def add(self, variation_id, definition, assumptions,
            target_property, notes):

        cursor = self.connection.cursor()

        variation = cursor.execute(
            "SELECT generated_name FROM variations WHERE id = ?",
            (variation_id,)
        ).fetchone()

        if variation is None:
            print("Errore: variazione non trovata.")
            return

        cursor.execute("""
            INSERT INTO formalizations (
                variation_id, definition, assumptions,
                target_property, notes, created_at
            )
            VALUES (?, ?, ?, ?, ?, ?)
        """, (
            variation_id,
            definition,
            assumptions,
            target_property,
            notes,
            datetime.now().isoformat()
        ))

        self.connection.commit()

        print("\nFormalizzazione registrata.")
        print("Oggetto:", variation[0])
        print("Stato: bozza, da verificare.")

    def show(self, formalization_id):
        row = self.connection.execute("""
            SELECT
                f.id, v.generated_name, f.definition,
                f.assumptions, f.target_property,
                f.notes, f.status, f.created_at
            FROM formalizations AS f
            JOIN variations AS v
                ON f.variation_id = v.id
            WHERE f.id = ?
        """, (formalization_id,)).fetchone()

        if row is None:
            print("Formalizzazione non trovata.")
            return

        print("\n--- SCHEDA DI FORMALIZZAZIONE ---")
        print("ID:", row[0])
        print("Oggetto:", row[1])
        print("Definizione:", row[2])
        print("Ipotesi:", row[3])
        print("Proprietà da studiare:", row[4])
        print("Osservazioni:", row[5])
        print("Stato:", row[6])
        print("Data:", row[7])

    def list_all(self):
        rows = self.connection.execute("""
            SELECT f.id, v.generated_name, f.status
            FROM formalizations AS f
            JOIN variations AS v
                ON f.variation_id = v.id
            ORDER BY f.id
        """).fetchall()

        print("\n--- FORMALIZZAZIONI ---")

        if not rows:
            print("Nessuna formalizzazione registrata.")

        for row in rows:
            print(
                f"ID {row[0]} | {row[1]} | Stato: {row[2]}"
            )

    def close(self):
        self.connection.close()


if __name__ == "__main__":

    parser = argparse.ArgumentParser()
    parser.add_argument(
        "action",
        choices=["add", "list", "show"]
    )
    parser.add_argument("--id", type=int)

    args = parser.parse_args()
    system = MathematicalFormalizer()

    if args.action == "add":
        if args.id is None:
            print("Indica l'ID della variazione con --id.")
        else:
            print("\nNuova formalizzazione")
            definition = input("Definizione: ").strip()
            assumptions = input("Ipotesi: ").strip()
            target = input("Proprietà da studiare: ").strip()
            notes = input("Osservazioni: ").strip()

            if not definition:
                print("La definizione non può essere vuota.")
            else:
                system.add(
                    args.id,
                    definition,
                    assumptions,
                    target,
                    notes
                )

    elif args.action == "list":
        system.list_all()

    elif args.action == "show":
        if args.id is None:
            print("Indica l'ID con --id.")
        else:
            system.show(args.id)

    system.close()
