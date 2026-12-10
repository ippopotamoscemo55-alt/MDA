import sqlite3
import argparse
from pathlib import Path
from datetime import datetime

DB = Path.home() / "MDA" / "database" / "mda.db"

STATUSES = [
    "candidate",
    "definition_formalized",
    "conjecture",
    "verified_result",
    "theorem",
    "known_in_literature",
    "rejected"
]


class ReviewSystem:

    def __init__(self):
        self.connection = sqlite3.connect(DB)
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS review_history (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                variation_id INTEGER NOT NULL,
                old_status TEXT,
                new_status TEXT NOT NULL,
                note TEXT,
                reviewed_at TEXT NOT NULL
            )
        """)
        self.connection.commit()

    def list_variations(self):
        rows = self.connection.execute("""
            SELECT id, generated_name, transformation, status
            FROM variations
            ORDER BY id
        """).fetchall()

        print("\n--- CANDIDATI MATEMATICI ---")

        if not rows:
            print("Nessuna variazione registrata.")

        for row in rows:
            print(
                f"\nID: {row[0]} | {row[1]}"
                f"\nTrasformazione: {row[2]}"
                f"\nStato: {row[3]}"
            )

    def classify(self, variation_id, new_status, note):
        if new_status not in STATUSES:
            print("Stato non valido.")
            print("Stati disponibili:", ", ".join(STATUSES))
            return

        cursor = self.connection.cursor()

        row = cursor.execute(
            "SELECT status FROM variations WHERE id = ?",
            (variation_id,)
        ).fetchone()

        if row is None:
            print("Variazione non trovata.")
            return

        old_status = row[0]

        cursor.execute("""
            UPDATE variations
            SET status = ?
            WHERE id = ?
        """, (new_status, variation_id))

        cursor.execute("""
            INSERT INTO review_history
            (variation_id, old_status, new_status, note, reviewed_at)
            VALUES (?, ?, ?, ?, ?)
        """, (
            variation_id,
            old_status,
            new_status,
            note,
            datetime.now().isoformat()
        ))

        self.connection.commit()
        print(f"Variazione {variation_id} aggiornata.")
        print(f"{old_status} → {new_status}")

    def history(self, variation_id):
        rows = self.connection.execute("""
            SELECT old_status, new_status, note, reviewed_at
            FROM review_history
            WHERE variation_id = ?
            ORDER BY id
        """, (variation_id,)).fetchall()

        print(f"\n--- STORICO VARIAZIONE {variation_id} ---")

        for old, new, note, date in rows:
            print(f"\n{date}")
            print(f"{old} → {new}")
            print(f"Motivazione: {note}")

    def close(self):
        self.connection.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=["list", "set", "history"])
    parser.add_argument("id", nargs="?", type=int)
    parser.add_argument("status", nargs="?")
    parser.add_argument("note", nargs="*", default=[])

    args = parser.parse_args()
    system = ReviewSystem()

    if args.action == "list":
        system.list_variations()

    elif args.action == "set":
        if args.id is None or args.status is None or not args.note:
            print("Uso: set ID STATO MOTIVAZIONE")
        else:
            system.classify(args.id, args.status, " ".join(args.note))

    elif args.action == "history":
        if args.id is None:
            print("Indica l'ID della variazione.")
        else:
            system.history(args.id)

    system.close()
