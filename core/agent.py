
import sqlite3
from pathlib import Path
from datetime import datetime

BASE = Path.home() / "MDA"
DB = BASE / "database" / "mda.db"


class MathematicalAgent:

    def __init__(self):
        self.connection = sqlite3.connect(DB)
        self.create_database()

    def create_database(self):
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS concepts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                name TEXT UNIQUE NOT NULL,
                description TEXT,
                created_at TEXT
            )
        """)
        self.connection.commit()

    def add_concept(self, name, description):
        try:
            self.connection.execute(
                """INSERT INTO concepts
                (name, description, created_at)
                VALUES (?, ?, ?)""",
                (name, description, datetime.now().isoformat())
            )
            self.connection.commit()
            print(f"Concetto registrato: {name}")

        except sqlite3.IntegrityError:
            print("Questo concetto esiste già.")

    def show_concepts(self):
        results = self.connection.execute(
            "SELECT id, name, description FROM concepts"
        ).fetchall()

        print("\n--- RETE MATEMATICA ---")

        for concept in results:
            print(f"{concept[0]} | {concept[1]}")
            print(f"    {concept[2]}")

    def close(self):
        self.connection.close()


if __name__ == "__main__":
    agent = MathematicalAgent()

    print("\nMDA - Mathematical Discovery Agent")
    print("Sistema inizializzato.\n")

    agent.add_concept(
        "Spazio topologico",
        "Insieme dotato di una topologia."
    )

    agent.show_concepts()
    agent.close()

