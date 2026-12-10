
import sqlite3
import networkx as nx
from pathlib import Path

DB = Path.home() / "MDA" / "database" / "mda.db"


class MathematicalNetwork:

    def __init__(self):
        self.connection = sqlite3.connect(DB)
        self.create_tables()

    def create_tables(self):
        self.connection.execute("""
            CREATE TABLE IF NOT EXISTS relations (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                source_id INTEGER NOT NULL,
                target_id INTEGER NOT NULL,
                relation TEXT NOT NULL
            )
        """)
        self.connection.commit()

    def add_relation(self, source, target, relation):
        cursor = self.connection.cursor()

        source_result = cursor.execute(
            "SELECT id FROM concepts WHERE name = ?",
            (source,)
        ).fetchone()

        target_result = cursor.execute(
            "SELECT id FROM concepts WHERE name = ?",
            (target,)
        ).fetchone()

        if not source_result or not target_result:
            print("Concetto non trovato.")
            return

        cursor.execute("""
            INSERT INTO relations
            (source_id, target_id, relation)
            VALUES (?, ?, ?)
        """, (source_result[0], target_result[0], relation))

        self.connection.commit()
        print("Relazione registrata.")

    def show_network(self):
        graph = nx.DiGraph()

        concepts = self.connection.execute(
            "SELECT id, name FROM concepts"
        ).fetchall()

        for concept_id, name in concepts:
            graph.add_node(concept_id, label=name)

        relations = self.connection.execute("""
            SELECT source_id, target_id, relation
            FROM relations
        """).fetchall()

        for source, target, relation in relations:
            graph.add_edge(source, target, label=relation)

        print("\n--- RELAZIONI MATEMATICHE ---")

        for source, target, data in graph.edges(data=True):
            print(
                graph.nodes[source]["label"],
                "--",
                data["label"],
                "-->",
                graph.nodes[target]["label"]
            )

    def close(self):
        self.connection.close()


