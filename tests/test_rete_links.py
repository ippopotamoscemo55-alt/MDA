from mda.rete import importer, links
from mda.topology import bench

BASE = {"radici": [{"code": "T1", "name": "T1"}, {"code": "SUBS", "name": "Sottospazio"}],
        "nodi": [{"id": "T1", "radice": "T1", "livello": "radice", "titolo": "T1"},
                 {"id": "SUBS", "radice": "SUBS", "livello": "radice", "titolo": "Sottospazio"},
                 {"id": "T1-M1-V20", "radice": "T1", "genitore": "T1-M1", "mossa": "M1", "livello": "variazione",
                  "titolo": "La topologia cofinita non è T2", "esito": "errata", "motivo": "vedi ℝ euclidea"},
                 {"id": "T1-M2-V20", "radice": "T1", "genitore": "T1-M2", "mossa": "M2", "livello": "variazione",
                  "titolo": "Il piano di Sorgenfrey", "esito": "nota", "motivo": "m"},
                 {"id": "T1-M3-V20", "radice": "T1", "genitore": "T1-M3", "mossa": "M3", "livello": "variazione",
                  "titolo": "nulla da collegare", "esito": "nota", "motivo": "m"}]}


def test_link_auto(seeded):
    bench.seed_bench(seeded)
    importer.import_base(seeded, BASE, "t")
    c = links.link_auto(seeded)
    assert c == {"stessa_nozione": 2, "cita_esempio": 1, "controesempio_citato": 2}
    kinds = {(l["kind"], l["target_id"]) for l in links.links_for_node(seeded, "T1-M1-V20")}
    cof = seeded.object_by_spec({"base": "topological_space", "example": "cofinita"})["id"]
    assert ("controesempio_citato", cof) in kinds
    sor = [l for l in links.links_for_node(seeded, "T1-M2-V20")]
    assert len(sor) == 1  # il piano, non la retta
    assert links.link_auto(seeded) == {"stessa_nozione": 0, "cita_esempio": 0, "controesempio_citato": 0}
    assert [l["node_id"] for l in links.nodes_for(seeded, "object", cof)] == ["T1-M1-V20"]
    lid = sor[0]["id"]
    links.set_reviewed(seeded, lid, keep=False)
    assert links.links_for_node(seeded, "T1-M2-V20") == []


def test_links_in_exports(seeded, tmp_path):
    from mda.interfaces.export import rete_snapshot, snapshot
    bench.seed_bench(seeded)
    importer.import_base(seeded, BASE, "t")
    links.link_auto(seeded)
    node = [n for n in rete_snapshot(seeded)["nodi"] if n["id"] == "T1-M1-V20"][0]
    assert {l["name"] for l in node["mda"]} == {"ℕ cofinito", "ℝ euclidea"}
    cof = seeded.object_by_spec({"base": "topological_space", "example": "cofinita"})["id"]
    assert snapshot(seeded)["rete_links"][f"object:{cof}"][0]["node"] == "T1-M1-V20"


def test_cli_links(seeded):
    from mda.interfaces.cli import main
    assert main(["rete-link"]) == 0
    assert main(["rete-links"]) == 0
