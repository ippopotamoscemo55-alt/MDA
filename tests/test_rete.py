import json
from pathlib import Path

import pytest

from mda.rete import importer
from mda.rete.schema import validate_node, validate_op

FIX = Path(__file__).parent / "fixtures" / "rete"

NODE = {"id": "SCOM-M1-V30", "radice": "SCOM", "genitore": "SCOM-M1", "mossa": "M1", "var": 30,
        "autore": "claude", "variante": "v", "titolo": "t", "cambio": "c", "dopo": "d",
        "esito": "elementare", "motivo": "m", "prova": "dimostrazione"}

BASE = {"radici": [{"code": "SCOM", "name": "scomponibilità"}, {"code": "T2", "name": "Hausdorff"}],
        "nodi": [{"id": "SCOM", "radice": "SCOM", "livello": "radice", "titolo": "Scomponibilità"},
                 {"id": "SCOM-M1", "radice": "SCOM", "genitore": "SCOM", "mossa": "M1", "livello": "mossa",
                  "titolo": "classe"},
                 {"id": "SCOM-M1-V24", "radice": "SCOM", "genitore": "SCOM-M1", "mossa": "M1", "var": 24,
                  "livello": "variazione", "autore": "chatgpt", "esito": "aperta", "titolo": "domanda",
                  "stato": "proposto"}]}


def test_valid_node_passes():
    assert validate_node(NODE) == []


@pytest.mark.parametrize("change,fragment", [
    ({"esito": "teorema"}, "esito fuori vocabolario"),
    ({"esito": "nuova"}, "esito fuori vocabolario"),
    ({"prova": "intuizione"}, "prova fuori vocabolario"),
    ({"var": 5, "id": "SCOM-M1-V5"}, "≥ 20"),
    ({"genitore": "SCOM-M2"}, "genitore atteso"),
    ({"mossa": "M2"}, "mossa dell'id"),
    ({"id": "scom-m1-v30"}, "id non conforme"),
    ({"esito": "ritorno"}, "senza campo ritorno"),
    ({"stato": "verificato"}, "non può nascere verificato"),
    ({"mossa": "M19", "id": "SCOM-M19-V30", "genitore": "SCOM-M19"}, "mossa sconosciuta"),
    ({"commento": "x"}, "campi non previsti"),
])
def test_invalid_nodes(change, fragment):
    errs = validate_node({**NODE, **change})
    assert any(fragment in e for e in errs), errs


def test_missing_field_and_unknown_root():
    assert any("titolo" in e for e in validate_node({k: v for k, v in NODE.items() if k != "titolo"}))
    assert any("radice sconosciuta" in e for e in validate_node(NODE, roots={"T2"}))


def test_ops_validation():
    assert validate_op({"op": "stato", "id": "X", "stato": "verificato", "autore": "a"}) == []
    assert validate_op({"op": "stato", "id": "X", "stato": "approvato", "autore": "a"})
    assert validate_op({"op": "vota", "id": "X"})


def test_parse_rientro_tolerates_comment_and_drive_escapes():
    assert len(importer.parse_rientro((FIX / "gemini-2026-12-05-revisionato.json").read_text())) == 2
    assert importer.parse_rientro('\\[{"op":"stato","id":"A\\_B","stato":"chiuso","autore":"x"}\\]')[0]["id"] == "A_B"


def test_real_rientri_sequence(store):
    r1 = importer.import_file(store, FIX / "claude-2026-12-04.json")
    assert r1["accepted"] == ["SCOM-M1-V25", "SCOM-M1-V26"]
    assert "non presente" in r1["rejected"][0]["errors"][0]  # chiude SCOM-M1-V24: manca la rete base
    r2 = importer.import_file(store, FIX / "gemini-2026-12-05-revisionato.json")
    assert len(r2["accepted"]) == 2
    n = importer.node(store, "SCOM-M1-V25")
    assert n["stato"] == "verificato" and n["storia"][0]["autore"] == "gemini"
    assert n["ponti"] == ["SCOM-M1-V21", "SCOM-M1-V22"]
    assert importer.import_file(store, FIX / "claude-2026-12-04.json")["skipped"]


def test_author_cannot_verify_own_node(store):
    importer.import_items(store, [NODE], "a.json")
    r = importer.import_items(store, [{"op": "stato", "id": NODE["id"], "stato": "verificato",
                                       "autore": "claude"}], "b.json")
    assert "non può verificare un proprio nodo" in r["rejected"][0]["errors"][0]
    assert importer.node(store, NODE["id"])["stato"] == "proposto"


def test_duplicate_ids_first_wins(store):
    r = importer.import_items(store, [NODE, {**NODE, "titolo": "altro"}], "x.json")
    assert r["accepted"] == [NODE["id"]] and "già presente" in r["rejected"][0]["errors"][0]
    assert importer.node(store, NODE["id"])["titolo"] == "t"


def test_dry_run_saves_nothing(store, tmp_path):
    f = tmp_path / "x.json"
    f.write_text(json.dumps([NODE]))
    r = importer.import_file(store, f, dry_run=True)
    assert r["dry_run"] and r["accepted"] == [NODE["id"]]
    assert importer.node(store, NODE["id"]) is None
    assert importer.stats(store)["importazioni"] == 0


def test_base_enables_root_and_parent_checks(store):
    importer.import_base(store, BASE, "base.json")
    r = importer.import_items(store, [{**NODE, "id": "XYZ-M1-V20", "radice": "XYZ", "genitore": "XYZ-M1",
                                       "var": 20}], "x.json")
    assert any("radice sconosciuta" in e for e in r["rejected"][0]["errors"])
    r = importer.import_items(store, [{**NODE, "id": "T2-M3-V20", "radice": "T2", "genitore": "T2-M3",
                                       "mossa": "M3", "var": 20}], "x.json")
    assert any("genitore T2-M3 non presente" in e for e in r["rejected"][0]["errors"])
    # con la base presente l'op chiude reale ora passa
    r = importer.import_file(store, FIX / "claude-2026-12-04.json")
    assert r["accepted"][-1] == "op chiude SCOM-M1-V24" and not r["rejected"]
    assert importer.node(store, "SCOM-M1-V24")["stato"] == "chiuso"
    r = importer.import_file(store, FIX / "claude-2026-12-04.json", force=True)
    assert r["accepted"] == [] and len(r["rejected"]) == 3  # rielaborato: duplicati e op già applicata
    assert importer.next_free_id(store, "SCOM-M1") == "SCOM-M1-V20"


def test_export_roundtrip(store):
    importer.import_items(store, [{**NODE, "ponti": ["SCOM-M1-V25"], "definizione": "⟦x⟧"}], "x.json")
    out = importer.export_nodes(store)
    assert out[0]["ponti"] == ["SCOM-M1-V25"] and out[0]["definizione"] == "⟦x⟧"
    assert validate_node(out[0]) == []


def test_cli_rete(capsys):
    from mda.interfaces.cli import main
    assert main(["rete-import", str(FIX / "claude-2026-12-04.json"), "--dry-run"]) == 0
    assert main(["rete-import", str(FIX / "claude-2026-12-04.json"), "--strict"]) == 3
    assert main(["rete-show", "SCOM-M1-V25"]) == 0
    assert main(["rete-show", "NOPE-M1-V20"]) == 2
    assert main(["rete-list", "--esito", "elementare"]) == 0
    assert main(["rete-stats"]) == 0
    assert main(["rete-next-id", "SCOM-M1"]) == 0
