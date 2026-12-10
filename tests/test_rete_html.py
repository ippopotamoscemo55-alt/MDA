import json

import pytest

from mda.rete import html_extract, importer

DATI = {
    "radici": [{"id": "SCOM", "nome": "Scomponibili", "zona": "g5", "def": "definizione"},
               {"id": "T2", "nome": "T2", "zona": "g3", "def": "Hausdorff"}],
    "zone": [{"id": "g5", "nome": "Nucleo"}, {"id": "g3", "nome": "Separazione"}],
    "mosse": {f"M{i}": f"mossa {i}" for i in range(1, 19)},
    "primo": {"SCOM": "≈classe;confronto", "T2": ""},
    "varianti": [{"id": "SCOM-M1-V1", "radice": "SCOM", "genitore": "SCOM-M1", "mossa": "M1", "var": 1,
                  "autore": "chatgpt", "titolo": "base", "dopo": "d", "esito": "aperta", "motivo": "m",
                  "stato": "proposto", "fonte": "base"}],
    "check": [["SCOM-M1", "nucleo", "desc", "prossimo"]],
    "checkmove": [f"cm{i}" for i in range(1, 13)],
    "tasks": [{"id": "T01", "agent": "claude", "zona": "g5", "titolo": "compito", "desc": "d", "acc": "a",
               "stato": "da fare", "prio": 1}],
    "chiusi": {"SCOM-M1-V1": "SCOM-M1-V20"},
}

NODE = {"id": "SCOM-M1-V20", "titolo": "t", "dopo": "d", "esito": "elementare", "motivo": "m",
        "prova": "dimostrazione", "ponti": "T2-M13-V20, SCOM-M1-V1"}

RIENTRI = "\n".join([
    "// gemini 2026-12-05",
    json.dumps([NODE, dict(NODE), {"id": "SCOM-M1-V21", "titolo": "t", "dopo": "d", "esito": "inventato",
                                   "motivo": "m"}]),
    "// claude 2026-12-06",
    json.dumps([{"id": "T2-M13-V20", "titolo": "t", "dopo": "d", "esito": "nota", "motivo": "m", "var": 20},
                {"op": "stato", "id": "SCOM-M1-V20", "stato": "verificato"},
                {"op": "stato", "id": "T2-M13-V20", "stato": "verificato"},
                {"op": "compito", "id": "T02", "titolo": "nuovo"}]),
    "// rotto",
    "[{\"id\": ]",
])


def page(dati=DATI, rientri=RIENTRI):
    return ('<html><script>var x=\'<script type="application\\/json" id="rientri">[1]\';</script>'
            f'<script type="application/json" id="dati">{json.dumps(dati, ensure_ascii=False)}</script>'
            f'<script type="application/json" id="rientri">{rientri}</script></html>')


@pytest.fixture
def html_file(tmp_path):
    p = tmp_path / "rete-variazioni.html"
    p.write_text(page(), encoding="utf-8")
    return p


def test_extract_ignores_escaped_decoy():
    dati, rientri = html_extract.extract(page())
    assert dati["radici"][0]["id"] == "SCOM"
    blocks, errors = html_extract.scan_blocks(rientri)
    assert [b["label"] for b in blocks] == ["gemini 2026-12-05", "claude 2026-12-06"]
    assert len(errors) == 1 and errors[0]["label"] == "rotto"


def test_normalize_fills_from_id_and_label():
    n = html_extract.normalize(NODE, "gemini 2026-12-05")
    assert (n["radice"], n["genitore"], n["mossa"], n["autore"]) == ("SCOM", "SCOM-M1", "M1", "gemini")
    assert n["ponti"] == ["T2-M13-V20", "SCOM-M1-V1"] and n["stato"] == "proposto"


def test_import_html(store, html_file):
    r = html_extract.import_html(store, html_file)
    s = importer.stats(store)
    assert s["radici"] == 2 and s["radici_provvisorie"] == 0
    # 2 radici + 24 mosse + M13 creata al bisogno; 1 base + 2 dai rientri; 12 checkpoint
    assert s["per_livello"] == {"radice": 2, "mossa": 25, "variazione": 3, "checkpoint": 12}
    assert importer.node(store, "SCOM-M1")["titolo"] == "classe"
    assert importer.node(store, "SCOM-M1")["extra"]["ricostruito"] is True
    rejected = {x["item"]: x["errors"] for x in r["rejected"]}
    assert "id già presente nella rete" in " ".join(rejected["SCOM-M1-V20"]) or \
        "id ripetuto nello stesso rientro" in " ".join(rejected["SCOM-M1-V20"])
    assert any("esito" in e for e in rejected["SCOM-M1-V21"])
    # gemini ha scritto SCOM-M1-V20, claude lo verifica; T2-M13-V20 è di claude: respinto
    assert importer.node(store, "SCOM-M1-V20")["stato"] == "verificato"
    assert importer.node(store, "T2-M13-V20")["stato"] == "proposto"
    assert any("proprio nodo" in e for e in rejected["op stato T2-M13-V20"])
    assert importer.node(store, "SCOM-M1-V1")["stato"] == "chiuso"
    assert s["compiti"] == 2
    assert importer.node(store, "SCOM-M1-V20")["ponti"] == ["SCOM-M1-V1", "T2-M13-V20"]
    assert html_extract.import_html(store, html_file)["skipped"]


def test_import_html_refuses_non_empty_network(store, html_file, tmp_path):
    html_extract.import_html(store, html_file)
    other = tmp_path / "altro.html"
    other.write_text(page(rientri=""), encoding="utf-8")
    with pytest.raises(ValueError):
        html_extract.import_html(store, other)


def test_cli_rete_html(html_file):
    from mda.interfaces.cli import main
    assert main(["rete-html", str(html_file), "--strict"]) == 3
    assert main(["rete-html", str(html_file)]) == 0
