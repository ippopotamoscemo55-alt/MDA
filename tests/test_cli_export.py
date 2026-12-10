import json
import re
import subprocess
import sys
from pathlib import Path

from mda.core.migrations import MIGRATIONS
from mda.interfaces.cli import main

ROOT = Path(__file__).resolve().parent.parent


def test_cli_workflow(capsys, tmp_path):
    assert main(["init"]) == 0
    assert main(["status"]) == 0
    assert main(["add-object", "Spazio di Alexandrov", "--kind", "structure",
                 "--definition", "intersezioni arbitrarie di aperti sono aperte"]) == 0
    assert main(["add-object", "Spazio di Alexandrov"]) == 2  # duplicato
    assert main(["add-statement", "T0 implica T1?", "--implication", "T0:T1", "--status", "conjecture"]) == 0
    out = capsys.readouterr().out
    sid = int(re.search(r"Enunciato #(\d+)", out).group(1))
    assert main(["verify", str(sid), "--max-n", "3"]) == 0
    assert main(["statement", str(sid), "-v"]) == 0
    assert "risultato confutato" in capsys.readouterr().out
    assert main(["set-status", "statement", str(sid), "proved"]) == 2
    assert main(["doctor"]) == 0
    assert main(["export"]) == 0
    assert main(["history", "--limit", "5"]) == 0


def test_export_html_embeds_valid_data(seeded, tmp_path):
    from mda.interfaces.export import export_html, export_json
    html = export_html(seeded, tmp_path / "m.html").read_text(encoding="utf-8")
    blob = re.search(r'<script id="mda-data" type="application/json">(.*?)</script>', html, re.S).group(1)
    data = json.loads(blob)
    assert len(data["objects"]) == seeded.counts()["objects"]
    assert "/*__MDA_DATA__*/" not in html
    assert json.loads(export_json(seeded, tmp_path / "m.json").read_text())["schema_version"] == MIGRATIONS[-1][0]


def test_launcher_script(tmp_path):
    r = subprocess.run([str(ROOT / "mda.sh"), "--db", str(tmp_path / "l.db"), "status"],
                       capture_output=True, text=True)
    assert r.returncode == 0 and f"schema v{MIGRATIONS[-1][0]}" in r.stdout


def test_export_rete_html(store, tmp_path):
    from mda.interfaces.export import export_rete_html, rete_snapshot
    from mda.rete import importer
    importer.import_base(store, {"radici": [{"code": "SCOM", "name": "Scomponibili"}],
                                 "nodi": [{"id": "SCOM", "radice": "SCOM", "livello": "radice"},
                                          {"id": "SCOM-M1-V1", "radice": "SCOM", "genitore": "SCOM-M1", "mossa": "M1",
                                           "livello": "variazione", "titolo": "</script>", "esito": "aperta"}]}, "t")
    snap = rete_snapshot(store)
    assert [n["id"] for n in snap["nodi"]] == ["SCOM", "SCOM-M1-V1"] and snap["radici"][0]["code"] == "SCOM"
    html = export_rete_html(store, tmp_path / "r.html").read_text(encoding="utf-8")
    data = html.split('id="rete-data" type="application/json">', 1)[1].split("</script>", 1)[0]
    assert json.loads(data)["nodi"][1]["titolo"] == "</script>"
