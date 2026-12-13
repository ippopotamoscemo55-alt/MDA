import hashlib
import json
from itertools import combinations, permutations, product
from pathlib import Path

import pytest

from mda.exploration import separation as lab
from mda.exploration.preservation_notes import ARGS, notes
from mda.interfaces.cli import main
from mda.topology import finite


def direct(n, opens):
    # Definizioni su insiemi, indipendenti dai predicati sugli intorni minimi.
    X = frozenset(range(n))
    O = [frozenset(u) for u in opens]
    C = [X - u for u in O]
    def separate(a, b):
        return any(a <= u and b <= v and not u & v for u, v in product(O, repeat=2))
    return dict(T0=all(any((x in u) != (y in u) for u in O) for x, y in combinations(X, 2)),
                T1=all({x} in C for x in X),
                T2=all(separate({x}, {y}) for x, y in combinations(X, 2)),
                regular=all(separate({x}, c) for x in X for c in C if x not in c),
                normal=all(separate(c, d) for c, d in combinations(C, 2) if not c & d),
                discrete=len(O) == 2**n, compact=True)


def test_all_profiles():
    data = lab.analyze(5)
    assert data["counts"] == [1, 1, 3, 9, 33, 139]
    profiles = set()
    for s in finite.spaces_up_to(5, min_n=0):
        vals = direct(s.n, s.describe()["opens"])
        assert vals == {p: finite.has(s, p) for p in lab.BASE}
        profiles.add(tuple(p for p in lab.BASE if vals[p]))
    assert profiles == {v["atoms"] for v in data["profiles"]}


def test_complete_matrix():
    data = lab.analyze(4)
    assert len(data["rows"]) == 110
    assert {(r["a"], r["b"]) for r in data["rows"]} == set(permutations(lab.FORMS, 2))
    for r in data["rows"]:
        assert r["status"] != "conflict"
        if r["witness"]:
            w = r["witness"]
            profile = lab.profile(direct(w["points"], w["opens"]))
            assert r["a"] in profile and r["b"] not in profile
        for key in r["examples"]:
            profile = lab.profile(data["catalog"][key]["props"])
            assert r["a"] in profile and r["b"] not in profile


def test_separation_conventions():
    r = {(x["a"], x["b"]): x for x in lab.analyze(3)["rows"]}
    assert r["T1", "T2"]["status"] == "catalog"
    assert "cofinita" in r["T1", "T2"]["examples"]
    assert r["N0", "regular"]["witness"]["points"] == 2
    assert r["R0", "T2"]["steps"]
    assert r["N1", "T2"]["steps"]
    assert not lab.analyze(1)["totals"].get("finite")


def test_conflicting_rule(monkeypatch):
    monkeypatch.setattr(lab, "RULES", lab.RULES + [(("T0",), "T1", "regola falsa")])
    assert lab.analyze(2)["totals"]["conflict"] > 0


@pytest.mark.parametrize("limit", [0, -1, 6, True, 2.5])
def test_limits(limit):
    with pytest.raises(ValueError):
        lab.analyze(limit)


def test_persistence_without_promotions(store, tmp_path):
    for prop, cons in ARGS:
        store.add_statement("</script><script>unexpected()</script>", status="conjecture",
                            form=dict(type="preservation", property=prop, construction=cons))
    assert len(notes(store)) == 17
    before = store.statements()
    a = lab.run(store, 2, tmp_path)
    b = lab.run(store, 2, tmp_path)
    assert a["sha256"] == b["sha256"] and a["run"] != b["run"]
    assert store.statements() == before
    html = Path(a["html"])
    assert "unexpected()" in html.read_text() and html.read_text().count("</script>") == 1
    assert hashlib.sha256(html.with_name("lab.json").read_bytes()).hexdigest() == a["sha256"]
    assert store.runs()[-1]["finished_at"]
    html.write_text("manual edit")
    with pytest.raises(ValueError):
        lab.run(store, 2, tmp_path)
    assert html.read_text() == "manual edit"


def test_lab_cli(tmp_path, capsys):
    assert main(["lab", "--max-n", "2", "--out", str(tmp_path)]) == 0
    summary = json.loads(capsys.readouterr().out)
    assert summary["counts"] == [1, 1, 3]
    assert Path(summary["html"]).is_file()
