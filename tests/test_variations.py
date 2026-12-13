from collections import Counter
import json
from pathlib import Path

import pytest

from mda.exploration import separation as lab, variations as var
from mda.topology import finite


def test_replay_prior_pending():
    d = lab.analyze(4)["experiments"]
    assert d["prior_groups"] == 7
    assert len(d["prior_pending"]) == 40
    assert d["totals"] == {"deduced": 696, "catalog": 144, "finite": 56}
    assert Counter(c["status"] for c in d["prior_pending"]) == {"deduced": 16, "catalog": 24}
    for r in d["prior_pending"]:
        assert "compact" in r["premises"]
        if r["target"] == "discrete":
            assert r["examples"] == ["interval"]
        else:
            assert r["status"] == "deduced"
            assert r["target"] in ("regular", "normal")


def test_sierpinski_closure():
    s = finite.FiniteSpace.from_opens(2, [0, 1, 3])
    assert var.evaluate(s, "xyUV", "distinguish")
    assert not var.evaluate(s, "xyUV", "closures")
    assert not var.evaluate(s, "xyUV", "disjoint")
    with pytest.raises(ValueError):
        var.evaluate(s, "xxUV", "closures")


def test_each_formula_against_independent_characterization():
    # Controllo separato su aperti e chiusi rappresentati come insiemi.
    d = lab.analyze(5)
    forms = d["variations"]["formulas"]
    assert len({f["id"] for f in forms}) == len(forms) == 24
    assert len({f["group"] for f in forms}) == 4
    assert len({f["name"] for f in forms}) == 8
    for s in finite.spaces_up_to(5, min_n=0):
        points = set(range(s.n))
        opens = [set(o) for o in s.describe()["opens"]]
        closed = [points - o for o in opens]
        discrete = len(opens) == 2**s.n
        expected = {
            "T₀": len({tuple(x in u for u in opens) for x in points}) == s.n,
            "T_D": all(any(u & c == {x} for u in opens for c in closed) for x in points),
            "T₁⁄₂": all({x} in opens or {x} in closed for x in points),
            "T₁": all({x} in closed for x in points),
            "T₂": discrete, "Chiusure disgiunte": discrete,
            "Discreto": discrete, "Al più un punto": s.n <= 1,
        }
        for f in forms:
            assert var.evaluate(s, f["order"], f["condition"]) == expected[f["name"]], (s, f)


def test_parent_edges_are_monotone_on_sample():
    data = lab.analyze(3)["variations"]
    forms = data["formulas"]
    ids = [f["id"] for f in forms]
    for i, f in enumerate(forms):
        assert bool(f["parents"]) == (i != 0)
        for parent in f["parents"]:
            j = ids.index(parent["id"])
            assert j < i
            for profile in data["profiles"]:
                assert not profile["values"][i] or profile["values"][j]


def test_demo_reproduces_computed_data():
    base = Path(__file__).resolve().parents[1] / "docs" / "demo"
    archived = json.loads((base / "lab.json").read_text(encoding="utf-8"))
    assert len(archived.pop("notes")) == 17
    assert archived == json.loads(json.dumps(lab.analyze(5)))


def test_chain_consistency():
    v = lab.analyze(4)["variations"]
    levels = [r["name"] for r in v["chain"]]
    assert len(set(levels)) == len(levels) == 8
    for edge in v["chain"][1:]:
        assert edge["witness"] and edge["reason"] and edge["example"]
    for row in v["profiles"]:
        for i, f in enumerate(v["formulas"]):
            if row["values"][i]:
                for j, g in enumerate(v["formulas"]):
                    if levels.index(f["name"]) >= levels.index(g["name"]):
                        assert row["values"][j]
