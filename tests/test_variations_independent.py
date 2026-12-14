"""Classificazione indipendente delle 24 formule di variations.py.

Le definizioni sotto usano solo la lista degli aperti. Il confronto copre tutte
le topologie fino a cinque punti a meno di omeomorfismo: è un controllo
finito, non una prova delle schede di interpretation().
"""
from mda.exploration.variations import evaluate, grammar, interpretation
from mda.topology.finite import topologies_up_to_homeomorphism


def props(space):
    n, opens = space.n, set(space.opens())
    full = (1 << n) - 1
    pts = range(n)
    bit = lambda x: 1 << x

    def cl(a):
        return min((full ^ u for u in opens if not (full ^ u) & ~full and a & ~(full ^ u) == 0),
                   key=lambda c: bin(c).count("1"))

    pairs = [(x, y) for x in pts for y in pts if x != y]
    nb = lambda x: [u for u in opens if u & bit(x)]
    t0 = all(any(bool(u & bit(x)) != bool(u & bit(y)) for u in opens) for x, y in pairs)
    t1 = all(full ^ bit(x) in opens for x in pts)
    t2 = all(any(not u & v for u in nb(x) for v in nb(y)) for x, y in pairs)
    t2h = all(any(not cl(u) & cl(v) for u in nb(x) for v in nb(y)) for x, y in pairs)
    td = all(any(u & cl(bit(x)) == bit(x) for u in nb(x)) for x in pts)
    thalf = all(bit(x) in opens or full ^ bit(x) in opens for x in pts)
    discrete = all(bit(x) in opens for x in pts)
    return {"T₀": t0, "T₁": t1, "T₂": t2, "Chiusure disgiunte": t2h, "T_D": td,
            "T₁⁄₂": thalf, "Discreto": discrete, "Al più un punto": n <= 1}


def test_24_formulas_match_independent_definitions():
    spaces = [s for n in range(6) for s in topologies_up_to_homeomorphism(n)]
    assert len(spaces) == 186  # incluso lo spazio vuoto
    formulas = list(grammar())
    assert len(formulas) == 24
    for s in spaces:
        p = props(s)
        for f in formulas:
            name, _ = interpretation(f["order"], f["condition"])
            assert evaluate(s, f["order"], f["condition"]) == p[name], (f["id"], name, s.describe())


def test_chain_is_strict_on_finite_spaces_where_expected():
    spaces = [s for n in range(6) for s in topologies_up_to_homeomorphism(n)]
    table = [props(s) for s in spaces]
    # Implicazioni della catena verificate sul campione.
    order = ["T₀", "T_D", "T₁⁄₂", "T₁", "T₂", "Chiusure disgiunte", "Discreto", "Al più un punto"]
    for p in table:
        for a, b in zip(order[1:], order):
            assert not p[a] or p[b], (a, b)
    # Nel finito T₁, T₂, chiusure disgiunte e discreto coincidono.
    assert all(p["T₁"] == p["Discreto"] == p["T₂"] == p["Chiusure disgiunte"] for p in table)
