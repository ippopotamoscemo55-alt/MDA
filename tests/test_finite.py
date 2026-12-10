from itertools import combinations

import pytest

from mda.topology import finite as F


@pytest.mark.parametrize("n,labeled,classes,t0", [(1, 1, 1, 1), (2, 4, 3, 3), (3, 29, 9, 19), (4, 355, 33, 219)])
def test_counts_match_oeis(n, labeled, classes, t0):
    # OEIS A000798, A001930, A001035
    tops = F.all_topologies(n)
    assert len(tops) == labeled
    assert len(F.topologies_up_to_homeomorphism(n)) == classes
    assert sum(F.is_t0(s) for s in tops) == t0


def sierpinski():
    return F.FiniteSpace.from_opens(2, [0, 0b10, 0b11])  # aperti: vuoto, {1}, {0,1}


def test_sierpinski_properties():
    s = sierpinski()
    assert F.is_t0(s) and not F.is_t1(s) and F.is_connected(s)
    assert F.is_normal(s) and not F.is_regular(s)


def test_invalid_family_rejected():
    with pytest.raises(ValueError):
        F.FiniteSpace.from_opens(2, [0, 0b01, 0b10])  # manca l'unione
    with pytest.raises(ValueError):
        F.FiniteSpace(2, (0b11, 0b01))  # U_1 non contiene 1


def brute_opens(space):
    return set(space.opens())


def test_subspace_matches_definition():
    for s in F.all_topologies(3):
        for a in range(1, 8):
            sub = F.subspace(s, a)
            pts = list(F.bits(a))
            expected = set()
            for o in s.opens():
                m = 0
                for i, p in enumerate(pts):
                    if (o >> p) & 1:
                        m |= 1 << i
                expected.add(m)
            assert brute_opens(sub) == expected


def test_quotient_matches_definition():
    for s in F.all_topologies(3):
        opens = set(s.opens())
        for blocks in F.partitions(3):
            q = F.quotient(s, blocks)
            expected = set()
            for v in range(1 << len(blocks)):
                pre = sum(b for j, b in enumerate(blocks) if (v >> j) & 1)
                if pre in opens:
                    expected.add(v)
            assert brute_opens(q) == expected


def test_product_matches_definition():
    for a in F.all_topologies(2):
        for b in F.all_topologies(2):
            p = F.product(a, b)
            basis = {sum(1 << (x * b.n + y) for x in F.bits(u) for y in F.bits(v))
                     for u in a.opens() for v in b.opens()}
            unions = set()
            for r in range(len(basis) + 1):
                for combo in combinations(basis, r):
                    m = 0
                    for c in combo:
                        m |= c
                    unions.add(m)
            assert brute_opens(p) == unions


def test_connected_matches_clopen_definition():
    for s in F.all_topologies(4):
        clopen = [o for o in s.opens() if s.is_closed(o) and o not in (0, s.full)]
        assert F.is_connected(s) == (not clopen)


def test_regular_and_normal_match_definition():
    for s in F.all_topologies(3):
        opens = s.opens()
        closed = [s.full & ~o for o in opens]
        reg = all(any((u >> x) & 1 and (c & ~v) == 0 and not u & v for u in opens for v in opens)
                  for c in closed for x in range(s.n) if not (c >> x) & 1)
        assert F.is_regular(s) == reg
        norm = all(any((c & ~u) == 0 and (d & ~v) == 0 and not u & v for u in opens for v in opens)
                   for c in closed for d in closed if not c & d)
        assert F.is_normal(s) == norm


def test_partitions_count_bell_numbers():
    assert [len(list(F.partitions(n))) for n in range(1, 6)] == [1, 2, 5, 15, 52]
