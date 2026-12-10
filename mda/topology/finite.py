"""Spazi topologici finiti.

Uno spazio finito su {0..n-1} è determinato dagli aperti minimi U_x
(intersezione di tutti gli aperti che contengono x). Le famiglie (U_x)
ammissibili sono quelle con x in U_x e y in U_x => U_y sottoinsieme di U_x;
esse corrispondono biiettivamente ai preordini su n punti e quindi alle
topologie su n punti.

Gli insiemi sono bitmask: il punto i corrisponde al bit 1 << i.

Convenzioni (vedi docs/CONVENTIONS.md): "regolare" e "normale" NON includono
T1. Lo spazio vuoto è escluso dalle ricerche.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import permutations, product as iproduct


def bits(mask):
    i = 0
    while mask:
        if mask & 1:
            yield i
        mask >>= 1
        i += 1


def popcount(mask):
    return bin(mask).count("1")


@dataclass(frozen=True)
class FiniteSpace:
    n: int
    minimal_opens: tuple  # U_x per ogni punto x

    def __post_init__(self):
        if len(self.minimal_opens) != self.n:
            raise ValueError("serve un aperto minimo per ogni punto")
        full = (1 << self.n) - 1
        for x, u in enumerate(self.minimal_opens):
            if not (u >> x) & 1 or u & ~full:
                raise ValueError(f"U_{x} non valido")
            for y in bits(u):
                if self.minimal_opens[y] & ~u:
                    raise ValueError(f"U_{y} non contenuto in U_{x}: la famiglia non è una topologia")

    # ------------------------------------------------------------ struttura
    @property
    def full(self):
        return (1 << self.n) - 1

    def smallest_open(self, mask):
        out = 0
        for x in bits(mask):
            out |= self.minimal_opens[x]
        return out

    def is_open(self, mask):
        return self.smallest_open(mask) == mask

    def is_closed(self, mask):
        return self.is_open(self.full & ~mask)

    def closure_point(self, x):
        """cl{x} = {y : x in U_y}."""
        return sum(1 << y for y in range(self.n) if (self.minimal_opens[y] >> x) & 1)

    def opens(self):
        """Tutti gli aperti (solo per spazi piccoli)."""
        if self.n > 12:
            raise ValueError("enumerazione degli aperti limitata a 12 punti")
        return sorted({m for m in range(1 << self.n) if self.is_open(m)})

    @classmethod
    def from_opens(cls, n, opens):
        opens = set(opens)
        full = (1 << n) - 1
        if 0 not in opens or full not in opens:
            raise ValueError("vuoto e spazio intero devono essere aperti")
        for a in opens:
            for b in opens:
                if a | b not in opens or a & b not in opens:
                    raise ValueError("la famiglia non è chiusa per unione/intersezione")
        mins = []
        for x in range(n):
            u = full
            for o in opens:
                if (o >> x) & 1:
                    u &= o
            mins.append(u)
        return cls(n, tuple(mins))

    def describe(self):
        return {
            "points": self.n,
            "minimal_opens": [sorted(bits(u)) for u in self.minimal_opens],
            "opens": [sorted(bits(o)) for o in self.opens()] if self.n <= 6 else None,
        }

    def canonical(self):
        return canonical_form(self.minimal_opens)


@lru_cache(maxsize=None)
def canonical_form(mins):
    """Forma canonica per omeomorfismo (minimo sulle permutazioni)."""
    n = len(mins)
    best = None
    for perm in permutations(range(n)):
        # perm[i] = nuova etichetta del punto i
        new = [0] * n
        for x, u in enumerate(mins):
            m = 0
            for y in bits(u):
                m |= 1 << perm[y]
            new[perm[x]] = m
        t = tuple(new)
        if best is None or t < best:
            best = t
    return best


# ------------------------------------------------------------------ enumerazione
@lru_cache(maxsize=None)
def all_topologies(n):
    """Tutte le topologie etichettate su n punti (n <= 5)."""
    if n > 5:
        raise ValueError("enumerazione completa limitata a 5 punti")
    if n == 0:
        return (FiniteSpace(0, ()),)
    pairs = [(x, y) for x in range(n) for y in range(n) if x != y]
    result = []
    for choice in range(1 << len(pairs)):
        # le(y, x): y <= x significa y in U_x
        u = [1 << x for x in range(n)]
        for k, (x, y) in enumerate(pairs):
            if (choice >> k) & 1:
                u[x] |= 1 << y
        ok = True
        for x in range(n):
            for y in bits(u[x]):
                if u[y] & ~u[x]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            result.append(FiniteSpace(n, tuple(u)))
    return tuple(result)


@lru_cache(maxsize=None)
def topologies_up_to_homeomorphism(n):
    seen, out = set(), []
    for s in all_topologies(n):
        c = s.canonical()
        if c not in seen:
            seen.add(c)
            out.append(FiniteSpace(n, c))
    return tuple(out)


def spaces_up_to(max_n, min_n=1):
    for n in range(min_n, max_n + 1):
        yield from topologies_up_to_homeomorphism(n)


# ------------------------------------------------------------------ proprietà
def is_t0(s):
    return all(not ((s.minimal_opens[y] >> x) & 1 and (s.minimal_opens[x] >> y) & 1)
               for x in range(s.n) for y in range(x + 1, s.n))


def is_t1(s):
    return all(not (s.minimal_opens[x] >> y) & 1 for x in range(s.n) for y in range(s.n) if x != y)


def is_t2(s):
    return all(not (s.minimal_opens[x] & s.minimal_opens[y])
               for x in range(s.n) for y in range(x + 1, s.n))


def is_regular(s):
    """Per ogni chiuso C e x fuori da C esistono aperti disgiunti che li separano.
    Basta controllare C = cl{c}: se U_x e U_c si intersecano, cl{c} fallisce già."""
    for x in range(s.n):
        for c in range(s.n):
            if not (s.closure_point(c) >> x) & 1 and s.minimal_opens[x] & s.minimal_opens[c]:
                return False
    return True


def is_normal(s):
    """Chiusi disgiunti separabili; basta controllare le chiusure di punti."""
    for c in range(s.n):
        for d in range(s.n):
            if not (s.closure_point(c) & s.closure_point(d)) and s.minimal_opens[c] & s.minimal_opens[d]:
                return False
    return True


def components(s):
    """Componenti connesse: classi del grafo di confrontabilità (x ~ y se x in U_y o y in U_x).
    Un insieme è aperto e chiuso sse è unione di tali classi."""
    parent = list(range(s.n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    for x in range(s.n):
        for y in bits(s.minimal_opens[x]):
            parent[find(x)] = find(y)
    groups = {}
    for x in range(s.n):
        groups.setdefault(find(x), 0)
        groups[find(x)] |= 1 << x
    return list(groups.values())


def is_connected(s):
    return s.n > 0 and len(components(s)) == 1


def is_discrete(s):
    return all(u == 1 << x for x, u in enumerate(s.minimal_opens))


def is_indiscrete(s):
    return all(u == s.full for u in s.minimal_opens)


@dataclass(frozen=True)
class Property:
    key: str
    name: str
    predicate: object
    informative_on_finite: bool = True
    note: str = ""


PROPERTIES = {
    p.key: p for p in [
        Property("T0", "T0 (Kolmogorov)", is_t0),
        Property("T1", "T1", is_t1, note="sugli spazi finiti T1 equivale a discreto"),
        Property("T2", "T2 (Hausdorff)", is_t2, note="sugli spazi finiti T2 equivale a discreto"),
        Property("regular", "regolare (senza T1)", is_regular),
        Property("normal", "normale (senza T1)", is_normal),
        Property("connected", "connesso", is_connected),
        Property("discrete", "discreto", is_discrete),
        Property("indiscrete", "indiscreto", is_indiscrete),
        Property("compact", "compatto", lambda s: True, informative_on_finite=False,
                 note="ogni spazio finito è compatto: la ricerca finita non dice nulla"),
    ]
}

# Proprietà per cui gli spazi finiti sono "degeneri": un esito senza controesempi
# su spazi finiti è evidenza particolarmente debole.
COLLAPSING_ON_FINITE = {"T1", "T2", "compact"}


def has(space, key):
    return PROPERTIES[key].predicate(space)


# ------------------------------------------------------------------ costruzioni
def subspace(s, mask):
    pts = list(bits(mask))
    index = {p: i for i, p in enumerate(pts)}
    mins = []
    for p in pts:
        m = 0
        for q in bits(s.minimal_opens[p] & mask):
            m |= 1 << index[q]
        mins.append(m)
    return FiniteSpace(len(pts), tuple(mins))


def quotient(s, blocks):
    """blocks: lista di bitmask disgiunte che coprono lo spazio."""
    if sum(blocks) != s.full or any(a & b for i, a in enumerate(blocks) for b in blocks[i + 1:]):
        raise ValueError("i blocchi devono formare una partizione")
    block_of = {}
    for i, b in enumerate(blocks):
        for x in bits(b):
            block_of[x] = i

    def saturate(m):
        out = 0
        for x in bits(m):
            out |= blocks[block_of[x]]
        return out

    mins = []
    for b in blocks:
        cur = b
        while True:
            nxt = saturate(s.smallest_open(cur))
            if nxt == cur:
                break
            cur = nxt
        m = 0
        for j, c in enumerate(blocks):
            if c & cur:
                m |= 1 << j
        mins.append(m)
    return FiniteSpace(len(blocks), tuple(mins))


def product(a, b):
    mins = []
    for x in range(a.n):
        for y in range(b.n):
            m = 0
            for x2 in bits(a.minimal_opens[x]):
                for y2 in bits(b.minimal_opens[y]):
                    m |= 1 << (x2 * b.n + y2)
            mins.append(m)
    return FiniteSpace(a.n * b.n, tuple(mins))


def disjoint_union(a, b):
    return FiniteSpace(a.n + b.n, tuple(list(a.minimal_opens) + [u << a.n for u in b.minimal_opens]))


def partitions(n):
    """Tutte le partizioni di {0..n-1} come liste di bitmask."""
    def rec(i, blocks):
        if i == n:
            yield list(blocks)
            return
        for k in range(len(blocks)):
            blocks[k] |= 1 << i
            yield from rec(i + 1, blocks)
            blocks[k] &= ~(1 << i)
        blocks.append(1 << i)
        yield from rec(i + 1, blocks)
        blocks.pop()
    if n == 0:
        yield []
        return
    yield from rec(0, [])


def _subspaces(s, which):
    for mask in range(1, s.full + 1):
        if which == "open" and not s.is_open(mask):
            continue
        if which == "closed" and not s.is_closed(mask):
            continue
        yield {"subset": sorted(bits(mask))}, subspace(s, mask)


def _quotients(s):
    for blocks in partitions(s.n):
        yield {"partition": [sorted(bits(b)) for b in blocks]}, quotient(s, blocks)


@dataclass(frozen=True)
class Construction:
    key: str
    name: str
    arity: int
    results: object  # funzione: spazi -> iteratore di (parametri, spazio)
    scope_note: str = ""


CONSTRUCTIONS = {
    c.key: c for c in [
        Construction("subspace", "sottospazio", 1, lambda s: _subspaces(s, "any"),
                     "sottospazi non vuoti"),
        Construction("open_subspace", "sottospazio aperto", 1, lambda s: _subspaces(s, "open"),
                     "sottospazi aperti non vuoti"),
        Construction("closed_subspace", "sottospazio chiuso", 1, lambda s: _subspaces(s, "closed"),
                     "sottospazi chiusi non vuoti"),
        Construction("quotient", "quoziente", 1, _quotients, "quozienti per relazioni di equivalenza"),
        Construction("product", "prodotto finito", 2, lambda a, b: iter([({}, product(a, b))]),
                     "prodotti di due fattori"),
        Construction("disjoint_union", "unione disgiunta", 2,
                     lambda a, b: iter([({}, disjoint_union(a, b))]), "unioni disgiunte di due spazi"),
    ]
}


# ------------------------------------------------------------------ ricerca
@dataclass
class SearchResult:
    counterexample: dict | None
    checked: int
    scope: str


def find_implication_counterexample(premises, conclusion, max_n=4):
    """Cerca uno spazio finito che soddisfa tutte le premesse ma non la conclusione."""
    checked = 0
    for s in spaces_up_to(max_n):
        checked += 1
        if all(has(s, p) for p in premises) and not has(s, conclusion):
            return SearchResult({"space": s.describe()}, checked,
                                f"spazi finiti con 1..{max_n} punti, a meno di omeomorfismo")
    return SearchResult(None, checked, f"spazi finiti con 1..{max_n} punti, a meno di omeomorfismo")


def find_preservation_counterexample(prop, construction, max_n=4, max_product_points=9):
    """Cerca X (o X, Y) con la proprietà e un risultato della costruzione senza di essa."""
    c = CONSTRUCTIONS[construction]
    checked = 0
    if c.arity == 1:
        scope = f"{c.scope_note} di spazi finiti con 1..{max_n} punti"
        for s in spaces_up_to(max_n):
            if not has(s, prop):
                continue
            for params, r in c.results(s):
                checked += 1
                if r.n and not has(r, prop):
                    return SearchResult({"space": s.describe(), "parameters": params,
                                         "result": r.describe()}, checked, scope)
        return SearchResult(None, checked, scope)
    spaces = [s for s in spaces_up_to(max_n) if has(s, prop)]
    scope = (f"{c.scope_note} di spazi finiti con 1..{max_n} punti "
             f"(risultato con al più {max_product_points} punti)")
    for a in spaces:
        for b in spaces:
            limit = a.n * b.n if construction == "product" else a.n + b.n
            if limit > max_product_points:
                continue
            for params, r in c.results(a, b):
                checked += 1
                if not has(r, prop):
                    return SearchResult({"factors": [a.describe(), b.describe()],
                                         "result": r.describe()}, checked, scope)
    return SearchResult(None, checked, scope)
