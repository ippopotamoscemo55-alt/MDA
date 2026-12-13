"""Grammatica finita per le dipendenze fra punti e aperti."""
from itertools import combinations

MATRICES = {
    "distinguish": "y ∉ U oppure x ∉ V",
    "exclude": "y ∉ U e x ∉ V",
    "disjoint": "U ∩ V = ∅",
    "closures": "cl(U) ∩ cl(V) = ∅",
}
TOKENS = dict(x="∀x ∈ X", y="∀y ∈ X", U="∃U ∈ τ", V="∃V ∈ τ")


def prefixes():
    """Intercalazioni stabili. Un arco anticipa un esistenziale di un posto."""
    for i, j in combinations(range(4), 2):
        points = iter("xy")
        opens = iter("UV")
        yield "".join(next(points if k in (i, j) else opens) for k in range(4))


def grammar():
    for order in prefixes():
        for i, (key, constraint) in enumerate(MATRICES.items()):
            parents = []
            for j in range(3):
                if order[j].isupper() and order[j+1].islower():
                    old = order[:j] + order[j:j+2][::-1] + order[j+2:]
                    parents.append(dict(id=old + "-" + key, move="Anticipa ∃" + order[j]))
            if i:
                parents.append(dict(id=order + "-" + list(MATRICES)[i-1],
                                    move="Rafforza la separazione"))
            name, proof = interpretation(order, key)
            yield dict(id=order + "-" + key, order=order, condition=key,
                       name=name, proof=proof,
                       prefix="  ".join(TOKENS[c] for c in order), constraint=constraint,
                       depends={v: [p for p in order[:order.index(v)] if p.islower()] for v in "UV"},
                       parents=parents)


def evaluate(space, order, condition):
    """I quantificatori hanno dominio completo. La guardia resta nella matrice."""
    if order not in prefixes() or condition not in MATRICES:
        raise ValueError("Formula fuori grammatica")
    opens = space.opens()
    points = range(space.n)
    closures = {u: sum(1 << x for x in points if space.minimal_opens[x] & u)
                for u in opens}
    env = {}

    def visit(i):
        if i < 4:
            var = order[i]
            universal = var.islower()
            for v in points if universal else opens:
                env[var] = v
                if visit(i+1) != universal:
                    return not universal
            return universal
        x, y, u, v = (env[k] for k in "xyUV")
        if x == y:
            return True
        if not (u & (1 << x) and v & (1 << y)):
            return False
        if condition == "distinguish":
            return not (u & (1 << y) and v & (1 << x))
        if condition == "exclude":
            return not (u & (1 << y) or v & (1 << x))
        if condition == "disjoint":
            return not u & v
        return not closures[u] & closures[v]

    return visit(0)


def explore(spaces):
    """Calcola ogni formula e conserva un testimone minimo per profilo."""
    formulas = list(grammar())
    profiles = {}
    counts = [0] * len(formulas)
    for s in sorted(spaces, key=lambda x: x.n):
        values = tuple(evaluate(s, f["order"], f["condition"]) for f in formulas)
        for i, ok in enumerate(values):
            counts[i] += ok
        if values not in profiles:
            profiles[values] = s.describe()
    signatures = {}
    for i, f in enumerate(formulas):
        signature = tuple(bits[i] for bits in profiles)
        f["group"] = signatures.setdefault(signature, len(signatures)+1)
        f["count"] = counts[i]
    return dict(chain=CHAIN, formulas=formulas, profiles=[dict(values=bits, witness=w)
                                             for bits, w in profiles.items()])


def interpretation(order, condition):
    """Schede deduttive redatte a mano. Non inferite dai profili finiti."""
    if order == "xyUV":
        return {
            "distinguish": ("T₀", "Un aperto distingue i due punti. Come secondo aperto, se necessario, si usa X."),
            "exclude": ("T₁", "Per ogni punto, gli aperti che lo evitano ricoprono il suo complementare. Viceversa si usano i complementari dei singoletti."),
            "disjoint": ("T₂", "È la definizione di Hausdorff con intorni aperti."),
            "closures": ("Chiusure disgiunte", "È richiesto che perfino le chiusure dei due aperti siano disgiunte. Negli spazi finiti T₂ implica discrezione, quindi questo vincolo non distingue altri casi finiti."),
        }[condition]
    if order.startswith("xU"):
        if condition != "distinguish":
            return ("Discreto", "Fissato x, lo stesso U deve escludere ogni y diverso da x. Quindi {x} è aperto. Viceversa scegli U = {x} e V = X ∖ {x}, entrambi aperti e chiusi nel discreto. Con zero o un punto la conclusione è immediata.")
        if order == "xUyV":
            return ("T_D", "Se y appartiene a U ed è diverso da x, deve esistere un aperto V che contiene y ma non x. Quindi U ∩ cl({x}) = {x}. Viceversa, da questa uguaglianza, per y interno a U e diverso da x prendi V = X ∖ cl({x}), altrimenti V = X. Ogni singoletto è localmente chiuso.")
        return ("T₁⁄₂", "Per ogni x, V contiene X ∖ {x}. Se x non appartiene a V, il singoletto è chiuso. Se x appartiene a V, allora U deve escludere tutti gli altri punti, perciò {x} è aperto (il caso di un solo punto è immediato). Viceversa scegli U = {x}, V = X quando {x} è aperto, oppure U = X, V = X ∖ {x} quando è chiuso.")
    if condition == "distinguish" and order != "UVxy":
        return ("T₁", "Con almeno due punti, U è fissato per tutti gli x e deve coincidere con X. Quindi V deve contenere y ed escludere x. Per ogni x questi V ricoprono X ∖ {x}, che è aperto. Viceversa basta V = X ∖ {x}. Con meno di due punti la formula è vacua.")
    return ("Al più un punto", "Con due o più punti, U scelto prima di x deve essere X. Questo impedisce di escludere y. Nel caso della sola distinzione anche V è globale e vale X, dunque nessuno distingue i punti. Se non ci sono coppie distinte la formula vale scegliendo, ove necessario, gli aperti vuoti.")


# Ordine crescente di forza. Per ogni gradino: dimostrazione dell'implicazione
# verso quello precedente e spazio del gradino precedente che viola il corrente.
CHAIN = [
    dict(name="T₀"),
    dict(name="T_D",
         reason="Se {x} = U ∩ F con U aperto e F chiuso, per y diverso da x o U esclude y, oppure X ∖ F contiene y ed esclude x.",
         example="ℕ con un punto ∞ e la topologia delle code",
         witness="Oltre a ∅, gli aperti sono {∞} ∪ {n ∈ ℕ ∣ n ≥ k}. Le code distinguono punti distinti, ma ∞ è denso e nessuna coda lo isola. Quindi {∞} non è localmente chiuso."),
    dict(name="T₁⁄₂",
         reason="Un singoletto aperto o chiuso è l’intersezione di un aperto con un chiuso, usando X per il fattore mancante.",
         example="Catena di tre punti",
         witness="Gli aperti sono ∅, {2}, {1,2}, {0,1,2}. Il singoletto {1} è l’intersezione di {1,2} con il chiuso {0,1}, ma non è aperto né chiuso. Gli altri due singoletti sono rispettivamente chiuso e aperto."),
    dict(name="T₁", reason="Ogni singoletto è chiuso e soddisfa quindi l’alternativa aperto o chiuso.",
         example="Spazio di Sierpiński",
         witness="Con aperti ∅, {0}, {0,1}, un singoletto è aperto e l’altro chiuso. Il singoletto {0} non è chiuso."),
    dict(name="T₂", reason="Gli intorni disgiunti escludono ciascuno il punto opposto. Per ogni x gli aperti che evitano x ricoprono X ∖ {x}.",
         example="ℕ con topologia cofinita",
         witness="Ogni singoletto è chiuso. Due aperti non vuoti hanno intersezione cofinita e quindi non vuota."),
    dict(name="Chiusure disgiunte", reason="Ogni aperto è contenuto nella propria chiusura.",
         example="Due famiglie di righe con punti limite comuni",
         witness="Prendi due punti a, b, punti cₙ e punti isolati aₙₘ, bₙₘ per n,m naturali, tutti distinti. Una base in a contiene a e tutte le righe aₙₘ per n ≥ N. Analogamente in b con le righe bₙₘ. In cₙ usa {cₙ} unito alle due code aₙₘ e bₙₘ per m ≥ M. Questi intorni definiscono una base poiché le intersezioni fra centri diversi contengono solo isolati. a e b hanno intorni disgiunti. Per separarli da cₙ si omette la riga n, centri cₙ diversi usano righe diverse e ogni isolato si può escludere. Vale T₂. Tuttavia per ogni scelta di intorni di a e b, le loro chiusure contengono entrambe tutti i cₙ con n sufficientemente grande."),
    dict(name="Discreto", reason="I singoletti sono aperti e chiusi, dunque hanno chiusure disgiunte per punti diversi.",
         example="[0, 1] con la metrica usuale",
         witness="Per x e y distinti usa palle relative di raggio d(x,y)/3. Le chiusure sono disgiunte per la disuguaglianza triangolare, ma 0 non è isolato."),
    dict(name="Al più un punto", reason="Su zero o un punto ogni sottoinsieme è vuoto o coincide con lo spazio.",
         example="Discreto di due punti", witness="Tutti i sottoinsiemi sono aperti e i punti sono due."),
]
