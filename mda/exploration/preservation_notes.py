"""Argomenti matematici da revisionare. Non sono certificati Lean."""
from mda.exploration.separation import LABELS

SUM = {
    "T0": "Per punti in componenti diverse basta una componente. Nella stessa componente si usa un aperto che distingue i due punti, aperto anche nella somma.",
    "T1": "Un singoletto è chiuso nella sua componente, chiusa a sua volta nella somma. Quindi è chiuso nella somma.",
    "T2": "Per punti in componenti diverse si prendono le componenti stesse. Nella stessa componente i due aperti disgiunti forniti da Hausdorff restano aperti nella somma.",
    "regular": "Sia x fuori dal chiuso F. Nella componente di x si separano x e la traccia di F con due aperti disgiunti. A quello contenente la traccia si aggiunge tutta l’altra componente. Si ottiene la separazione richiesta.",
    "normal": "Le tracce dei due chiusi disgiunti sono chiuse e disgiunte in ciascuna componente. Si separano in ogni componente e si uniscono gli aperti corrispondenti. Le due unioni restano disgiunte.",
    "discrete": "Ogni sottoinsieme ha tracce aperte in entrambe le componenti ed è quindi aperto nella somma.",
}
NAMES = dict(subspace="Sottospazio", open_subspace="Sottospazio aperto",
             closed_subspace="Sottospazio chiuso", quotient="Quoziente",
             product="Prodotto binario", disjoint_union="Somma disgiunta")
ARGS = {(p, "disjoint_union"): v for p, v in SUM.items()}
ARGS["normal", "closed_subspace"] = (
    "Se Y è chiuso in X, due chiusi disgiunti di Y sono chiusi anche in X. "
    "Applicando la normalità di X e intersecando gli aperti ottenuti con Y si conclude.")
for c in ("subspace", "open_subspace", "closed_subspace"):
    ARGS["discrete", c] = "Per A ⊆ Y ⊆ X, A è aperto in X perché X è discreto. Dunque A = A ∩ Y è aperto in Y. Non servono ipotesi su Y."
    ARGS["indiscrete", c] = "Le sole tracce degli aperti di X su Y sono ∅ e Y. La conclusione vale per ogni sottospazio."
ARGS["discrete", "quotient"] = "Ogni sottoinsieme del quoziente ha controimmagine aperta nel dominio discreto, dunque è aperto per definizione di topologia quoziente."
ARGS["indiscrete", "quotient"] = "La controimmagine di un aperto è vuota o coincide col dominio. Per suriettività l’aperto è vuoto o coincide con tutto il quoziente."
ARGS["discrete", "product"] = "Ogni singoletto del prodotto è prodotto di due singoletti aperti. Ogni sottoinsieme è unione di tali aperti."
ARGS["indiscrete", "product"] = "I rettangoli aperti di base sono vuoti oppure coincidono con tutto il prodotto. Anche le loro unioni hanno questa proprietà."


def notes(store):
    result = []
    for st in store.statements(status="conjecture"):
        f = st["form"] or {}
        key = f.get("property"), f.get("construction")
        if (f.get("type") == "preservation" and key in ARGS and st["scope"] == "general"
                and not st["hypotheses"] and set(f) == {"type", "property", "construction"}):
            prop, construction = key
            result.append(dict(id=st["id"], title=NAMES[construction] + " · " +
                               LABELS.get(prop, "Indiscreto"), statement=st["text"],
                               form=f, argument=ARGS[key]))
    return sorted(result, key=lambda x: x["id"])
