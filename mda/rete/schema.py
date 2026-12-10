"""Vocabolari e validazione dei nodi della "rete delle variazioni"
(MASTER MESSAGE, versione del 4 dicembre 2026, §3-§6)."""

import re

MOSSE = {
    "M1": "classe", "M2": "confronto", "M3": "verso", "M4": "estremo", "M5": "duale",
    "M6": "soglia", "M7": "cardinalità", "M8": "quantificatori", "M9": "ipotesi",
    "M10": "locale/globale", "M11": "famiglia", "M12": "ambiente",
    "M13": "parametrizza", "M14": "itera", "M15": "misura", "M16": "categorifica",
    "M17": "cambia categoria", "M18": "completa",
}

ESITI = {
    "nota": "ha un nome in letteratura; cita la fonte",
    "elementare": "dimostrato qui; la prova sta nel motivo",
    "riformulazione": "dice la stessa cosa in un'altra lingua",
    "aperta": "domanda precisa senza risposta; primo passo indicato",
    "errata": "un enunciato è falso; controesempio esplicito",
    "banale": "dà sempre discreta, indiscreta o θ stessa, oppure una condizione vuota",
    "ritorno": "coincide con un nodo esistente (campo ritorno)",
    "candidata": "costruzione non ricondotta a nulla di noto; va motivata",
    "non-si-applica": "la mossa non ha senso su quell'ingrediente",
}

PROVE = ("dimostrazione", "controesempio", "letteratura", "calcolo", "primo passo")
STATI = ("proposto", "verificato", "in letteratura", "chiuso", "sospeso")
OPS = ("stato", "chiude", "compito")

REQUIRED = ("id", "radice", "genitore", "mossa", "var", "autore", "variante", "titolo",
            "cambio", "dopo", "esito", "motivo", "prova")
OPTIONAL = ("definizione", "ponti", "ritorno", "stato", "letteratura", "prossima")

ID_RE = re.compile(r"^([A-Z][A-Z0-9-]*?)-(M\d{1,2})-V(\d+)$")
GENITORE_RE = re.compile(r"^([A-Z][A-Z0-9-]*?)-(M\d{1,2})$")

def validate_node(node, roots=None, existing_ids=frozenset()):
    """Restituisce l'elenco degli errori (vuoto se il nodo è valido).
    roots: insieme delle radici note, o None se la rete base non è ancora importata."""
    err = []
    for f in REQUIRED:
        if node.get(f) in (None, ""):
            err.append(f"campo obbligatorio mancante: {f}")
    unknown = set(node) - set(REQUIRED) - set(OPTIONAL) - {"op"}
    if unknown:
        err.append(f"campi non previsti: {', '.join(sorted(unknown))}")
    if err:
        return err
    m = ID_RE.match(node["id"])
    if not m:
        return [f"id non conforme (RADICE-Mx-Vy): {node['id']}"]
    radice, mossa, var = m.group(1), m.group(2), int(m.group(3))
    if radice != node["radice"]:
        err.append(f"la radice dell'id ({radice}) non coincide con il campo radice ({node['radice']})")
    if mossa != node["mossa"]:
        err.append(f"la mossa dell'id ({mossa}) non coincide con il campo mossa ({node['mossa']})")
    if node["genitore"] != f"{radice}-{mossa}":
        err.append(f"genitore atteso {radice}-{mossa}, trovato {node['genitore']}")
    if not isinstance(node["var"], int) or node["var"] != var:
        err.append(f"var deve essere l'intero {var}, come nell'id")
    if var < 20:
        err.append("var deve essere ≥ 20 (i numeri più bassi appartengono alla rete base)")
    if node["mossa"] not in MOSSE:
        err.append(f"mossa sconosciuta: {node['mossa']}")
    if roots is not None and node["radice"] not in roots:
        err.append(f"radice sconosciuta: {node['radice']}")
    if node["esito"] not in ESITI:
        err.append(f"esito fuori vocabolario: {node['esito']}")
    if node["prova"] not in PROVE:
        err.append(f"prova fuori vocabolario: {node['prova']}")
    if node["esito"] == "ritorno" and not node.get("ritorno"):
        err.append("esito 'ritorno' senza campo ritorno")
    if node.get("stato") and node["stato"] not in STATI:
        err.append(f"stato fuori vocabolario: {node['stato']}")
    if node.get("stato") == "verificato":
        err.append("un nodo nuovo non può nascere verificato: lo verifica un altro agente con op 'stato'")
    ponti = node.get("ponti", [])
    if not isinstance(ponti, list) or not all(isinstance(p, str) for p in ponti):
        err.append("ponti deve essere un array di id")
    if node["id"] in existing_ids:
        err.append(f"id già presente: {node['id']}")
    return err


def validate_op(op):
    err = []
    kind = op.get("op")
    if kind not in OPS:
        return [f"operazione sconosciuta: {kind}"]
    need = {"stato": ("id", "stato", "autore"), "chiude": ("id", "da", "autore"),
            "compito": ("id", "titolo")}[kind]
    for f in need:
        if not op.get(f):
            err.append(f"op {kind}: campo mancante {f}")
    if kind == "stato" and op.get("stato") not in STATI:
        err.append(f"op stato: stato fuori vocabolario: {op.get('stato')}")
    return err
