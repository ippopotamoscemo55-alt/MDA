"""Stati epistemici e regole di transizione.

Oggetti ed enunciati hanno vocabolari distinti: un oggetto (uno spazio, una
costruzione) non può essere una congettura; una congettura è un enunciato.

Ogni promozione verso uno stato "forte" richiede una prova documentale
(evidence) del tipo adatto. Una verifica su spazi finiti non basta per
dichiarare vero un enunciato su spazi arbitrari.
"""

from dataclasses import dataclass

OBJECT_STATUSES = {
    "generated": "oggetto generato",
    "formalized": "definizione formalizzata",
    "known_in_literature": "noto in letteratura",
    "rejected": "scartato",
}

STATEMENT_STATUSES = {
    "hypothesis": "ipotesi",
    "conjecture": "congettura",
    "verified": "risultato verificato",
    "proved": "teorema dimostrato",
    "known_in_literature": "risultato noto in letteratura",
    "refuted": "risultato confutato",
}

# Tipi di evidenza ammessi.
EVIDENCE_KINDS = {
    "counterexample": "controesempio esplicito",
    "finite_search": "ricerca esaustiva su spazi finiti (portata limitata)",
    "exhaustive_bounded": "verifica esaustiva di un enunciato a portata finita",
    "entailment": "conseguenza logica di risultati registrati",
    "symbolic": "calcolo simbolico",
    "lean_proof": "dimostrazione verificata da Lean 4",
    "human_proof": "dimostrazione umana con riferimento",
    "literature": "riferimento bibliografico",
    "critique": "osservazione critica",
}

VERDICTS = ("supports", "refutes", "inconclusive")

# Evidenze che bastano per "verified" (non per "proved").
VERIFYING_KINDS = {"entailment", "exhaustive_bounded", "symbolic"}
PROOF_KINDS = {"lean_proof", "human_proof"}


class EpistemicError(ValueError):
    """Transizione di stato non giustificata."""


@dataclass(frozen=True)
class Evidence:
    kind: str
    verdict: str
    reference: str | None = None


def statuses_for(entity: str) -> dict:
    if entity == "object":
        return OBJECT_STATUSES
    if entity == "statement":
        return STATEMENT_STATUSES
    raise ValueError(f"entità sconosciuta: {entity}")


def _has(evidence, kinds, verdict="supports", need_ref=False):
    return any(
        e.kind in kinds and e.verdict == verdict and (e.reference or not need_ref)
        for e in evidence
    )


def check_transition(entity, old, new, evidence=(), *, actor="system",
                     note=None, has_reviewed_formalization=False):
    """Solleva EpistemicError se il passaggio old -> new non è giustificato."""
    valid = statuses_for(entity)
    if new not in valid:
        raise EpistemicError(f"stato '{new}' non valido per {entity}; ammessi: {', '.join(valid)}")
    if old == new:
        raise EpistemicError(f"lo stato è già '{new}'")
    ev = list(evidence)

    if entity == "object":
        if new == "formalized" and not has_reviewed_formalization:
            raise EpistemicError("serve almeno una formalizzazione non in bozza")
        if new == "known_in_literature" and not _has(ev, {"literature"}, need_ref=True):
            raise EpistemicError("serve un'evidenza 'literature' con riferimento")
        if new == "rejected" and not note:
            raise EpistemicError("lo scarto richiede una motivazione")
        if new == "generated" and actor != "human":
            raise EpistemicError("solo un umano può riportare un oggetto a 'generated'")
        return

    # enunciati
    if old == "refuted" and actor != "human":
        raise EpistemicError("un enunciato confutato può essere riaperto solo da un umano")
    if new == "hypothesis" and actor != "human":
        raise EpistemicError("solo un umano può riportare un enunciato a 'hypothesis'")
    if new == "conjecture" and old in {"verified", "proved", "known_in_literature", "refuted"} and not note:
        raise EpistemicError("riaprire un enunciato richiede una motivazione")
    if new == "refuted" and not (_has(ev, {"counterexample", "finite_search", "lean_proof", "human_proof",
                                           "literature", "entailment"}, verdict="refutes")):
        raise EpistemicError("la confutazione richiede un'evidenza con esito 'refutes'")
    if new == "verified":
        if _has(ev, set(EVIDENCE_KINDS), verdict="refutes"):
            raise EpistemicError("esiste un'evidenza contraria registrata")
        if not _has(ev, VERIFYING_KINDS):
            raise EpistemicError(
                "'verified' richiede evidenza di tipo entailment, exhaustive_bounded o symbolic; "
                "una ricerca finita su un enunciato generale non basta")
    if new == "proved":
        if _has(ev, set(EVIDENCE_KINDS), verdict="refutes"):
            raise EpistemicError("esiste un'evidenza contraria registrata")
        if not (_has(ev, {"lean_proof"}) or _has(ev, {"human_proof"}, need_ref=True)):
            raise EpistemicError("'proved' richiede una prova Lean riuscita o una dimostrazione umana con riferimento")
    if new == "known_in_literature" and not _has(ev, {"literature"}, need_ref=True):
        raise EpistemicError("serve un'evidenza 'literature' con riferimento")
