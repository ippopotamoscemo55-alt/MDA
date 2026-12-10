# Convenzioni

## Stati epistemici

Oggetti (spazi, costruzioni, classi): `generated` (oggetto generato), `formalized` (definizione formalizzata), `known_in_literature`, `rejected`.

Enunciati: `hypothesis`, `conjecture`, `verified` (risultato verificato), `proved` (teorema dimostrato), `known_in_literature`, `refuted`.

Un oggetto non può essere una congettura. Le congetture sono enunciati e possono riferirsi a un oggetto (`subject_id`).

| Passaggio | Requisito |
|---|---|
| oggetto -> `formalized` | almeno una formalizzazione con stato `reviewed` o `lean_checked` |
| -> `known_in_literature` | evidenza `literature` con riferimento |
| oggetto -> `rejected` | motivazione |
| enunciato -> `refuted` | evidenza con esito `refutes` (controesempio, letteratura, prova) |
| enunciato -> `verified` | evidenza `entailment`, `exhaustive_bounded` o `symbolic`; nessuna evidenza contraria |
| enunciato -> `proved` | prova Lean 4 accettata, o dimostrazione umana con riferimento; nessuna evidenza contraria |
| riapertura di un enunciato confutato | solo un umano, con motivazione |

`verified` significa vero relativamente alle premesse registrate nell'evidenza (per `entailment`: gli enunciati accettati usati). Se una premessa si rivela errata, l'enunciato va riaperto.

Le evidenze `lean_proof` possono essere registrate solo dal verificatore Lean, mai a mano.

## Limiti della ricerca su spazi finiti

Gli spazi finiti sono spazi topologici, quindi un controesempio finito confuta un enunciato generale.

L'assenza di controesempi finiti non verifica nulla. Su spazi finiti T1 e T2 coincidono con "discreto" e ogni spazio è compatto: per questi casi il verificatore aggiunge un'evidenza critica `inconclusive`. Esempio: "Ogni spazio T1 è T2" non ha controesempi finiti ma è falso (topologia cofinita su un insieme infinito).

La portata di ogni ricerca (numero massimo di punti, tipo di costruzione) è salvata nell'evidenza.

## Convenzioni topologiche

- "Regolare" e "normale" non includono T1 (come `RegularSpace` e `NormalSpace` in Mathlib). Munkres invece li include.
- Lo spazio vuoto è escluso dalle ricerche. Per Mathlib `ConnectedSpace` richiede uno spazio non vuoto.
- "Prodotto" nelle congetture indica prodotti di due fattori, quindi prodotti finiti.
- I quozienti sono considerati per relazioni di equivalenza arbitrarie.

## Riferimenti bibliografici

I riferimenti in `mda/topology/kb.py` sono stati inseriti dall'agente di sviluppo. Sezioni e numeri di teorema vanno controllati sul testo prima di citarli in un lavoro. Testi usati: Munkres, Topology (2a ed.); Willard, General Topology; Steen e Seebach, Counterexamples in Topology.
