# Architettura

## Moduli

```
mda/
  config.py              percorsi (database, esportazioni); nessun percorso cablato
  epistemic.py           stati epistemici, tipi di evidenza, regole di transizione
  core/
    db.py                connessione, transazioni (SAVEPOINT), backup, applicazione migrazioni
    migrations.py        migrazioni versionate; v1 = schema legacy, v2 = schema attuale + migrazione dati
    store.py             API interna: oggetti, relazioni, trasformazioni, derivazioni, enunciati,
                         evidenze, formalizzazioni, run, eventi
  topology/
    finite.py            spazi topologici finiti: enumerazione, proprietà, costruzioni, ricerca controesempi
    kb.py                base di conoscenza: oggetti e risultati noti con riferimenti, trasformazioni
    bench.py             banco di prova: spazi infiniti con proprietà note (MASTER §9)
  exploration/engine.py  reticolo degli assiomi, generazione di congetture
  verification/
    finite_search.py     confutazione tramite controesempi finiti
    entailment.py        conseguenza logica (SymPy) da implicazioni accettate; casi particolari di costruzioni
    bench_search.py      confutazione delle implicazioni con il banco di prova
    lean.py              enunciati Lean 4 e verifica delle prove (se Lean è installato)
  literature/arxiv.py    ricerca su arXiv, collegamenti da revisionare
  rete/
    schema.py            vocabolari e validazione dei nodi (MASTER MESSAGE §3-§6)
    importer.py          importazione di rientri e rete base, regole di verifica, statistiche, esportazione
    html_extract.py      importazione della rete completa da rete-variazioni.html
    links.py             collegamenti automatici (da rivedere) fra nodi della rete e oggetti di MDA
  agents/roles.py        esploratore, verificatore, critico, formalizzatore, bibliografo, coordinatore
  interfaces/
    cli.py               riga di comando
    export.py            esportazione JSON e HTML
    map_template.html    mappa interattiva autonoma (SVG + JS, nessuna libreria esterna)
    rete_template.html   pagina della rete delle variazioni (matrice radici x mosse, elenco, schede)
    doctor.py            controlli di integrità
tests/                   test automatici (pytest)
database/mda.db          database SQLite
database/backups/        backup automatici (solo locali) e copia del database originale
exports/                 file generati (non versionati)
```

La struttura indicata nel mandato (`generators/`, `transformations/`, ...) è stata riunita in un unico pacchetto `mda/` con sottopacchetti equivalenti, così gli import funzionano senza configurazione (D-002).

## Flusso

1. `Store` apre il database e applica le migrazioni mancanti, con backup se il database contiene dati.
2. `kb.seed` inserisce oggetti, trasformazioni e risultati noti con riferimento bibliografico. È idempotente.
3. L'esploratore applica trasformazioni registrate (es. `add_axiom`) a oggetti esistenti. Ogni applicazione è una riga di `derivations` con parametri espliciti e una `run`. Gli insiemi di assiomi vengono normalizzati con le implicazioni accettate, quindi classi equivalenti non si duplicano.
4. L'esploratore genera congetture strutturate (`form`). L'impronta della forma impedisce duplicati, anche rispetto ai risultati noti.
5. Il verificatore prova prima la conseguenza logica (verifica relativa alle premesse), poi la ricerca di controesempi su spazi finiti. Un controesempio confuta. L'assenza di controesempi lascia l'enunciato congettura.
6. Il critico ripete la ricerca sui risultati accettati: un controesempio contro un risultato accettato genera un evento `inconsistency` e richiede revisione umana; lo stato non viene cambiato automaticamente.
7. Il formalizzatore produce l'enunciato Lean 4 (con `sorry`) per le congetture esprimibili con le classi di Mathlib.
8. Il bibliografo, se abilitato, interroga arXiv e collega i risultati con un punteggio. Un collegamento non cambia lo stato.
9. Il coordinatore registra ogni compito in `tasks`; un agente che fallisce non blocca gli altri.

## Modello dei dati (schema v2)

| Tabella | Contenuto |
|---|---|
| `objects` | scheda dell'oggetto: slug, nome, tipo, definizione, dominio, struttura, ipotesi, proprietà note, proprietà da verificare, `spec` strutturata, impronta, provenienza, stato, date |
| `relation_types` | vocabolario delle relazioni con descrizione, inversa, simmetria |
| `relations` | relazioni tipizzate fra oggetti; unicità e divieto di cappi |
| `transformations` | tipi di trasformazione: famiglia, dominio, condizioni, input, output, proprietà preservate e perse, riferimenti |
| `derivations` | applicazioni di una trasformazione: sorgenti, parametri, risultato, run; unicità su (trasformazione, sorgenti, parametri) |
| `statements` | enunciati: testo, forma strutturata, oggetto di riferimento, ipotesi, portata, stato |
| `evidence` | evidenze su oggetti o enunciati: tipo, esito, metodo, dettagli (es. controesempio), riferimento, autore |
| `formalizations` | definizioni formalizzate (informale, Lean 4, SymPy) con stato |
| `status_history` | ogni cambio di stato con nota e autore |
| `events` | registro completo di tutte le scritture |
| `runs` | esecuzioni di esplorazione con parametri e riepilogo |
| `tasks` | compiti degli agenti |
| `literature`, `literature_links` | riferimenti trovati e collegamenti a enunciati |
| `legacy_*` | tabelle originali, conservate senza modifiche |
| `rete_roots`, `rete_nodes`, `rete_ponti` | rete delle variazioni: radici (confermate o provvisorie), nodi con i campi del MASTER, ponti |
| `rete_state_changes`, `rete_compiti`, `rete_imports` | cambi di stato con autore, compiti, file importati con SHA-256 e rapporto |
| `rete_links` (v4) | collegamenti nodo della rete -> oggetto, enunciato o trasformazione di MDA, automatici o umani, con stato di revisione |

La rete delle variazioni ha un vocabolario proprio (esito, stato del nodo) e resta separata da `objects`/`statements`: le due tabelle non vengono forzate in un'unica scala (D-012).

Le chiavi esterne sono attive (`PRAGMA foreign_keys = ON`). Ogni scrittura di `Store` avviene in una transazione che include il relativo evento.

## Indipendenza dal modello linguistico

Nessuna parte della persistenza o delle regole epistemiche dipende da un modello linguistico. `agents/roles.py` definisce l'interfaccia `LLMProvider`; oggi è collegato solo `NullProvider`. Un modello potrà proporre oggetti, testi o prove, che passeranno comunque per `Store` e per le regole di `epistemic.py`.

## Laboratorio di separazione

Il comando lab combina topology/finite.py, topology/bench.py e le implicazioni positive di topology/kb.py in exploration/separation.py. Le note sono in exploration/preservation_notes.py. Il modello interfaces/separation.html incorpora il JSON per il calcolo locale senza rete. Le cartelle di esportazione dipendono dagli hash dei dati e del modello HTML. Store registra il riepilogo in runs sullo schema v4.

## Lab 02

exploration/variations.py separa la generazione dei prefissi, la semantica dei quantificatori e le note di classificazione. Ogni formula ha ID, genitori e trasformazioni. I testimoni sono compressi per vettore di verità con un rappresentante di taglia minima. exploration/conjunctions.py confronta le regole del Lab 01 e del Lab 02. Il campo prior_pending è relativo al limite di cardinalità scelto. L’HTML legge experiments e variations dallo schema JSON v2, distinto dallo schema SQLite v4.
