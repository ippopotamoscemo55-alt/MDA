# Audit tecnico del codice iniziale (fase A)

Data: 2026-12-10. Oggetto: commit `7d6e4e6` ("Initial import"), importato da Termux (`~/MDA`).

## Contenuto del repository al momento dell'audit

| File | Righe | Funzione |
|---|---|---|
| `core/agent.py` | 69 | tabella `concepts`, inserimento e stampa |
| `core/network.py` | 84 | tabella `relations`, grafo NetworkX stampato a terminale |
| `core/transformations.py` | 90 | tabelle `transformations` e `relations` |
| `core/generator.py` | 89 | tabella `variations` |
| `core/review.py` | 139 | tabella `review_history`, cambio di stato delle variazioni |
| `core/formalizer.py` | 156 | tabella `formalizations` |
| `core/__pycache__/*.pyc` | - | bytecode compilato, committato per errore |
| `database/mda.db` | 36 KB | database SQLite |
| `database/mda.db.bak` | 36 KB | copia identica (stesso SHA-256) di `mda.db` |

Nessun test, nessuna documentazione, nessun file di dipendenze, nessun `.gitignore`.

## Dati presenti nel database

| Tabella | Righe | Contenuto |
|---|---|---|
| `concepts` | 2 | "Spazio topologico", "Spazio quoziente" |
| `relations` | 2 | (1 -> 1) "struttura di partenza"; (1 -> 2) "trasformazione: Quoziente test" |
| `transformations` | 2 | "Quoziente" (1 -> 2) e "Quoziente test" (1 -> 2): stessa operazione registrata due volte |
| `variations` | 1 | "Spazio topologico quoziente", stato `conjecture` |
| `review_history` | 1 | `da esaminare` -> `conjecture` |
| `formalizations` | 1 | bozza di definizione dello spazio quoziente |

## Errori e difetti rilevati

### Bloccanti

1. **Percorso del database cablato.** Ogni modulo usa `Path.home() / "MDA" / "database" / "mda.db"`. Il codice funziona solo se il progetto si trova esattamente in `~/MDA`: su un clone in un'altra cartella (o con nome `mda` minuscolo) SQLite crea silenziosamente un database vuoto altrove, oppure fallisce se la cartella non esiste.
2. **Nessuna API utilizzabile.** Tutti i metodi stampano a terminale e restituiscono `None`. Gli errori ("concetto non trovato") sono solo stampati, mai sollevati. Il codice non è testabile né componibile da altri moduli.
3. **`core/agent.py` inserisce dati a ogni esecuzione** del blocco `__main__`.
4. **`core/network.py` non ha punto di ingresso**: la rete non si può visualizzare senza scrivere codice.

### Schema del database

5. **Schema disperso.** Ogni modulo crea le proprie tabelle con `CREATE TABLE IF NOT EXISTS`. La tabella `relations` è definita in due file diversi: se le due definizioni divergono vince quella del modulo eseguito per primo, senza alcun avviso.
6. **Nessuna chiave esterna e `PRAGMA foreign_keys` disattivato.** Si possono creare relazioni, variazioni e formalizzazioni verso ID inesistenti.
7. **Nessuna migrazione né versione dello schema.**
8. **Relazioni non tipizzate.** `relation` è testo libero ("struttura di partenza", "trasformazione: Quoziente test").
9. **Trasformazioni senza modello.** La tabella `transformations` mescola il tipo di operazione (quoziente) con la sua singola applicazione e non registra dominio, condizioni, proprietà preservate o perse.
10. **Nessun vincolo di unicità** su trasformazioni e relazioni: la stessa operazione 1 -> 2 è registrata due volte.

### Modello epistemico

11. **Vocabolario degli stati incoerente.** Il valore predefinito di `variations.status` è `'da esaminare'`, che non compare nella lista `STATUSES` di `review.py`. Le formalizzazioni hanno un terzo vocabolario (`'draft'`).
12. **Transizioni di stato libere.** `review.py` permette di passare da `candidate` a `theorem` senza alcuna prova, contro la regola fondamentale del progetto.
13. **Confusione fra oggetti ed enunciati.** Uno spazio quoziente è un oggetto e non può essere una congettura: una congettura è un enunciato su un oggetto. La variazione 1 ha però stato `conjecture`.
14. **I concetti non hanno stato epistemico**, mentre le variazioni sì.
15. **Duplicazione concettuale.** La variazione "Spazio topologico quoziente" e il concetto "Spazio quoziente" descrivono la stessa nozione in due tabelle diverse.
16. **Dati di prova nel database reale** ("Quoziente test") e una relazione riflessiva 1 -> 1 senza contenuto matematico.

### Repository

17. Bytecode `__pycache__` committato; backup `.bak` committato accanto al file vivo.
18. Nessun test automatico.

## Decisione

Il codice originale (circa 630 righe) è stato sostituito dal pacchetto `mda/`. La motivazione è in `DECISIONS.md` (D-001). I dati sono stati conservati:

- copia identica del database originale in `database/backups/mda-legacy-initial-import.db`;
- tabelle originali mantenute nel database come `legacy_*`;
- ogni riga originale migrata nel nuovo schema con provenienza `legacy:<tabella>:<id>`.

Dall'originale sono state riprese la lista di stati di `review.py` (estesa in `mda/epistemic.py`), la scheda di formalizzazione (definizione, ipotesi, proprietà da studiare, osservazioni) e la storicizzazione dei cambi di stato.
