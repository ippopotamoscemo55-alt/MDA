# Changelog

## Lab 03 · 2026-12-15, notte · Claude

- Preset `signature` e `witness`; JsLib con `try` su LIMIT, `break`, `padEnd`, `filter`, chiamate a funzioni separate.
- SignatureLink e WitnessLink: firma estratta uguale a `ExtractedScan.run`, testimone ricostruisce il modello.
- signaturejs_conformance.js (746 firme, 218 ai confini) e witness_conformance.js.

## Lab 03 · 2026-12-15 · Claude

- extract.js: preset `concrete` (ConcreteJs.lean) e `compare` (`check` estratta da dentro `run`); JsLib con spread, `slice(i,j)`, assegnamento, indicizzazione e ciclo `for`.
- GenLink, GenQuant, PipelineGen: generatori e `concrete` collegati a `text_decide` (`text_decide_gen`).
- CompareLink: esiti refuted, unknown e bounded del confronto delle firme.
- ConcreteTerm: terminazione di `concrete`. Regressioni su righe reali di `run` e su nomi di generatori usati come variabili.
- gens_conformance.js, compare_conformance.js; verify_all.py li esegue con i nuovi moduli.

## Lab 03 · 2026-12-14 · Claude

- Prove Lean 4.19.0 della catena dallo Studio a `Core.run`:
  - ambiente mutabile (Mutable);
  - `validate` (Validate);
  - tabelle di `model(m)` (Tables);
  - operazioni a 32 bit (Bits);
  - parser e stampa (Parse, Lex);
  - budget (Visits).
- Test di conformità contro engine.js per validate, tabelle, parser e decide.
- GitHub Actions:
  - job `studio` che esegue `verify_all.py`;
  - job `check` con Mathlib v4.19.0, che controlla le congetture in sola lettura e produce un rapporto.
- Estrazione automatica di `decide` da engine.js in Lean (extract.js, JsLib, JsRun) e prova di correttezza del codice estratto (DecideLink). `verify_all.py` rigenera l'estrazione e fallisce se differisce dal file registrato.
- JsLib esteso (Map come valore, oggetti, stringhe, espressioni regolari, celle `let`); `validate` estratto in ValidateJs.lean, `validate_correct` dimostrato (ValidateLink, ValidateQuant), test di conformità esatto su 1563 alberi. Corretti `gtE` (ordine di valutazione) e `strictEq` fra tipi diversi.
- `parse` e `print` estratti in ParseJs.lean (preset `parse`; JsLib con `while`, `push`, `x++`, funzioni come valori e spread). Conformità esatta su 3089 testi. ParseLink.lean (`parse_tv`, `parse_validate`) e Pipeline.lean (`formula_enc`, `text_decide`): catena dimostrata dal testo a `Formula.run` per le funzioni estratte.
- Test indipendente delle 24 formule di variations.py. Nessuna migrazione, database invariato.

## Lab 02 · 2026-12-13

- Grammatica dei quantificatori, valutazione su spazi finiti, confronti fra formule e test delle caratterizzazioni.
- Aggiunti [0,1] e due regole sulla compattezza nel laboratorio. Registro dei 40 casi precedenti, interfaccia e demo aggiornate. Nessuna migrazione.

## In sviluppo · 2026-12-13

- Aggiunti lab, atlante offline, confronto di congiunzioni e schede per le 17 congetture di preservazione.
- Il verificatore automatico richiede il modello canonico dell'enunciato e una tattica ammessa. Adeguati i test con compilatore simulato. Nessuna migrazione.

## 0.6.0 (2026-12-10)

### Aggiunto
- Schema v4: tabella `rete_links` (migrazione con backup automatico).
- `mda/rete/links.py` e comandi `rete-link`, `rete-links`, `rete-link-review`: sul database reale 568 collegamenti automatici, di cui 33 da nodi con esito "errata" verso lo spazio del banco che citano (D-017).
- La scheda di un nodo in `rete.html` mostra gli oggetti di MDA collegati; la scheda di un oggetto in `map.html` mostra i nodi della rete che lo citano.
- `doctor` segnala i collegamenti da rivedere e quelli verso oggetti inesistenti.
- Banco di prova esteso alle costruzioni: ℝ -> Sierpiński (quoziente) e piano di Sorgenfrey (prodotto). Confutano "T1 e regolare si conservano per quozienti".
- 5 test.

## 0.5.0 (2026-12-10)

### Aggiunto
- Banco di prova (MASTER §9): 13 spazi infiniti con proprietà e riferimenti, registrati come oggetti noti; confutano le implicazioni che la ricerca finita non decide (D-015). Sul database reale ha confutato 6 congetture, fra cui "ogni T1 è regolare" (ℕ cofinito) e "ogni T2 è regolare" (ℝ con K-topologia).
- Regola dei casi particolari per sottospazio aperto e chiuso (D-016).
- Sei risultati noti elementari (discreto e indiscreto, T0 per sottospazi e prodotti).
- 21 test.

## 0.4.0 (2026-12-10)

### Aggiunto
- `mda/rete/html_extract.py` e comando `rete-html`: importa da `rete-variazioni.html` la rete base e i 17 blocchi di rientri con le regole della pagina (D-014).
- `data/rete/`: gli HTML della rete e il rientro `claude-2026-12-05.json` presi dal Drive.
- `rete-import` accetta file con più array JSON concatenati.
- `exports/rete.html`, prodotta da `export` quando la rete non è vuota: matrice radici per mosse con filtri per esito, stato, autore e testo, elenco dei bersagli e scheda con ponti, figli, citazioni e storia dello stato.
- 6 test sull'importazione dall'HTML e sull'esportazione della rete.

## 0.3.0 (2026-12-10)

### Aggiunto
- Schema v3: tabelle della rete delle variazioni (radici, nodi, ponti, cambi di stato, compiti, importazioni).
- `mda/rete`: validatore conforme al MASTER MESSAGE e importatore dei rientri, con prova a secco e idempotenza per SHA-256.
- Comandi `rete-import`, `rete-base`, `rete-list`, `rete-show`, `rete-next-id`, `rete-stats`, `rete-export`.
- Controlli `doctor` sulla rete (radici provvisorie, ponti pendenti, autoverifiche).
- 22 test, collaudati anche su due rientri reali del Drive.

## 0.2.0 (2026-12-10)

### Aggiunto
- Pacchetto `mda/` con API interna `Store`, transazioni ed eventi per ogni scrittura.
- Schema v2 con chiavi esterne, relazioni tipizzate, trasformazioni descritte, derivazioni riproducibili, enunciati, evidenze, storico degli stati, run, compiti, letteratura.
- Migrazioni versionate con backup automatico; migrazione completa dei dati legacy.
- Regole epistemiche (`mda/epistemic.py`).
- Spazi topologici finiti: enumerazione verificata sulle successioni OEIS A000798, A001930, A001035; proprietà T0, T1, T2, regolare, normale, connesso, discreto, indiscreto; sottospazi, quozienti, prodotti, unioni disgiunte.
- Base di conoscenza della topologia con 19 risultati noti e riferimenti.
- Esplorazione del reticolo degli assiomi e generazione di congetture.
- Verifica per conseguenza logica (SymPy) e per controesempi finiti.
- Adattatore Lean 4, client arXiv, agenti e coordinatore.
- CLI (`./mda.sh`), controlli `doctor`, mappa HTML interattiva, esportazione JSON.
- 60 test automatici.
- Documentazione: README, ARCHITECTURE, ROADMAP, DECISIONS, TODO, docs/.

### Rimosso
- Script `core/*.py` (sostituiti, vedi DECISIONS D-001), bytecode committato, `database/mda.db.bak` (spostato in `database/backups/`).

## 0.1.0 (commit 7d6e4e6)
- Versione iniziale creata in Termux.
