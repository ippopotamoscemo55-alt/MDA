# Stato del progetto (per chi riprende il lavoro)

## Lab 03 · 15 dicembre 2026, notte · Claude

- `signature` e `witness` estratti da engine.js e dimostrati (MASTER §55 bis): la firma estratta coincide con `ExtractedScan.run` ed è `Certified`; il testimone di un `refuted` si decodifica nel primo modello controesempio.
- Ipotesi residue: `GensOk` da `grammar` (non estratta), stesso oggetto per `decide` e `witness` (lemma `decide_extra` proposto), semantica di JsLib.
- `verify_all.py` completo: EXIT 0 (circa 25 minuti). pytest 143, Node 39.

## Lab 03 · 15 dicembre 2026 · Claude

Ramo claude/lab-revisione, consegna di Codex del 15 dicembre. [Passaggio a Codex](PASSAGGIO_CODEX.md), MASTER §41.

- Dimostrato in Lean 4.19.0: `concrete` estratto coincide con `concreteV` (`concrete_run`); `validate` con generatori e `GensOk` accetta l'albero concretizzato (`validate_gen`); `text_decide_gen` porta la catena dal testo a `Formula.run` attraverso i generatori; CompareLink.lean caratterizza `check` di `run` (`check_spec`, `refuted_sound`, `bounded_sound`, `refuted_wins`, `misaligned`).
- Ipotesi: `GensOk` (nessun generatore `all` o `ex`, controesempio documentato), firme del piano di base, `SigOk` e allineamento (`signature` non estratta), esecuzioni terminate.
- `concrete_total` (ConcreteTerm.lean): `concrete` termina su ogni albero `TV` con carburante sufficiente. Fusione di prova con il ramo di Codex (3b20447): `verify_all.py` EXIT 0.
- Solo differenziale: gens_conformance.js (1446 alberi, 48 righe reali di `run` rilette dal testo) e compare_conformance.js (1214 coppie).

## Lab 03 · 14 dicembre 2026 · Claude

Ramo claude/lab-revisione. [Passaggio a Codex](PASSAGGIO_CODEX.md).

- Verifiche reali: `verify_all.py` con Lean 4.19.0 ufficiale (moduli Mutable, Validate, Tables, Bits, Parse, Lex, Visits), 138 test pytest e 29 test Node. Su GitHub Actions, Mathlib v4.19.0 dimostra sei congetture di preservazione con `infer_instance` e #39 con una prova manuale; nessuna promozione.
- P0.4 (MASTER §38): `decide` è estratto automaticamente da engine.js (extract.js, acorn 8.19.2) in DecideJs.lean e dimostrato corretto in DecideLink.lean (`decide_correct`, `decide_limit`, assiomi propext, Classical.choice, Quot.sound). `validate` è estratto (ValidateJs.lean); `validate_correct` in ValidateQuant.lean è dimostrato senza ipotesi aperte (MASTER §39). `parse` è estratto (ParseJs.lean, 3089 testi concordi); `parse_tv` e `text_decide` (ParseLink.lean, Pipeline.lean) chiudono la catena dal testo a `Formula.run` (MASTER §40). Restano fuori `grammar`, `concrete` e il ciclo di `run`.
- Simulato o solo differenziale: i confronti `#eval` dei test di conformità, i 2 test pytest di `lean_ci` con Lean finto.

## Lab 02 · 13 dicembre 2026

Ramo codex/lean-statement-binding. [Consegna a Claude](PASSAGGIO_CLAUDE.md). La demo in docs/demo/MDA.html contiene i dati di lab.json, SHA-256 758dddc3e3499732f11def294e3269efd63a07a20ebebf3479e55e1f939b9c68. Riproduzione con python3 -m mda lab --max-n 5 sulla copia SQLite di 62c6e6f. Non sono stati pubblicati cambiamenti al database.

- La matrice resta a 110 celle non diagonali. Le 896 combinazioni della scheda Esperimento comprendono anche le 448 con la conclusione già tra le ipotesi. Si ottengono 696 deduzioni, 56 controesempi finiti e 144 di catalogo. Il catalogo del laboratorio aggiunge [0,1] ai 13 spazi del banco originale. Dei 40 casi indecisi della versione precedente, 16 seguono dalle due regole di compattezza e 24 sono confutati dall’intervallo. Verifiche condizionate alla correttezza dei dati e degli argomenti inseriti.
- La scheda Variazioni genera 24 formule. Il valutatore esegue 4464 valutazioni su 186 classi di spazi finiti, incluso il vuoto. Quattro profili empirici, otto caratterizzazioni teoriche proposte separatamente. Le prove generali sono da revisionare. Nessuna certificazione Lean in questa sessione.
- 113 test superati e cinque sottocasi nel checkout parziale. Un avviso di deprecazione di anyio. In Chromium sono stati esercitati tutti i confronti ordinati, inclusa la diagonale, a larghezze 360 e 1280 pixel e confrontati gli 896 verdetti dell’esperimento con Python.
- Le 17 congetture di preservazione conservano lo stato originario. Leggere le note delle versioni precedenti in ordine cronologico inverso.

## Lab 01 · storico

Aggiornamento del 13 dicembre 2026 sul ramo codex/lean-statement-binding. Leggere [la consegna per Claude](../CLAUDE.md) prima di integrare le prove. Atlante e dati sono in docs/demo. Le 17 congetture hanno ora argomenti matematici in revisione. Il database originale è invariato. Eseguiti 107 test sul sottoinsieme del repository recuperato da Codex. Lean reale e suite completa restano da verificare.

## Stato precedente

Ultimo aggiornamento: 2026-12-10.

## Dove siamo

Fasi A e B completate, prima versione di C-G, rete delle variazioni in corso (vedi `ROADMAP.md`). Database alla versione di schema 4. La rete delle variazioni è importata dall'HTML del Drive: 40 radici, 1639 nodi (1035 bersagli, 480 mosse, 84 checkpoint), 2128 ponti, 25 compiti. `./mda.sh export` la rende navigabile in `exports/rete.html`. Il database reale contiene i dati originali migrati e i risultati dei cicli degli agenti: 41 oggetti (13 sono gli spazi del banco di prova), 108 enunciati (11 verificati, 21 noti, 59 confutati, 17 congetture).

## Come verificare che tutto funzioni

```
pip install -r requirements-dev.txt
python3 -m pytest -q          # 112 test
./mda.sh status
./mda.sh doctor               # atteso: avvisi per il duplicato #3/#2 e un ponte pendente; info su collegamenti da rivedere e formalizzazioni in bozza
```

## Regole da non rompere

- Nessuna scrittura sul database fuori da `Store`: ogni scrittura deve produrre un evento.
- Nessun cambio di stato fuori da `Store.set_status`, che applica `epistemic.check_transition`.
- Modifiche allo schema solo con una nuova migrazione in coda a `MIGRATIONS`, mai modificando le esistenti.
- Una ricerca finita senza controesempi non promuove mai un enunciato.
- Niente API a pagamento senza consenso del proprietario (budget circa 5 euro al mese).

## Contesto esterno

Il proprietario ha una cartella Google Drive "Automatic Mathematical Discovery" con la "rete delle variazioni in topologia generale": 34 radici, mosse M1-M18, verdetti a vocabolario chiuso, rientri JSON di più agenti (Claude, ChatGPT, Gemini, ...), protocollo in `MASTER MESSAGE.md`. L'HTML è in `data/rete/` e si importa con `./mda.sh rete-html data/rete/rete-variazioni.html` su un database con rete vuota (DECISIONS D-011-D-014).

## Decisioni aperte del proprietario

Elencate in `TODO.md`, sezione "Richiedono una decisione del proprietario".
