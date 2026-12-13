# Stato del progetto (per chi riprende il lavoro)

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
