# Stato del progetto (per chi riprende il lavoro)

Ultimo aggiornamento: 2026-12-10.

## Dove siamo

Fasi A e B completate, prima versione di C-G, rete delle variazioni in corso (vedi `ROADMAP.md`). Database alla versione di schema 3. La rete base non è ancora importata. Il database reale contiene i dati originali migrati e il risultato di un ciclo completo degli agenti: 28 oggetti, 108 enunciati (3 verificati, 14 noti, 50 confutati, 41 congetture).

## Come verificare che tutto funzioni

```
pip install -r requirements-dev.txt
python3 -m pytest -q          # 82 test
./mda.sh status
./mda.sh doctor               # atteso: 1 avviso (duplicato #3/#2), formalizzazioni in bozza
```

## Regole da non rompere

- Nessuna scrittura sul database fuori da `Store`: ogni scrittura deve produrre un evento.
- Nessun cambio di stato fuori da `Store.set_status`, che applica `epistemic.check_transition`.
- Modifiche allo schema solo con una nuova migrazione in coda a `MIGRATIONS`, mai modificando le esistenti.
- Una ricerca finita senza controesempi non promuove mai un enunciato.
- Niente API a pagamento senza consenso del proprietario (budget circa 5 euro al mese).

## Contesto esterno

Il proprietario ha una cartella Google Drive "Automatic Mathematical Discovery" con la "rete delle variazioni in topologia generale": 34 radici, mosse M1-M18, verdetti a vocabolario chiuso, rientri JSON di più agenti (Claude, ChatGPT, Gemini, ...), protocollo in `MASTER MESSAGE.md`. Schema e importatore della rete sono pronti (`mda/rete`, DECISIONS D-011-D-013). Manca la rete base: va copiata in `data/rete/` dal tablet.

## Decisioni aperte del proprietario

Elencate in `TODO.md`, sezione "Richiedono una decisione del proprietario".
