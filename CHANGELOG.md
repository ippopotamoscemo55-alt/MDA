# Changelog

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
