# Roadmap

[Checklist generale in 14 sezioni e priorità P0–P8](docs/CHECKLIST_MDA.md) · [Consegna per Claude](docs/STUDIO_CLAUDE.md)

| Fase | Stato | Contenuto |
|---|---|---|
| A. Audit e stabilizzazione | completata | audit, backup, migrazione dei dati, test, avvio unico |
| B. Architettura centrale | completata | schema v2, API `Store`, relazioni tipizzate, eventi, migrazioni |
| C. Esplorazione | prima versione | reticolo degli assiomi, congetture di preservazione e implicazione, deduplicazione |
| D. Verifica | prima versione | controesempi finiti, banco di prova di 13 spazi infiniti, conseguenza logica e casi particolari, adattatore Lean 4 (non provato con Lean reale) |
| E. Letteratura | prima versione | client arXiv, collegamenti da revisionare (non provato dal vivo) |
| F. Agenti | prima versione | coordinatore, cinque agenti deterministici, coda dei compiti |
| R. Rete delle variazioni | in corso | rete completa importata dall'HTML (40 radici, 1035 bersagli, 2128 ponti) e consultabile in `exports/rete.html` |
| G. Interfaccia | prima versione | mappa HTML, schede, elenco enunciati, cronologia, esportazione JSON |

## Prossimi passi

0. Rete delle variazioni: rivedere i collegamenti automatici; confrontare le affermazioni dei nodi sugli spazi del banco con le proprietà note di MDA; completare il banco di prova con le 7 voci del MASTER §9 ancora ambigue.
1. Fase C: costruzioni a livello di oggetto (sottospazio, quoziente e prodotto di una classe), proprietà relative ("quoziente per relazione chiusa"), assiomi aggiuntivi (T3, T4, separabile, primo numerabile, localmente connesso). Servono esempi infiniti descritti simbolicamente, non solo spazi finiti.
2. Fase D: Lean 4.19.0 con Mathlib v4.19.0 gira su GitHub Actions (`.github/workflows/lean.yml`); resta da decidere la promozione delle prove compilate. Estendere il banco di prova a costruzioni (prodotti, quozienti di spazi infiniti) per confutare preservazioni.
3. Fase E: collaudare arXiv dal tablet; aggiungere zbMATH Open (API gratuita) e la revisione umana dei collegamenti.
4. Fase F: collegare un modello linguistico tramite `LLMProvider`, solo dopo consenso sul costo.
5. Fase G: filtri per run e per famiglia di trasformazione, percorsi di derivazione evidenziati sul grafo.

## Laboratorio del 13 dicembre

Disponibili matrice e confronto interattivo delle congiunzioni. Il prossimo esperimento riguarda la preservazione per sottospazi discreti (#45–47), con controllo Lean reale e confronto fra dimostrazione diretta e specializzazione.

## Lab 02

Prima grammatica per quattro variabili e quattro matrici realizzata. Prossimi passi: revisione matematica indipendente, verifica Lean delle equivalenze T_D e T₁⁄₂, estensione a domini di insiemi chiusi solo dopo i controlli.

## Lab 03

Catena formale Studio → Core.run dimostrata sul codice estratto da engine.js per `parse`, `validate` e `decide` (MASTER §38–40, `text_decide`). Prossimi passi: estrarre `grammar`, `concrete` e il confronto delle firme di `run`; prove Mathlib per le somme T₁, regolari e normali; decisione sulla promozione delle prove compilate.

Aggiornamento del 15 dicembre: `concrete` e il confronto delle firme sono estratti e dimostrati (MASTER §41, `text_decide_gen`, CompareLink). Prossimi passi: estrarre `signature` e `grammar` per togliere le ipotesi `SigOk` e `GensOk`.
