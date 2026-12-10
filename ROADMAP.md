# Roadmap

| Fase | Stato | Contenuto |
|---|---|---|
| A. Audit e stabilizzazione | completata | audit, backup, migrazione dei dati, test, avvio unico |
| B. Architettura centrale | completata | schema v2, API `Store`, relazioni tipizzate, eventi, migrazioni |
| C. Esplorazione | prima versione | reticolo degli assiomi, congetture di preservazione e implicazione, deduplicazione |
| D. Verifica | prima versione | controesempi finiti, conseguenza logica, adattatore Lean 4 (non provato con Lean reale) |
| E. Letteratura | prima versione | client arXiv, collegamenti da revisionare (non provato dal vivo) |
| F. Agenti | prima versione | coordinatore, cinque agenti deterministici, coda dei compiti |
| R. Rete delle variazioni | in corso | schema v3, validatore MASTER, importatore dei rientri; manca l'importazione della rete base |
| G. Interfaccia | prima versione | mappa HTML, schede, elenco enunciati, cronologia, esportazione JSON |

## Prossimi passi

0. Rete delle variazioni: importare la rete base dall'HTML del 9 dicembre (oltre 1000 nodi) e tutti i rientri della cartella `rientri/`; mostrare la rete nella mappa; collegare i nodi con esito "errata" ai controesempi e il banco di prova (MASTER §9) agli oggetti di MDA.
1. Fase C: costruzioni a livello di oggetto (sottospazio, quoziente e prodotto di una classe), proprietà relative ("quoziente per relazione chiusa"), assiomi aggiuntivi (T3, T4, separabile, primo numerabile, localmente connesso). Servono esempi infiniti descritti simbolicamente, non solo spazi finiti.
2. Fase D: installare Lean 4 + Mathlib su una macchina adatta e collaudare `mda lean`. Aggiungere un catalogo di esempi infiniti noti (R, topologia cofinita, retta di Sorgenfrey, ...) con le loro proprietà, per confutare enunciati che gli spazi finiti non toccano.
3. Fase E: collaudare arXiv dal tablet; aggiungere zbMATH Open (API gratuita) e la revisione umana dei collegamenti.
4. Fase F: collegare un modello linguistico tramite `LLMProvider`, solo dopo consenso sul costo.
5. Fase G: filtri per run e per famiglia di trasformazione, percorsi di derivazione evidenziati sul grafo.
