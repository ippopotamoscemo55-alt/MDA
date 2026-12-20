# MDA · Checklist generale della scoperta matematica

Stato iniziale del 15 dicembre 2026, aggiornato al §66 del ramo [di sviluppo](https://github.com/ippopotamoscemo55-alt/MDA/tree/codex/lean-statement-binding). La topologia è il primo banco di prova. Il criterio di avanzamento è la possibilità di riusare una capacità su nuove definizioni e teorie.

Una casella spuntata indica un nucleo realizzato. ◐ indica lavoro parziale o sperimentale. Le altre caselle comprendono anche capacità da verificare sui rami concorrenti. Per chiudere una voce indicare nel MASTER codice, test riproducibili, limiti e ramo. Separare sempre fase sperimentale, integrazione in Studio e certificazione Lean.

## Ordine di lavoro

| Priorità | Obiettivo | Verifica di passaggio |
|---|---|---|
| P0 | Fondamenti | Corrispondenza tra formule, semantica ed esecuzione con ipotesi esplicite |
| P1 | Trasformazioni | Applicare mosse tipate e riprodurre la derivazione |
| P2 | Classificazione e rete | Giustificare ogni relazione con prove o testimoni, lasciando aperti i casi incerti |
| P3 | Lemmi e ponti | Risolvere nuove domande con lemmi emersi da altre ricerche |
| P4 | Prove e modelli | Superare i limiti del campione finito su famiglie diverse |
| P5 | Memoria e strategia | Misurare il vantaggio su campagne successive a parità di risorse |
| P6 | Autonomia | Riprendere campagne interrotte senza perdere provenienza né superare il budget |
| P7 | Letteratura e validazione | Rendere riproducibili confronti bibliografici e valutazione indipendente |
| P8 | Studio | Percorrere l'intero ciclo dall'editor al dossier verificabile |

## 1. Fondamenti matematici

- [x] Linguaggio MDA/1
- [x] Alberi sintattici delle formule
- [x] Controllo dei tipi e delle variabili
- [x] Riconoscimento delle rinomine legate
- [ ] ◐ Certificazione della semantica
- [ ] ◐ Strutture infinite
- [ ] Funzioni e relazioni arbitrarie
- [ ] Quantificazione su famiglie, successioni e strutture
- [ ] Prodotti, quozienti e sottostrutture
- [ ] Sistema generale di assiomi e teorie
- [ ] Estensione ad algebra, analisi, ordini e altri ambiti

## 2. Universo delle definizioni

- [ ] ◐ Corpus topologico formalizzato
- [ ] ◐ Collegamento fra definizioni ed esecuzione
- [ ] Dipendenze logiche fra definizioni
- [ ] ◐ Riconoscimento delle equivalenze dimostrate
- [ ] Convenzioni matematiche alternative
- [ ] Importazione selettiva da Mathlib
- [ ] Creazione delle definizioni mancanti su richiesta
- [ ] Strutture comuni a discipline diverse

## 3. Motore delle variazioni

- [x] Generazione automatica
- [x] Esplorazione multilivello
- [ ] ◐ Composizione di mosse
- [ ] ◐ Eliminazione delle ridondanze ([forme normali certificate per I, K, N](ORDINE_OPERATORI.md))
- [ ] Catalogo formale delle trasformazioni
- [ ] Generazione di nuovi tipi di mossa
- [ ] Dualizzazione
- [ ] Generalizzazione e specializzazione
- [ ] Trasferimento di proprietà fra strutture
- [ ] Variazione degli oggetti matematici
- [ ] Apprendimento delle trasformazioni produttive

## 4. Classificatore matematico

- [ ] ◐ Contraddizioni
- [ ] ◐ Tautologie
- [ ] Verità vacue
- [ ] Degenerazioni
- [ ] ◐ Equivalenza a proprietà conosciute
- [ ] ◐ Generalizzazione stretta
- [ ] ◐ Specializzazione stretta
- [ ] ◐ Incomparabilità
- [ ] Indipendenza da ipotesi, quando dimostrabile
- [ ] Presenza in letteratura
- [ ] Possibile originalità
- [ ] Interesse matematico motivato

## 5. Modelli e controesempi

- [x] Enumerazione di piccoli spazi finiti
- [x] Verifica indipendente dei controesempi finiti
- [ ] ◐ Modelli simbolici infiniti
- [ ] Generazione mirata dalla formula
- [ ] Minimalità dimostrata del controesempio
- [ ] Costruzione mediante prodotti, somme e quozienti
- [ ] Integrazione SAT/SMT
- [ ] Famiglie infinite parametriche
- [ ] Spiegazione strutturale del fallimento
- [ ] ◐ Certificazione generale dei controesempi (§61, [audit del corpus](AUDIT_UNIVERSALITA.md))

## 6. Dimostrazioni

- [x] Verifica proposizionale
- [ ] ◐ Collegamento con Lean e controllo diretto delle 30 direzioni dell’esempio (§66)
- [ ] ◐ Prove su richiesta
- [ ] ◐ Scomposizione in sottoproblemi
- [ ] ◐ Riuso dei sottoproblemi e delle tabelle per cardinalità (§56, entro una campagna)
- [ ] Selezione automatica della strategia
- [ ] Prove dirette, per assurdo e per contrapposizione
- [ ] Ricerca di invarianti
- [ ] Generazione di lemmi intermedi sostanziali
- [ ] ◐ Ricerca delle ipotesi minime nei prefissi universali (§59)
- [ ] Certificazione dalla formula alla prova
- [ ] Dimostrazioni leggibili in linguaggio matematico

## 7. Scoperta matematica

- [ ] ◐ Generazione di congetture
- [ ] ◐ Ipotesi aggiuntive
- [ ] ◐ Caratterizzazioni equivalenti (§62, ricoprimenti e punti)
- [ ] Proprietà intermedie fra definizioni
- [ ] Ponti fra rami distanti
- [ ] Schemi ricorrenti nelle prove
- [ ] ◐ Astrazione degli schemi in lemmi e applicazione a esempi esclusi (§60)
- [ ] Invenzione di definizioni utili
- [ ] Teoremi, corollari e classificazioni generati dalla ricerca
- [ ] Formulazione autonoma di problemi
- [ ] ◐ Riuso delle scoperte per ulteriori deduzioni

## 8. Rete matematica cumulativa

- [ ] ◐ Rete delle variazioni
- [ ] ◐ Provenienza delle trasformazioni
- [ ] ◐ Grafo delle implicazioni con giustificazioni verificabili
- [ ] ◐ Classi di equivalenza semantica
- [ ] ◐ Diagrammi di Hasse
- [ ] ◐ Dipendenze dimostrative
- [ ] ◐ Propagazione delle conseguenze
- [ ] Centralità matematica dei nodi
- [ ] ◐ Connessioni mancanti
- [ ] ◐ Versionamento e invalidazione dei risultati dipendenti
- [ ] ◐ Memoria fra campagne con rigenerazione delle prove (§§59–63, [guida](../experiments/README.md))

## 9. Originalità e letteratura

- [ ] ◐ Infrastruttura bibliografica
- [ ] Ricerca su arXiv, zbMATH, Crossref e altre fonti
- [ ] Ricerca per significato matematico
- [ ] Terminologie differenti
- [ ] Confronto delle ipotesi effettive
- [ ] Risultati più generali già noti
- [ ] Valutazione documentata della possibile originalità
- [ ] Dossier bibliografici
- [ ] Revisione critica indipendente

## 10. Intelligenza di ricerca

- [ ] ◐ Priorità di esplorazione
- [ ] ◐ Confronto sperimentale fra strategie
- [ ] Stima della difficoltà
- [ ] Stima della probabilità di successo
- [ ] Valore informativo atteso
- [ ] Generalità e riutilizzabilità
- [ ] Equilibrio fra esplorazione e approfondimento
- [ ] Abbandono motivato dei percorsi improduttivi
- [ ] ◐ Correzione di tabelle mediante controesempi (§64), apprendimento generale ancora aperto
- [ ] Selezione delle campagne successive

## 11. Architettura multiagentica

- [ ] Esploratore
- [ ] Generatore di congetture
- [ ] Ricercatore di controesempi
- [ ] Dimostratore
- [ ] Formalizzatore Lean
- [ ] Ricercatore bibliografico
- [ ] Revisore critico
- [ ] Coordinatore
- [ ] Memoria matematica condivisa
- [ ] Gestione dei conflitti
- [ ] Distribuzione dinamica delle risorse

## 12. Autonomia operativa

- [ ] ◐ Persistenza delle campagne
- [ ] ◐ Ripresa delle esplorazioni
- [ ] Pianificazione a lungo termine
- [ ] Esecuzione parallela
- [ ] Budget computazionali
- [ ] Controllo dei costi API
- [ ] Recupero dagli errori
- [ ] Registro completo degli esperimenti
- [ ] Esecuzione senza supervisione continua
- [ ] Rapporti periodici

## 13. MDA Studio

- [ ] ◐ Interfaccia unificata
- [ ] ◐ Esplorazione della rete
- [ ] ◐ Laboratorio delle variazioni
- [ ] Editor visuale dei componenti delle formule
- [ ] Passaggio fra MDA/1, notazione matematica e italiano
- [ ] Controesempi interattivi
- [ ] Alberi delle dimostrazioni
- [ ] Esplorazione delle dipendenze
- [ ] Controllo delle campagne autonome
- [ ] Esportazione di articoli, dossier e sorgenti Lean

## 14. Validazione scientifica

- [ ] ◐ Test automatici
- [ ] ◐ Controlli differenziali
- [ ] Riscoperta di teoremi noti
- [ ] Prove con risultati nascosti al sistema
- [ ] Misurazione dei falsi positivi
- [ ] Produttività delle variazioni
- [ ] ◐ Confronto con strategie alternative
- [ ] Riproducibilità integrale
- [ ] Valutazione esterna da parte di matematici

## Ciclo da realizzare

Una definizione genera variazioni. La classificazione orienta la ricerca di prove, controesempi e precedenti. Le domande irrisolte motivano ipotesi, lemmi e ponti. Ogni risultato verificato alimenta la rete, dalla quale emergono nuove domande. Il corpus cresce secondo i bisogni delle campagne.

[Consegna operativa per Claude](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/docs/STUDIO_CLAUDE.md) · [Specifica e registro](https://github.com/ippopotamoscemo55-alt/MDA/blob/codex/lean-statement-binding/MASTER-SPECIFICATION.md)
