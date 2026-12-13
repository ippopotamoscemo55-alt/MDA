# TODO

## Richiedono una decisione del proprietario

- [ ] Fondere o tenere distinti "Spazio topologico quoziente" (#3) e "Spazio quoziente" (#2). `./mda.sh doctor` lo segnala.
- [ ] Revisionare la formalizzazione legacy #1 (contiene i refusi "identificzazione" e "quoziiente", lasciati come nel testo originale) e portarla a `reviewed`.
- [ ] Controllare sul testo i riferimenti bibliografici in `mda/topology/kb.py`.
- [ ] Decidere se collegare un modello linguistico e con quale budget.
- [ ] Precisare le voci del banco di prova (MASTER §9) lasciate fuori perché ambigue: ℕ con cofiniti e {0}, ℤ con semirette e cofiniti, ℕ a blocchi, cofinita ∩ blocchi, topologia di densità, D discreta più ∞, ℝ ⊔ {p}.
- [ ] Controllare sul libro le proprietà e i titoli delle voci di Steen e Seebach in `mda/topology/bench.py`.


## Tecnici

- [ ] Decidere sulle 22 autoverifiche del blocco "agenti 2026-12-08 fine verifiche" (autore e verificatore "verificatore"): serve una verifica di un altro agente.
- [ ] Rivedere i 568 collegamenti automatici rete-MDA (`./mda.sh rete-links`), a partire dai 33 "controesempio_citato".
- [ ] Ponte pendente BASE-M4-V100 -> BASE-M12-V20 (nodo inesistente).

- [ ] Collaudare `mda lit` (arXiv) con la rete del tablet: dal container di sviluppo l'host era bloccato.
- [ ] Collaudare `mda lean --file` con Lean 4 + Mathlib reali.
- [ ] 17 congetture di preservazione ancora aperte (soprattutto discreto, indiscreto e unione disgiunta): servono prove (Lean o umane) o controesempi infiniti.
- [ ] Cache su disco della enumerazione a 5 punti, se sul tablet risulta lenta.
- [ ] Mappa: zoom iniziale meno ridotto quando ci sono nodi isolati lontani dal centro.
- [ ] Mappa: evidenziare il percorso di derivazione dell'oggetto selezionato.

## Ripresa del 13 dicembre

- [x] Confronto delle proprietà di separazione con testimoni e deduzioni tracciabili.
- [x] Schede di prova informali per tutte le 17 congetture della copia del 10 dicembre.
- [ ] Riconciliare le prove non pubblicate della sessione Claude. Eseguire la suite integrale e compilare i casi di controllo in Lean. Vedi CLAUDE.md.

## Lab 02

- [x] Rigenerare e riesaminare i 40 casi indecisi. Non coincidono con le 17 congetture nel database.
- [x] Confrontare 24 formule su 186 spazi finiti.
- [ ] Rivedere gli otto livelli proposti, verificare gli esempi infiniti e collegare le prove Lean. Vedi docs/PASSAGGIO_CLAUDE.md.
