# TODO

## Richiedono una decisione del proprietario

- [ ] Fondere o tenere distinti "Spazio topologico quoziente" (#3) e "Spazio quoziente" (#2). `./mda.sh doctor` lo segnala.
- [ ] Revisionare la formalizzazione legacy #1 (contiene i refusi "identificzazione" e "quoziiente", lasciati come nel testo originale) e portarla a `reviewed`.
- [ ] Controllare sul testo i riferimenti bibliografici in `mda/topology/kb.py`.
- [ ] Decidere se collegare un modello linguistico e con quale budget.

- [ ] Copiare nel repository `rete-variazioni.html` (versione del 9 dicembre) e i file della cartella `rientri/` del Drive, in `data/rete/`.

## Tecnici

- [ ] Estrattore della rete base dall'HTML (la struttura interna del file non è ancora nota).
- [ ] Riprovare con `rete-import --force` i rientri le cui operazioni sono state respinte perché la rete base mancava.

- [ ] Collaudare `mda lit` (arXiv) con la rete del tablet: dal container di sviluppo l'host era bloccato.
- [ ] Collaudare `mda lean --file` con Lean 4 + Mathlib reali.
- [ ] Catalogo di spazi infiniti noti con proprietà e riferimenti, per confutare enunciati con proprietà che degenerano sugli spazi finiti (es. "ogni spazio T1 è T2").
- [ ] Cache su disco della enumerazione a 5 punti, se sul tablet risulta lenta.
- [ ] Mappa: zoom iniziale meno ridotto quando ci sono nodi isolati lontani dal centro.
- [ ] Mappa: evidenziare il percorso di derivazione dell'oggetto selezionato.
