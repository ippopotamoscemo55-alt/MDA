# TODO

## Richiedono una decisione del proprietario

- [ ] Fondere o tenere distinti "Spazio topologico quoziente" (#3) e "Spazio quoziente" (#2). `./mda.sh doctor` lo segnala.
- [ ] Revisionare la formalizzazione legacy #1 (contiene i refusi "identificzazione" e "quoziiente", lasciati come nel testo originale) e portarla a `reviewed`.
- [ ] Controllare sul testo i riferimenti bibliografici in `mda/topology/kb.py`.
- [ ] Decidere se collegare un modello linguistico e con quale budget.

## Tecnici

- [ ] Collaudare `mda lit` (arXiv) con la rete del tablet: dal container di sviluppo l'host era bloccato.
- [ ] Collaudare `mda lean --file` con Lean 4 + Mathlib reali.
- [ ] Catalogo di spazi infiniti noti con proprietà e riferimenti, per confutare enunciati con proprietà che degenerano sugli spazi finiti (es. "ogni spazio T1 è T2").
- [ ] Cache su disco della enumerazione a 5 punti, se sul tablet risulta lenta.
- [ ] Mappa: zoom iniziale meno ridotto quando ci sono nodi isolati lontani dal centro.
- [ ] Mappa: evidenziare il percorso di derivazione dell'oggetto selezionato.
