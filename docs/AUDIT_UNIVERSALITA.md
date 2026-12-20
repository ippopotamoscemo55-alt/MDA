# Universalità delle formule MDA/1

Il controllo riguarda le formule concrete di studio/corpus.json. Una proprietà può essere significativa anche se non vale su tutti gli spazi. La colonna del testimone riporta un modello verificato, senza asserire la minimalità.

Controllato con Lean 4.19.0. Il rapporto JSON registra la build esatta.

Riproduzione dalla radice con `LEAN=lean node experiments/audit_report.js`. Per leggere formule canoniche, assiomi e impronte usare `LEAN=lean node experiments/corpus_audit.js`.

| ID | Voce | Esito | Regola o testimone |
|---|---|---|---|
| T0 | T₀ | Non universale | n = 2, aperti `[[],[0,1]]` |
| T1 | T₁ | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| T2 | Hausdorff | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| REG | Regolare | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| NORM | Normale | Non universale | n = 3, aperti `[[],[0],[0,1],[0,2],[0,1,2]]` |
| DISC | Discreto | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| INDISC | Indiscreto | Non universale | n = 2, aperti `[[],[0],[1],[0,1]]` |
| CONN | Connesso | Non universale | n = 2, aperti `[[],[0],[1],[0,1]]` |
| TD | T_D | Non universale | n = 2, aperti `[[],[0,1]]` |
| THALF | T₁⁄₂ | Non universale | n = 2, aperti `[[],[0,1]]` |
| R0 | R₀ | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| R1 | R₁ | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| URY | Urysohn | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| CNORM | Completamente normale senza T₁ | Non universale | n = 3, aperti `[[],[0],[0,1],[0,2],[0,1,2]]` |
| SREG | Semiregolare | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| EXT | Estremamente sconnesso | Non universale | n = 3, aperti `[[],[0],[1],[0,1],[0,1,2]]` |
| PART | Topologia a partizione | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| DOOR | Spazio porta | Non universale | n = 2, aperti `[[],[0,1]]` |
| SUBMAX | Submassimale | Non universale | n = 2, aperti `[[],[0,1]]` |
| RES | Risolvibile | Non universale | n = 1, aperti `[[],[0]]` |
| ULTRA | Ultraconnesso | Non universale | n = 2, aperti `[[],[0],[1],[0,1]]` |
| CROWDED | Senza punti isolati | Non universale | n = 1, aperti `[[],[0]]` |
| TSEP | Totalmente separato | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| TDISC | Totalmente sconnesso | Non universale | n = 2, aperti `[[],[0],[0,1]]` |
| LCONN | Localmente connesso | Non universale | Successione con il limite su ℕ |
| SOB | Sobrio | Non universale | n = 2, aperti `[[],[0,1]]` |
| CL_MON | Monotonia della chiusura | Universale | monotone |
| CL_EXT | Estensività della chiusura | Universale | operator-order |
| CL_ADD | Additività della chiusura | Universale | normalize |
| CL_ID | Idempotenza della chiusura | Universale | operator-table |
| CL_ZERO | Chiusura del vuoto | Universale | extreme |
| INT_ID | Idempotenza dell’interno | Universale | operator-table |
| INT_SUB | Contrattività dell’interno | Universale | operator-order |
| INT_MON | Monotonia dell’interno | Universale | monotone |
| INT_MEET | Interno dell’intersezione | Universale | normalize |
| INT_FULL | Interno dello spazio | Universale | extreme |
| DUAL | Dualità fra interno e chiusura | Universale | operator-table |
| NBD | Intorno di un punto | Universale | neighborhood |
| ADH | Punto aderente | Universale | neighborhood |
| FRON | Frontiera | Universale | normalize |
| EXT_OP | Esterno | Universale | operator-table |
| ISOL | Punto isolato | Universale | isolated |
| DER | Punto di accumulazione | Universale | neighborhood |
| ADH_EXT | Aderenza ed esterno | Universale | dual |
| CLOPEN | Aperti e chiusi | Universale | fixed |
| OPEN_UNION | Unione di aperti | Universale | library |
| COVER_DEF | Ricoprimento | Universale | library |
| COVER_ONE | Ricoprimenti con un membro sufficiente | Non universale | n = 0, aperti `[[]]` |
| BASE_CRITERION | Criterio locale per una base | Universale | library |

## Lettura dei risultati

Implicazioni controllate a partire dalla premessa sempre vera ∀ x, x = x. Le prove universali producono direttamente la conclusione indipendente dalla premessa. I testimoni finiti passano da MDACheck e dal teorema Transfer.reject. Per LCONN, LocalConnection.lean dimostra anche che ogni spazio su un dominio enumerabile con una lista finita soddisfa la formula.

Questo controllo non misura la fedeltà dei nomi e delle convenzioni alle fonti bibliografiche, la novità o la decidibilità di tutte le implicazioni fra le proprietà.

## Conteggi

- lean-refuted · 27
- lean-verified · 22
